"""Self-update check and pip upgrade helpers for lts-mcp (pure Python stdlib)."""

from __future__ import annotations

import hashlib
import json
import os
import sqlite3
import subprocess
import sys
import sysconfig
import tempfile
import time
import urllib.error
from contextlib import closing
from pathlib import Path
from typing import Any

from . import __version__
from .db import DEFAULT_DB, connect, http_get_json

UPDATE_REPO = os.environ.get("LTS_UPDATE_REPO", "hawktalktech/lts-mcp")


def parse_version(v: str) -> tuple[int, ...]:
    """Parse a version string (stripping optional leading 'v') into a tuple of ints."""
    cleaned = str(v or "").strip().lstrip("vV")
    if not cleaned:
        return ()
    parts: list[int] = []
    for seg in cleaned.split("."):
        digits = ""
        for ch in seg:
            if ch.isdigit():
                digits += ch
            else:
                break
        if not digits:
            break
        parts.append(int(digits))
    return tuple(parts)


def _version_key(v: str) -> tuple[int, ...]:
    parts = list(parse_version(v))
    while parts and parts[-1] == 0:
        parts.pop()
    return tuple(parts)


def locate_skills_dir() -> tuple[Path | None, str]:
    """Locate the skills directory: repo-root skills/ for editable checkouts, else bundled _skills/."""
    repo_skills = Path(__file__).resolve().parents[2] / "skills"
    if repo_skills.is_dir() and any(p.is_file() for p in repo_skills.rglob("SKILL.md")):
        return repo_skills, "repo"
    bundled_skills = Path(__file__).resolve().parent / "_skills"
    if bundled_skills.is_dir() and any(p.is_file() for p in bundled_skills.rglob("SKILL.md")):
        return bundled_skills, "bundled"
    return None, "missing"


def compute_skills_tree_sha(skills_dir: Path | str | None = None) -> dict[str, Any]:
    """Deterministically SHA256-hash all SKILL.md files under skills/ and detect git edits."""
    if skills_dir is not None:
        target_dir: Path | None = Path(skills_dir)
        skills_source = "custom"
    else:
        target_dir, skills_source = locate_skills_dir()
    skills_sha: str | None = None
    skill_files = 0
    if target_dir is not None and target_dir.is_dir():
        entries = sorted(
            ((p.relative_to(target_dir).as_posix(), p) for p in target_dir.rglob("SKILL.md") if p.is_file()),
            key=lambda item: item[0],
        )
        skill_files = len(entries)
        if entries:
            tree_hash = hashlib.sha256()
            for rel_path, file_path in entries:
                file_sha = hashlib.sha256(file_path.read_bytes()).hexdigest()
                tree_hash.update(f"{rel_path}\0{file_sha}\n".encode("utf-8"))
            skills_sha = tree_hash.hexdigest()

    skills_dirty: bool | None = None
    if target_dir is not None and skills_source in ("repo", "custom"):
        repo_root = target_dir.parent
        if (repo_root / ".git").exists():
            try:
                proc = subprocess.run(
                    ["git", "status", "--porcelain", "--", str(target_dir)],
                    cwd=str(repo_root),
                    capture_output=True,
                    text=True,
                    check=False,
                    timeout=5,
                )
                if proc.returncode == 0:
                    skills_dirty = bool((proc.stdout or "").strip())
            except (OSError, subprocess.SubprocessError):
                skills_dirty = None

    return {
        "skills_sha": skills_sha,
        "skills_dirty": skills_dirty,
        "skill_files": skill_files,
        "skills_source": skills_source,
    }


def install_skills(dest_dir: Path | str, skills_dir: Path | str | None = None, packs: str | None = None) -> dict[str, Any]:
    """Safely and atomically copy all */SKILL.md files into dest_dir."""
    try:
        raw_dest = str(dest_dir)
        if not raw_dest or not raw_dest.strip() or "\x00" in raw_dest:
            raise ValueError("destination directory must be a non-empty valid path")

        if skills_dir is not None:
            src_dir: Path | None = Path(skills_dir)
            skills_source = "custom"
        else:
            src_dir, skills_source = locate_skills_dir()

        if src_dir is None or not src_dir.is_dir():
            raise FileNotFoundError("no skills directory found (neither repo skills/ nor bundled _skills/)")

        src_root = src_dir.resolve()
        wanted_packs = None
        if packs and packs.strip().lower() != "full":
            wanted_packs = {x.strip().lower() for x in packs.split(",") if x.strip()} | {"core"}
            wanted_packs = {{"solver": "prover", "reviewer": "review"}.get(x, x) for x in wanted_packs}
        candidates: list[tuple[Path, Path]] = []
        for entry in sorted(src_dir.glob("*/SKILL.md")):
            if wanted_packs is not None:
                head = entry.read_text(encoding="utf-8", errors="replace")[:2000]
                pack = "core"
                for line in head.splitlines():
                    if line.startswith("pack:"):
                        pack = line.split(":", 1)[1].strip().strip("'\"")
                        break
                if pack not in wanted_packs:
                    continue
            if entry.is_symlink() or entry.parent.is_symlink():
                raise ValueError(f"refusing symlink skill source: {entry}")
            if not entry.is_file():
                continue
            rel = entry.relative_to(src_dir)
            if (
                rel.is_absolute()
                or len(rel.parts) != 2
                or rel.name != "SKILL.md"
                or ".." in rel.parts
                or rel.parts[0].startswith(".")
            ):
                raise ValueError(f"unsafe relative skill path: {rel}")
            resolved_src = entry.resolve()
            if not resolved_src.is_relative_to(src_root):
                raise ValueError(f"source path escapes skills root: {entry}")
            candidates.append((rel, resolved_src))

        if not candidates:
            raise FileNotFoundError(f"no */SKILL.md files found under {src_dir}")

        dest_path = Path(raw_dest).expanduser()
        if dest_path.is_symlink():
            raise ValueError(f"refusing symlink destination directory: {dest_path}")
        if dest_path.exists() and not dest_path.is_dir():
            raise ValueError(f"destination exists and is not a directory: {dest_path}")

        dest_path.mkdir(parents=True, exist_ok=True)
        dest_root = dest_path.resolve()

        # Pre-validate all destination paths before writing any file.
        validated: list[tuple[Path, Path, Path, Path]] = []
        for rel, resolved_src in candidates:
            skill_subdir = dest_root / rel.parts[0]
            if skill_subdir.is_symlink():
                raise ValueError(f"refusing symlink skill subdirectory: {skill_subdir}")
            if skill_subdir.exists() and not skill_subdir.is_dir():
                raise ValueError(f"skill subdirectory exists and is not a directory: {skill_subdir}")
            target = skill_subdir / rel.name
            if target.is_symlink():
                raise ValueError(f"refusing symlink target file: {target}")
            if not target.resolve().is_relative_to(dest_root):
                raise ValueError(f"destination path escapes target root: {target}")
            validated.append((rel, resolved_src, skill_subdir, target))

        installed: list[str] = []
        for rel, resolved_src, skill_subdir, target in validated:
            skill_subdir.mkdir(parents=True, exist_ok=True)
            payload = resolved_src.read_bytes()
            tmp_path: Path | None = None
            try:
                with tempfile.NamedTemporaryFile(
                    mode="wb",
                    dir=skill_subdir,
                    prefix=".SKILL.",
                    suffix=".tmp",
                    delete=False,
                ) as tf:
                    tmp_path = Path(tf.name)
                    tf.write(payload)
                    tf.flush()
                    os.fsync(tf.fileno())
                os.replace(tmp_path, target)
                tmp_path = None
            finally:
                if tmp_path is not None and tmp_path.exists():
                    try:
                        tmp_path.unlink()
                    except OSError:
                        pass
            installed.append(rel.as_posix())

        sha_info = compute_skills_tree_sha(src_dir)
        return {
            "ok": True,
            "dest": str(dest_root),
            "source": skills_source,
            "installed": installed,
            "skills_sha": sha_info["skills_sha"],
        }
    except (OSError, ValueError) as exc:
        return {"ok": False, "error": str(exc)}


def _persist_update_check(db_path: Path, result: dict[str, Any]) -> None:
    try:
        with closing(connect(db_path)) as conn:
            conn.execute(
                "INSERT INTO meta(key, value) VALUES('update_check_json', ?) "
                "ON CONFLICT(key) DO UPDATE SET value = excluded.value",
                (json.dumps(result),),
            )
            conn.commit()
    except (sqlite3.Error, OSError):
        pass


def check_for_update(
    db_path: Path = DEFAULT_DB,
    repo: str = UPDATE_REPO,
    force: bool = False,
    ttl_seconds: int = 86400,
) -> dict[str, Any]:
    """Check GitHub releases/tags for a newer lts-mcp version, cached in SQLite meta."""
    repo = (repo or UPDATE_REPO).strip()
    upgrade_cmd = "pip install --upgrade lts-mcp"
    now = int(time.time())

    if not force:
        try:
            with closing(connect(db_path)) as conn:
                row = conn.execute("SELECT value FROM meta WHERE key = 'update_check_json'").fetchone()
            if row:
                cached = json.loads(row[0])
                if (
                    isinstance(cached, dict)
                    and cached.get("current") == __version__
                    and cached.get("upgrade_cmd") == upgrade_cmd
                    and (now - int(cached.get("checked_at", 0))) < ttl_seconds
                ):
                    return cached
        except (sqlite3.Error, ValueError, TypeError, OSError):
            pass

    skills_info = compute_skills_tree_sha()

    latest_raw: str | None = None
    try:
        try:
            rel = http_get_json(f"https://api.github.com/repos/{repo}/releases/latest", timeout=5.0)
            if isinstance(rel, dict) and isinstance(rel.get("tag_name"), str):
                latest_raw = rel["tag_name"].strip()
        except urllib.error.HTTPError as exc:
            code = exc.code
            exc.close()
            if code != 404:
                raise
            tags = http_get_json(f"https://api.github.com/repos/{repo}/tags?per_page=1", timeout=5.0)
            if isinstance(tags, list) and tags and isinstance(tags[0], dict) and isinstance(tags[0].get("name"), str):
                latest_raw = tags[0]["name"].strip()
    except (urllib.error.URLError, ValueError, OSError) as exc:
        neg_status = "error"
        if isinstance(exc, urllib.error.HTTPError):
            if exc.code == 404:
                neg_status = "not_found"
            exc.close()
        neg_result: dict[str, Any] = {
            "current": __version__,
            "latest": None,
            "update_available": False,
            "checked": False,
            "status": neg_status,
            "upgrade_cmd": upgrade_cmd,
            "checked_at": now,
            "skills_sha": skills_info["skills_sha"],
        }
        if skills_info["skills_dirty"] is not None:
            neg_result["skills_dirty"] = skills_info["skills_dirty"]
        _persist_update_check(db_path, neg_result)
        return neg_result

    latest = latest_raw or None
    latest_key = _version_key(latest) if latest else ()
    current_key = _version_key(__version__)
    update_available = bool(latest_key and current_key and latest_key > current_key)

    result: dict[str, Any] = {
        "current": __version__,
        "latest": latest,
        "update_available": update_available,
        "upgrade_cmd": upgrade_cmd,
        "checked_at": now,
        "skills_sha": skills_info["skills_sha"],
    }
    if skills_info["skills_dirty"] is not None:
        result["skills_dirty"] = skills_info["skills_dirty"]
    _persist_update_check(db_path, result)
    return result


def _is_expected_origin(remote_url: str, repo: str) -> bool:
    cleaned = remote_url.strip().rstrip("/").lower()
    target = repo.strip().strip("/").lower()
    if not cleaned or not target:
        return False
    if cleaned.startswith("git@github") and ":" in cleaned:
        host_part, path_part = cleaned.split(":", 1)
        if "/" not in host_part:
            return path_part in (target, f"{target}.git")
    if cleaned.startswith("https://github.com/"):
        path_part = cleaned[len("https://github.com/") :]
        return path_part in (target, f"{target}.git")
    if cleaned.startswith("ssh://git@github"):
        rest = cleaned[len("ssh://") :]
        if "/" in rest:
            _, path_part = rest.split("/", 1)
            return path_part in (target, f"{target}.git")
    return False


def run_self_update(repo: str = UPDATE_REPO, repo_dir: Path | None = None) -> int:
    """Safely pull --ff-only for git checkouts, or upgrade a wheel with its own interpreter."""
    repo = (repo or UPDATE_REPO).strip()
    checkout_dir = Path(repo_dir) if repo_dir is not None else Path(__file__).resolve().parents[2]
    if (checkout_dir / ".git").exists():
        status_proc = subprocess.run(
            ["git", "status", "--porcelain"],
            cwd=str(checkout_dir),
            capture_output=True,
            text=True,
            check=False,
        )
        if status_proc.returncode != 0:
            err = (status_proc.stderr or "").strip()
            print(f"lts-mcp --update: git status failed: {err}", file=sys.stderr)
            return 1
        if (status_proc.stdout or "").strip():
            print("lts-mcp --update: refusing to update dirty worktree", file=sys.stderr)
            return 1

        remote_proc = subprocess.run(
            ["git", "remote", "get-url", "origin"],
            cwd=str(checkout_dir),
            capture_output=True,
            text=True,
            check=False,
        )
        if remote_proc.returncode != 0:
            err = (remote_proc.stderr or "").strip()
            print(f"lts-mcp --update: failed to inspect git origin remote: {err}", file=sys.stderr)
            return 1
        remote_url = (remote_proc.stdout or "").strip()
        if not _is_expected_origin(remote_url, repo):
            print(
                f"lts-mcp --update: refusing to update unexpected origin remote {remote_url!r} (expected {repo})",
                file=sys.stderr,
            )
            return 1

        pull_proc = subprocess.run(
            ["git", "pull", "--ff-only", "origin", "main"],
            cwd=str(checkout_dir),
            check=False,
        )
        return int(pull_proc.returncode)

    cmd = [sys.executable, "-m", "pip", "install"]
    if sys.prefix == sys.base_prefix:
        stdlib = sysconfig.get_path("stdlib")
        if stdlib and (Path(stdlib) / "EXTERNALLY-MANAGED").is_file():
            print(
                "lts-mcp --update: this Python is externally managed. "
                "Use the package manager that installed lts-mcp, or install it in a virtual environment.",
                file=sys.stderr,
            )
            return 1
        conda_meta = Path(sys.prefix) / "conda-meta"
        if (conda_meta / "history").is_file():
            if any(conda_meta.glob("lts-mcp-*.json")) or any(conda_meta.glob("lts_mcp-*.json")):
                print("lts-mcp --update: this package is managed by Conda. Update it with Conda instead.", file=sys.stderr)
                return 1
            cmd.append("--no-user")
        else:
            cmd.append("--user")
    cmd.extend(["--upgrade", "lts-mcp"])
    proc = subprocess.run(cmd, check=False)
    return int(proc.returncode)
