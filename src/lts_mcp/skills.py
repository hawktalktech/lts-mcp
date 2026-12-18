"""Scalable domain-skill registry: frontmatter markdown indexed in SQLite FTS5.

Tool packs stay bounded; domain/tactic skills are unbounded and must never be
dumped into prompts/list. They are searched/fetched on demand and pushed as
deterministic hints from STEP 0 outputs.
"""

from __future__ import annotations

import re
import sqlite3
from pathlib import Path
from typing import Any

SKILL_KINDS = frozenset({"workflow", "tactic", "domain", "anti-pattern"})
SKILL_STATUSES = frozenset({"verified", "experimental"})
DEFAULT_MAX_TOKENS = 2000


def _parse_list(value: str) -> list[str]:
    value = value.strip().strip("[]")
    if not value:
        return []
    return [v.strip().strip("'\"") for v in value.split(",") if v.strip()]


def parse_skill_text(text: str, fallback_id: str = "") -> dict[str, Any]:
    """Parse strict-ish YAML frontmatter (flat keys + nested triggers) without deps."""
    meta: dict[str, Any] = {"triggers": {"tags": [], "imports": [], "errors": []}}
    body = text
    if text.startswith("---"):
        end = text.find("\n---", 3)
        if end != -1:
            raw = text[3:end]
            body = text[end + 4 :].lstrip("\n")
            section = None
            for line in raw.splitlines():
                if not line.strip() or line.strip().startswith("#"):
                    continue
                indented = line[:1] in (" ", "\t")
                if ":" not in line:
                    continue
                key, _, value = line.partition(":")
                key, value = key.strip(), value.strip()
                if indented and section == "triggers":
                    meta["triggers"][key] = _parse_list(value)
                elif key == "triggers" and not value:
                    section = "triggers"
                elif key in ("tags", "imports", "errors"):
                    meta["triggers"][key] = _parse_list(value)
                    section = None
                else:
                    meta[key] = value.strip("'\"")
                    section = None
    skill_id = str(meta.get("id") or meta.get("name") or fallback_id).strip()
    kind = str(meta.get("kind") or "domain").strip()
    if kind not in SKILL_KINDS:
        kind = "domain"
    status = str(meta.get("status") or "experimental").strip()
    if status not in SKILL_STATUSES:
        status = "experimental"
    try:
        max_tokens = int(meta.get("max_tokens") or DEFAULT_MAX_TOKENS)
    except (TypeError, ValueError):
        max_tokens = DEFAULT_MAX_TOKENS
    return {
        "id": skill_id,
        "title": str(meta.get("title") or skill_id),
        "kind": kind,
        "pack": str(meta.get("pack") or "prover"),
        "status": status,
        "summary": str(meta.get("summary") or meta.get("description") or ""),
        "max_tokens": max(100, min(max_tokens, 8000)),
        "triggers": meta["triggers"],
        "body": body,
    }


def discover_skills(skills_dir: Path) -> list[dict[str, Any]]:
    out = []
    for path in sorted(skills_dir.glob("*/SKILL.md")):
        if path.is_file() and not path.is_symlink():
            out.append(parse_skill_text(path.read_text(encoding="utf-8"), path.parent.name))
    return [s for s in out if s["id"]]


def ensure_skill_schema(conn: sqlite3.Connection) -> None:
    conn.executescript(
        """
        CREATE TABLE IF NOT EXISTS skills (
            id TEXT PRIMARY KEY, title TEXT NOT NULL, kind TEXT NOT NULL,
            pack TEXT NOT NULL, status TEXT NOT NULL, summary TEXT NOT NULL,
            max_tokens INTEGER NOT NULL, tags TEXT NOT NULL DEFAULT '',
            imports TEXT NOT NULL DEFAULT '', errors TEXT NOT NULL DEFAULT '',
            body TEXT NOT NULL
        );
        CREATE VIRTUAL TABLE IF NOT EXISTS skills_fts USING fts5(
            id, title, summary, tags, body, content='skills', content_rowid='rowid'
        );
        """
    )


def index_skills(conn: sqlite3.Connection, skills: list[dict[str, Any]]) -> int:
    ensure_skill_schema(conn)
    conn.execute("DELETE FROM skills")
    conn.execute("INSERT INTO skills_fts(skills_fts) VALUES('rebuild')")
    for s in skills:
        trig = s.get("triggers") or {}
        conn.execute(
            "INSERT OR REPLACE INTO skills VALUES (?,?,?,?,?,?,?,?,?,?,?)",
            (
                s["id"], s["title"], s["kind"], s["pack"], s["status"], s["summary"],
                int(s["max_tokens"]), " ".join(trig.get("tags", [])),
                " ".join(trig.get("imports", [])), " ".join(trig.get("errors", [])),
                s["body"],
            ),
        )
    conn.execute("INSERT INTO skills_fts(skills_fts) VALUES('rebuild')")
    conn.commit()
    return len(skills)


def _row_skill(row: sqlite3.Row, *, body: bool = False) -> dict[str, Any]:
    out = {
        "id": row["id"], "title": row["title"], "kind": row["kind"],
        "pack": row["pack"], "status": row["status"], "summary": row["summary"],
        "triggers": {
            "tags": row["tags"].split(), "imports": row["imports"].split(),
            "errors": row["errors"].split(),
        },
    }
    if body:
        out["body"] = row["body"]
        out["max_tokens"] = row["max_tokens"]
    return out


def search_skills(conn: sqlite3.Connection, query: str, limit: int = 5) -> list[dict[str, Any]]:
    ensure_skill_schema(conn)
    limit = max(1, min(int(limit), 20))
    tokens = [t for t in re.split(r"[^A-Za-z0-9_]+", query.lower()) if len(t) > 1]
    if not tokens:
        rows = conn.execute(
            "SELECT * FROM skills ORDER BY (status='verified') DESC, id LIMIT ?", (limit,)
        ).fetchall()
        return [_row_skill(r) for r in rows]
    match = " OR ".join(f'"{t}"' for t in tokens[:12])
    try:
        rows = conn.execute(
            """
            SELECT s.*, bm25(skills_fts) AS rank FROM skills_fts
            JOIN skills s ON s.rowid = skills_fts.rowid
            WHERE skills_fts MATCH ?
            ORDER BY (s.status='verified') DESC, rank LIMIT ?
            """,
            (match, limit),
        ).fetchall()
    except sqlite3.Error:
        rows = []
    if not rows:
        like = f"%{tokens[0]}%"
        rows = conn.execute(
            "SELECT * FROM skills WHERE lower(id||' '||title||' '||summary||' '||tags) LIKE ? "
            "ORDER BY (status='verified') DESC, id LIMIT ?",
            (like, limit),
        ).fetchall()
    return [_row_skill(r) for r in rows]


def get_skill(
    conn: sqlite3.Connection, skill_id: str, max_tokens: int | None = None
) -> dict[str, Any] | None:
    ensure_skill_schema(conn)
    row = conn.execute("SELECT * FROM skills WHERE id = ?", (skill_id,)).fetchone()
    if row is None:
        return None
    out = _row_skill(row, body=True)
    cap = min(int(max_tokens or row["max_tokens"]), int(row["max_tokens"]))
    cap_chars = cap * 4
    body = out.pop("body")
    if len(body) > cap_chars:
        outline = [ln.strip() for ln in body.splitlines() if ln.startswith("#")][:40]
        out.update(
            {
                "body": body[:cap_chars],
                "truncated": True,
                "outline": outline,
                "hint": "Skill exceeds token cap; fetch a section by searching its headings.",
            }
        )
    else:
        out.update({"body": body, "truncated": False})
    out["max_tokens"] = cap
    return out


def match_skill_hints(
    conn: sqlite3.Connection,
    *,
    tags: list[str] | None = None,
    imports: list[str] | None = None,
    errors: list[str] | None = None,
    query: str = "",
    limit: int = 4,
) -> list[dict[str, str]]:
    """Deterministic trigger matching; verified skills rank first."""
    ensure_skill_schema(conn)
    needles = {
        "tags": [t.lower() for t in (tags or []) if t],
        "imports": [t.lower() for t in (imports or []) if t],
        "errors": [t.lower() for t in (errors or []) if t],
    }
    scored: list[tuple[int, str, dict[str, str]]] = []
    for row in conn.execute("SELECT * FROM skills").fetchall():
        score, reasons = 0, []
        for field, values in needles.items():
            hay = [x.lower() for x in row[field].split()]
            for needle in values:
                if any(needle in h or h in needle for h in hay):
                    score += 3
                    reasons.append(f"{field[:-1]}:{needle}")
        if score:
            if row["status"] == "verified":
                score += 1
            scored.append(
                (score, row["id"], {"id": row["id"], "reason": ", ".join(reasons[:3])})
            )
    scored.sort(key=lambda x: (-x[0], x[1]))
    hints = [h for _s, _i, h in scored[:limit]]
    if len(hints) < limit and query:
        seen = {h["id"] for h in hints}
        for found in search_skills(conn, query, limit):
            if found["id"] not in seen:
                hints.append({"id": found["id"], "reason": f"search:{query[:40]}"})
            if len(hints) >= limit:
                break
    return hints[:limit]
