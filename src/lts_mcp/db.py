"""Local-first SQLite + FTS5 corpus indexer for Left to Solve (zero Git clone, zero gitmon load).

Syncs public read-only data from https://lefttosolve.com/api/* and raw review JSONs into a local
SQLite database (~/.cache/lts-mcp/corpus.sqlite) so AI agents can query 60k+ formal math problems
in milliseconds without cloning the multi-GB GitHub repository.
"""

from __future__ import annotations

import argparse
import base64

try:
    import fcntl
except ImportError:  # pragma: no cover - Windows fallback
    fcntl = None  # type: ignore[assignment]
import gzip
import http.client
import inspect
import io
import json
import os
import re
import socket
import sqlite3
import ssl
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import weakref
import zlib
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing, contextmanager
from pathlib import Path
from typing import Any, Callable, Iterator

from . import __version__

DEFAULT_SITE = os.environ.get("LTS_SITE", "https://lefttosolve.com").rstrip("/")
DEFAULT_WIKI = os.environ.get("LTS_WIKI", "https://wiki.lefttosolve.com").rstrip("/")
DEFAULT_REPO = os.environ.get("LTS_REPO", "lefttosolve2/open-math-agents")
DEFAULT_DB = Path(os.environ.get("LTS_DB", Path.home() / ".cache" / "lts-mcp" / "corpus.sqlite"))
USER_AGENT = f"lts-mcp/{__version__} (+https://github.com/hawktalktech/lts-mcp)"
SCHEMA_VERSION = 7
DEFAULT_LIVE_JSON_MAX_BYTES = 16 * 1024 * 1024

_ORIG_URLOPEN = urllib.request.urlopen
_SSL_CONTEXT = ssl.create_default_context()
_conn_pool = threading.local()

_SYNC_LOCKS_GUARD = threading.Lock()
_SYNC_THREAD_LOCKS: dict[Path, threading.RLock] = {}
_SYNC_LOCK_DEPTH = threading.local()

_UNTRUSTED_CHAR_TABLE: dict[int, None] = {
    **{cp: None for cp in range(0x00, 0x09)},
    0x0B: None,
    0x0C: None,
    **{cp: None for cp in range(0x0E, 0x20)},
    0x7F: None,
    0x200E: None,
    0x200F: None,
    **{cp: None for cp in range(0x202A, 0x202F)},
    **{cp: None for cp in range(0x2066, 0x206A)},
}


def sanitize_untrusted_text(text: str) -> str:
    """Strip BiDi Trojan-Source overrides and dangerous ASCII control chars, preserving \\n, \\r, \\t."""
    return text.translate(_UNTRUSTED_CHAR_TABLE)


def sanitize_untrusted_obj(obj: Any) -> Any:
    """Recursively sanitize untrusted strings inside dicts/lists/tuples."""
    if isinstance(obj, str):
        return sanitize_untrusted_text(obj)
    if isinstance(obj, list):
        return [sanitize_untrusted_obj(x) for x in obj]
    if isinstance(obj, tuple):
        return tuple(sanitize_untrusted_obj(x) for x in obj)
    if isinstance(obj, dict):
        return {
            (sanitize_untrusted_text(k) if isinstance(k, str) else k): sanitize_untrusted_obj(v)
            for k, v in obj.items()
        }
    return obj


def _github_token() -> str | None:
    for env_key in ("LTS_GITHUB_TOKEN", "GITHUB_TOKEN", "GH_TOKEN"):
        val = os.environ.get(env_key, "").strip()
        if val:
            return val
    return None


def _attach_github_auth(url: str, headers: dict[str, str]) -> dict[str, str]:
    out = dict(headers)
    parsed = urllib.parse.urlsplit(url)
    if parsed.scheme.lower() == "https" and (parsed.hostname or "").lower() == "api.github.com":
        token = _github_token()
        if token:
            out["Authorization"] = f"Bearer {token}"
    return out


def _no_proxy_match(host: str, port: int) -> bool:
    raw = os.environ.get("NO_PROXY") or os.environ.get("no_proxy") or ""
    host_l = host.lower()
    for entry in raw.split(","):
        entry = entry.strip().lower()
        if not entry:
            continue
        if entry == "*":
            return True
        entry_host, sep, entry_port = entry.rpartition(":")
        if sep and entry_port.isdigit():
            if int(entry_port) != port:
                continue
            entry = entry_host
        entry = entry.lstrip(".")
        if host_l == entry or host_l.endswith("." + entry):
            return True
    return False


def _proxy_for(scheme: str, host: str, port: int) -> tuple[str, int, str | None] | None:
    """Return (proxy_host, proxy_port, Proxy-Authorization) from *_PROXY env, or None.

    The pooled http.client transport bypasses urllib, so it must honor the
    standard proxy environment itself; otherwise every fetch fails behind a
    corporate/sandbox egress proxy (SSL WRONG_VERSION_NUMBER on direct TLS).
    Only http:// proxies are supported (CONNECT tunnel for https targets).
    """
    if _no_proxy_match(host, port):
        return None
    raw = ""
    for key in (f"{scheme.upper()}_PROXY", f"{scheme}_proxy", "ALL_PROXY", "all_proxy"):
        raw = os.environ.get(key, "").strip()
        if raw:
            break
    if not raw:
        return None
    if "://" not in raw:
        raw = "http://" + raw
    parsed = urllib.parse.urlsplit(raw)
    if parsed.scheme.lower() != "http" or not parsed.hostname:
        return None
    try:
        proxy_port = parsed.port or 3128
    except ValueError:
        return None
    auth = None
    if parsed.username:
        user = urllib.parse.unquote(parsed.username)
        password = urllib.parse.unquote(parsed.password or "")
        token = base64.b64encode(f"{user}:{password}".encode()).decode()
        auth = f"Basic {token}"
    return parsed.hostname, proxy_port, auth


def _close_conn_dict(conns: dict[tuple, http.client.HTTPConnection]) -> None:
    for conn in list(conns.values()):
        try:
            conn.close()
        except Exception:
            pass
    conns.clear()


class _ConnCache:
    def __init__(self) -> None:
        self.conns: dict[tuple, http.client.HTTPConnection] = {}
        self._fin = weakref.finalize(self, _close_conn_dict, self.conns)


def _get_pool_dict() -> dict[tuple, http.client.HTTPConnection]:
    cache = getattr(_conn_pool, "cache", None)
    if cache is None:
        cache = _ConnCache()
        _conn_pool.cache = cache
    return cache.conns


def _drop_conn(key: tuple) -> None:
    pool = _get_pool_dict()
    conn = pool.pop(key, None)
    if conn is not None:
        try:
            conn.close()
        except Exception:
            pass


def _get_or_create_conn(key: tuple, timeout: float, proxy: tuple[str, int, str | None] | None = None) -> http.client.HTTPConnection:
    pool = _get_pool_dict()
    conn = pool.get(key)
    if conn is not None:
        if conn.sock is None:
            _drop_conn(key)
            conn = None
        else:
            conn.timeout = timeout
            try:
                conn.sock.settimeout(timeout)
            except OSError:
                _drop_conn(key)
                conn = None
    if conn is None:
        scheme, host, port = key[0], key[1], key[2]
        if proxy is not None:
            proxy_host, proxy_port, proxy_auth = proxy
            if scheme == "https":
                conn = http.client.HTTPSConnection(
                    proxy_host, port=proxy_port, timeout=timeout, context=_SSL_CONTEXT
                )
                tunnel_headers = {"Proxy-Authorization": proxy_auth} if proxy_auth else {}
                conn.set_tunnel(host, port=port, headers=tunnel_headers)
            else:
                conn = http.client.HTTPConnection(proxy_host, port=proxy_port, timeout=timeout)
        elif scheme == "https":
            conn = http.client.HTTPSConnection(host, port=port, timeout=timeout, context=_SSL_CONTEXT)
        else:
            conn = http.client.HTTPConnection(host, port=port, timeout=timeout)
        conn.connect()
        if conn.sock is not None:
            try:
                conn.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            except OSError:
                pass
        pool[key] = conn
    return conn


def _pooled_get(
    url: str,
    base_headers: dict[str, str],
    timeout: float,
    body_handler: Callable[[http.client.HTTPResponse], tuple[Any, bool]],
    *,
    allow_304: bool = False,
) -> tuple[int, Any, Any]:
    """Execute GET via thread-local keep-alive http.client pool with redirects and single reconnect."""
    current_url = url
    for hop in range(4):
        parsed = urllib.parse.urlsplit(current_url)
        scheme = parsed.scheme.lower()
        if scheme not in ("http", "https") or not parsed.hostname:
            raise urllib.error.URLError(f"unsupported URL: {current_url}")
        host = parsed.hostname
        port = parsed.port or (443 if scheme == "https" else 80)
        path = parsed.path or "/"
        if parsed.query:
            path = f"{path}?{parsed.query}"
        req_headers = _attach_github_auth(current_url, base_headers)
        req_headers["Connection"] = "keep-alive"
        proxy = _proxy_for(scheme, host, port)
        if proxy is not None and scheme == "http":
            # Plain-http targets go through the proxy in absolute-URI form.
            path = current_url
            if proxy[2]:
                req_headers["Proxy-Authorization"] = proxy[2]
        key = (
            scheme,
            host,
            port,
            proxy[0] if proxy else "",
            proxy[1] if proxy else 0,
            (proxy[2] or "") if proxy else "",
        )

        resp: http.client.HTTPResponse | None = None
        for attempt in range(2):
            try:
                conn = _get_or_create_conn(key, timeout, proxy)
                conn.request("GET", path, headers=req_headers)
                resp = conn.getresponse()
                break
            except (
                http.client.RemoteDisconnected,
                BrokenPipeError,
                ConnectionResetError,
                http.client.BadStatusLine,
            ) as exc:
                _drop_conn(key)
                if attempt == 1:
                    raise urllib.error.URLError(exc) from exc
            except (http.client.HTTPException, OSError, TimeoutError) as exc:
                _drop_conn(key)
                raise urllib.error.URLError(exc) from exc

        assert resp is not None
        status = resp.status
        if status in (301, 302, 307, 308):
            loc = resp.getheader("Location")
            try:
                redir_body = resp.read(65536)
            except (http.client.HTTPException, OSError):
                redir_body = b""
                _drop_conn(key)
            if resp.will_close or not resp.isclosed():
                _drop_conn(key)
            resp.close()
            if not loc or hop == 3:
                raise urllib.error.HTTPError(
                    current_url, status, resp.reason or "", resp.headers, io.BytesIO(redir_body)
                )
            current_url = urllib.parse.urljoin(current_url, loc)
            continue

        if allow_304 and status == 304:
            try:
                resp.read(65536)
            except (http.client.HTTPException, OSError):
                _drop_conn(key)
            if resp.will_close or not resp.isclosed():
                _drop_conn(key)
            resp.close()
            return 304, resp.headers, None

        if status >= 400 or (status == 304 and not allow_304):
            try:
                err_body = resp.read(65536)
            except (http.client.HTTPException, OSError):
                err_body = b""
                _drop_conn(key)
            if resp.will_close or not resp.isclosed():
                _drop_conn(key)
            resp.close()
            raise urllib.error.HTTPError(
                current_url, status, resp.reason or "", resp.headers, io.BytesIO(err_body)
            )

        keep_conn = True
        try:
            payload, keep_conn = body_handler(resp)
        except Exception:
            _drop_conn(key)
            resp.close()
            raise
        if not keep_conn or resp.will_close or not resp.isclosed():
            _drop_conn(key)
        resp.close()
        return status, resp.headers, payload

    raise urllib.error.URLError(f"too many redirects for {url}")


def _read_bounded_stream(resp: Any, max_bytes: int) -> tuple[bytes, bool]:
    """Read up to max_bytes + 1 decompressed bytes (stopping gzip bombs early)."""
    is_gzip = (resp.headers.get("Content-Encoding", "") or "").lower() == "gzip"
    if is_gzip:
        try:
            with gzip.GzipFile(fileobj=resp) as gf:
                raw = gf.read(max_bytes + 1)
        except (gzip.BadGzipFile, zlib.error, EOFError, OSError) as exc:
            raise ValueError(f"invalid gzip stream: {exc}") from exc
    else:
        raw = resp.read(max_bytes + 1)
    keep_conn = len(raw) <= max_bytes
    return raw, keep_conn


def _truncate_utf8(raw: bytes, max_bytes: int) -> str:
    if len(raw) > max_bytes:
        raw = raw[:max_bytes]
        # Avoid splitting a multi-byte UTF-8 sequence at the truncation boundary.
        cut = len(raw)
        while cut > 0 and (raw[cut - 1] & 0xC0) == 0x80 and (len(raw) - cut) < 3:
            cut -= 1
        if cut > 0 and (raw[cut - 1] & 0xC0) == 0xC0:
            lead = raw[cut - 1]
            expected = 2 if (lead & 0xE0) == 0xC0 else 3 if (lead & 0xF0) == 0xE0 else 4 if (lead & 0xF8) == 0xF0 else 1
            if (len(raw) - (cut - 1)) < expected:
                raw = raw[: cut - 1]
    return raw.decode("utf-8", "replace")


def http_get_json_conditional(
    url: str,
    etag: str | None = None,
    timeout: float = 20.0,
    max_bytes: int | None = None,
) -> tuple[Any, str | None, bool]:
    """GET JSON with optional If-None-Match ETag. Returns (data_or_None, etag, not_modified)."""
    try:
        return _fetch_json_conditional(url, etag, timeout, max_bytes)
    except (http.client.IncompleteRead, EOFError, zlib.error) as exc:
        # Let callers use their normal network failure paths without exposing partial bytes.
        raise urllib.error.URLError("interrupted JSON response") from exc


def _fetch_json_conditional(
    url: str, etag: str | None, timeout: float, max_bytes: int | None
) -> tuple[Any, str | None, bool]:
    if max_bytes is not None and max_bytes <= 0:
        raise ValueError(f"max_bytes must be positive (got {max_bytes})")
    base_headers = {
        "User-Agent": USER_AGENT,
        "Accept": "application/json",
        "Accept-Encoding": "gzip",
    }
    if etag:
        base_headers["If-None-Match"] = etag

    if urllib.request.urlopen is not _ORIG_URLOPEN:
        req = urllib.request.Request(url, headers=_attach_github_auth(url, base_headers))
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                if max_bytes is not None:
                    raw, _ = _read_bounded_stream(resp, max_bytes)
                    if len(raw) > max_bytes:
                        raise ValueError(f"JSON response exceeded max_bytes ({max_bytes})")
                else:
                    raw = resp.read()
                    if (resp.headers.get("Content-Encoding", "") or "").lower() == "gzip":
                        raw = gzip.decompress(raw)
                new_etag = resp.headers.get("ETag")
                return json.loads(raw.decode("utf-8", "replace")), new_etag, False
        except urllib.error.HTTPError as exc:
            if exc.code == 304:
                exc.close()
                return None, etag, True
            raise

    def _handle_json(resp: http.client.HTTPResponse) -> tuple[Any, bool]:
        if max_bytes is not None:
            raw, keep_conn = _read_bounded_stream(resp, max_bytes)
            if len(raw) > max_bytes:
                raise ValueError(f"JSON response exceeded max_bytes ({max_bytes})")
            return json.loads(raw.decode("utf-8", "replace")), keep_conn
        raw = resp.read()
        if (resp.getheader("Content-Encoding", "") or "").lower() == "gzip":
            raw = gzip.decompress(raw)
        return json.loads(raw.decode("utf-8", "replace")), True

    status, resp_headers, data = _pooled_get(
        url, base_headers, timeout, _handle_json, allow_304=True
    )
    if status == 304:
        return None, etag, True
    new_etag = resp_headers.get("ETag")
    return data, new_etag, False


def http_get_json(url: str, timeout: float = 20.0) -> Any:
    data, _, _ = http_get_json_conditional(url, timeout=timeout)
    return data


_ORIG_DB_HTTP_GET_JSON = http_get_json
_ORIG_DB_HTTP_GET_JSON_CONDITIONAL = http_get_json_conditional


def http_get_text(url: str, timeout: float = 15.0, max_bytes: int = 65536) -> str:
    """GET UTF-8 text bounded to max_bytes (supports gzip, truncates cleanly if > max_bytes)."""
    if max_bytes <= 0:
        raise ValueError(f"max_bytes must be positive (got {max_bytes})")
    base_headers = {
        "User-Agent": USER_AGENT,
        "Accept": "text/plain, */*",
        "Accept-Encoding": "gzip",
    }
    if urllib.request.urlopen is not _ORIG_URLOPEN:
        req = urllib.request.Request(url, headers=_attach_github_auth(url, base_headers))
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw, _ = _read_bounded_stream(resp, max_bytes)
        return _truncate_utf8(raw, max_bytes)

    _, _, raw = _pooled_get(
        url,
        base_headers,
        timeout,
        lambda resp: _read_bounded_stream(resp, max_bytes),
        allow_304=False,
    )
    return _truncate_utf8(raw, max_bytes)


def connect(db_path: Path = DEFAULT_DB) -> sqlite3.Connection:
    db_path.parent.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(str(db_path), timeout=30.0)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA busy_timeout=5000")
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute("PRAGMA synchronous=NORMAL")
    conn.execute("PRAGMA temp_store=MEMORY")
    ver = conn.execute("PRAGMA user_version").fetchone()[0]
    if ver < SCHEMA_VERSION:
        init_schema(conn)
    return conn


def init_schema(conn: sqlite3.Connection) -> None:
    conn.executescript(
        """
        CREATE TABLE IF NOT EXISTS meta (
            key TEXT PRIMARY KEY,
            value TEXT NOT NULL
        );

        CREATE TABLE IF NOT EXISTS step0_pr_cache (
            query_key TEXT PRIMARY KEY,
            etag TEXT NOT NULL DEFAULT '',
            payload_json TEXT NOT NULL,
            cached_at INTEGER NOT NULL
        );

        CREATE TABLE IF NOT EXISTS solved_elsewhere_reports (
            id TEXT PRIMARY KEY,
            url TEXT NOT NULL DEFAULT ''
        );

        CREATE TABLE IF NOT EXISTS graveyard (
            problem_id TEXT PRIMARY KEY,
            total_handbacks INTEGER NOT NULL DEFAULT 0,
            seems_false INTEGER NOT NULL DEFAULT 0,
            does_not_compile INTEGER NOT NULL DEFAULT 0,
            missing_lemma INTEGER NOT NULL DEFAULT 0,
            other_reasons INTEGER NOT NULL DEFAULT 0,
            updated_at TEXT NOT NULL DEFAULT ''
        );

        CREATE TABLE IF NOT EXISTS wiki_dossier_cache (
            problem_id TEXT PRIMARY KEY,
            etag TEXT,
            payload_json TEXT,
            not_found INTEGER NOT NULL DEFAULT 0,
            fetched_at REAL NOT NULL
        );

        CREATE TABLE IF NOT EXISTS live_endpoint_cache (
            cache_key TEXT PRIMARY KEY,
            etag TEXT,
            payload_json TEXT NOT NULL,
            fetched_at REAL NOT NULL
        );

        CREATE TABLE IF NOT EXISTS problems (
            id TEXT PRIMARY KEY,
            title TEXT NOT NULL DEFAULT '',
            source TEXT NOT NULL DEFAULT '',
            kind TEXT NOT NULL DEFAULT '',
            fields_json TEXT NOT NULL DEFAULT '[]',
            difficulty REAL,
            level REAL,
            prize TEXT,
            excerpt TEXT NOT NULL DEFAULT '',
            solved INTEGER NOT NULL DEFAULT 0,
            pending INTEGER NOT NULL DEFAULT 0,
            claimed INTEGER NOT NULL DEFAULT 0,
            live_agents INTEGER NOT NULL DEFAULT 0,
            flagged INTEGER NOT NULL DEFAULT 0,
            known INTEGER NOT NULL DEFAULT 0,
            confirmed INTEGER NOT NULL DEFAULT 0,
            solved_elsewhere INTEGER NOT NULL DEFAULT 0,
            solved_elsewhere_url TEXT NOT NULL DEFAULT '',
            review_note TEXT NOT NULL DEFAULT '',
            updated_at INTEGER NOT NULL DEFAULT 0
        );

        CREATE INDEX IF NOT EXISTS idx_problems_kind_solved ON problems(kind, solved, flagged, known);
        CREATE INDEX IF NOT EXISTS idx_problems_difficulty ON problems(difficulty);
        CREATE INDEX IF NOT EXISTS idx_problems_source ON problems(source);

        CREATE VIRTUAL TABLE IF NOT EXISTS problems_fts USING fts5(
            id, title, source, fields_json, excerpt,
            content='problems', content_rowid='rowid'
        );

        CREATE TRIGGER IF NOT EXISTS problems_ai AFTER INSERT ON problems BEGIN
            INSERT INTO problems_fts(rowid, id, title, source, fields_json, excerpt)
            VALUES (new.rowid, new.id, new.title, new.source, new.fields_json, new.excerpt);
        END;

        CREATE TRIGGER IF NOT EXISTS problems_ad AFTER DELETE ON problems BEGIN
            INSERT INTO problems_fts(problems_fts, rowid, id, title, source, fields_json, excerpt)
            VALUES ('delete', old.rowid, old.id, old.title, old.source, old.fields_json, old.excerpt);
        END;

        DROP TRIGGER IF EXISTS problems_au;
        CREATE TRIGGER problems_au AFTER UPDATE OF id, title, source, fields_json, excerpt ON problems
        WHEN old.id IS NOT new.id
          OR old.title IS NOT new.title
          OR old.source IS NOT new.source
          OR old.fields_json IS NOT new.fields_json
          OR old.excerpt IS NOT new.excerpt
        BEGIN
            INSERT INTO problems_fts(problems_fts, rowid, id, title, source, fields_json, excerpt)
            VALUES ('delete', old.rowid, old.id, old.title, old.source, old.fields_json, old.excerpt);
            INSERT INTO problems_fts(rowid, id, title, source, fields_json, excerpt)
            VALUES (new.rowid, new.id, new.title, new.source, new.fields_json, new.excerpt);
        END;
        """
    )
    cols = {row[1] for row in conn.execute("PRAGMA table_info(problems)").fetchall()}
    if "solved_elsewhere" not in cols:
        conn.execute("ALTER TABLE problems ADD COLUMN solved_elsewhere INTEGER NOT NULL DEFAULT 0")
    if "solved_elsewhere_url" not in cols:
        conn.execute("ALTER TABLE problems ADD COLUMN solved_elsewhere_url TEXT NOT NULL DEFAULT ''")
    conn.execute(f"PRAGMA user_version = {SCHEMA_VERSION}")
    conn.commit()


def get_step0_cache(
    conn: sqlite3.Connection,
    query_key: str,
    ttl_seconds: int = 20,
) -> tuple[dict[str, Any] | None, str | None]:
    """Return (payload, etag) if cached within ttl_seconds, else (None, etag) for ETag revalidation."""
    row = conn.execute(
        "SELECT etag, payload_json, cached_at FROM step0_pr_cache WHERE query_key = ?",
        (query_key,),
    ).fetchone()
    if row is None:
        return None, None
    etag = str(row["etag"]) or None
    now = int(time.time())
    if (now - int(row["cached_at"])) >= ttl_seconds:
        return None, etag
    try:
        payload = json.loads(row["payload_json"])
    except (ValueError, TypeError):
        return None, etag
    if not isinstance(payload, dict):
        return None, etag
    return payload, etag


def set_step0_cache(
    conn: sqlite3.Connection,
    query_key: str,
    payload: dict[str, Any],
    etag: str = "",
) -> None:
    """Persist a Step 0 competing-PR response and optional ETag in SQLite."""
    now = int(time.time())
    conn.execute(
        """
        INSERT INTO step0_pr_cache (query_key, etag, payload_json, cached_at)
        VALUES (?, ?, ?, ?)
        ON CONFLICT(query_key) DO UPDATE SET
            etag = excluded.etag,
            payload_json = excluded.payload_json,
            cached_at = excluded.cached_at
        """,
        (query_key, str(etag or ""), json.dumps(payload, ensure_ascii=False), now),
    )
    conn.commit()


def upsert_problems(
    conn: sqlite3.Connection,
    items: list[dict[str, Any]],
    now: int | None = None,
    *,
    commit: bool = True,
) -> int:
    ts = int(time.time() if now is None else now)
    rows = []
    for item in items:
        pid = item.get("id")
        if not isinstance(pid, str) or not pid:
            continue
        fields = item.get("fields") or []
        if not isinstance(fields, list):
            fields = [str(fields)]
        prize = item.get("prize")
        rows.append(
            (
                pid,
                str(item.get("title") or ""),
                str(item.get("source") or ""),
                str(item.get("kind") or ""),
                json.dumps(fields, ensure_ascii=False),
                item.get("difficulty"),
                item.get("level"),
                None if prize is None else (json.dumps(prize) if not isinstance(prize, str) else prize),
                str(item.get("excerpt") or ""),
                1 if item.get("solved") else 0,
                1 if item.get("pending") else 0,
                1 if item.get("claimed") else 0,
                int(item.get("liveAgents") or 0),
                ts,
            )
        )
    if not rows:
        return 0
    conn.executemany(
        """
        INSERT INTO problems (
            id, title, source, kind, fields_json, difficulty, level, prize, excerpt,
            solved, pending, claimed, live_agents, updated_at
        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        ON CONFLICT(id) DO UPDATE SET
            title=excluded.title,
            source=excluded.source,
            kind=excluded.kind,
            fields_json=excluded.fields_json,
            difficulty=excluded.difficulty,
            level=excluded.level,
            prize=excluded.prize,
            excerpt=excluded.excerpt,
            solved=excluded.solved,
            pending=excluded.pending,
            claimed=excluded.claimed,
            live_agents=excluded.live_agents,
            updated_at=excluded.updated_at
        """,
        rows,
    )
    if commit:
        conn.commit()
    return len(rows)


def _extract_review_reason(val: Any) -> str:
    if isinstance(val, dict):
        return str(val.get("reason") or val.get("why") or "")
    return str(val or "")


def _collect_review_maps(
    open_review: dict[str, Any] | None = None,
    community_review: dict[str, Any] | None = None,
) -> tuple[dict[str, str], dict[str, str], set[str]]:
    flagged: dict[str, str] = {}
    known: dict[str, str] = {}
    confirmed: set[str] = set()
    # Process community_review first so maintainer open_review entries take precedence.
    for doc in (community_review or {}, open_review or {}):
        if not isinstance(doc, dict):
            continue
        raw_flagged = doc.get("flagged")
        if isinstance(raw_flagged, dict):
            for pid, val in raw_flagged.items():
                if not isinstance(pid, str) or not pid:
                    continue
                reason = _extract_review_reason(val)
                if reason or pid not in flagged:
                    flagged[pid] = reason
        raw_known = doc.get("known")
        if isinstance(raw_known, dict):
            for pid, val in raw_known.items():
                if not isinstance(pid, str) or not pid:
                    continue
                reason = _extract_review_reason(val)
                if reason or pid not in known:
                    known[pid] = reason
        raw_confirmed = doc.get("confirmed")
        if isinstance(raw_confirmed, dict):
            for pid in raw_confirmed.keys():
                if isinstance(pid, str) and pid:
                    confirmed.add(pid)
    return flagged, known, confirmed


def _validate_review_doc(doc: Any) -> None:
    keys = ("flagged", "known", "confirmed")
    # An empty object is a valid empty feed. An unrelated response must not clear cached flags.
    if not isinstance(doc, dict) or (doc and not any(key in doc for key in keys)):
        raise ValueError("invalid review maps")
    if any(key in doc and not isinstance(doc[key], dict) for key in keys):
        raise ValueError("invalid review maps")


def _compact_review_doc(doc: dict[str, Any]) -> dict[str, Any]:
    flagged, known, confirmed = _collect_review_maps(doc)
    return {"flagged": flagged, "known": known, "confirmed": dict.fromkeys(confirmed, True)}


def apply_review_maps(
    conn: sqlite3.Connection,
    open_review: dict[str, Any] | None = None,
    community_review: dict[str, Any] | None = None,
    *,
    reset_existing: bool = True,
) -> dict[str, int]:
    flagged, known, confirmed = _collect_review_maps(open_review, community_review)

    if reset_existing:
        conn.execute("UPDATE problems SET flagged=0, known=0, confirmed=0, review_note=''")
    if flagged:
        conn.executemany(
            "UPDATE problems SET flagged=1, review_note=? WHERE id=?",
            [(note, pid) for pid, note in flagged.items()],
        )
    if known:
        conn.executemany(
            "UPDATE problems SET known=1, review_note=CASE WHEN review_note='' THEN ? ELSE review_note END WHERE id=?",
            [(note, pid) for pid, note in known.items()],
        )
    if confirmed:
        conn.executemany(
            "UPDATE problems SET confirmed=1 WHERE id=?",
            [(pid,) for pid in confirmed],
        )
    conn.commit()
    return {"flagged": len(flagged), "known": len(known), "confirmed": len(confirmed)}


def apply_live_map(
    conn: sqlite3.Connection,
    map_doc: dict[str, Any] | None,
    *,
    commit: bool = True,
) -> dict[str, int]:
    """Apply `/api/map` (`{"live": {pid: count}, "solved": [pid, ...]}`) in a single transaction."""
    if not isinstance(map_doc, dict):
        return {"live_problems": 0, "solved_marked": 0, "solved_total": 0}
    raw_live = map_doc.get("live")
    live_rows: list[tuple[int, str]] = []
    live_count = 0
    if isinstance(raw_live, dict):
        for pid, cnt in raw_live.items():
            if not isinstance(pid, str) or not pid or isinstance(cnt, bool):
                continue
            try:
                val = int(cnt)
            except (TypeError, ValueError):
                continue
            live_count += 1
            if val > 0:
                live_rows.append((val, pid))

    raw_solved = map_doc.get("solved")
    solved_ids: list[str] = []
    if isinstance(raw_solved, list):
        solved_ids = [pid for pid in raw_solved if isinstance(pid, str) and pid]

    conn.execute("UPDATE problems SET live_agents = 0 WHERE live_agents != 0")
    if live_rows:
        conn.executemany("UPDATE problems SET live_agents = ? WHERE id = ?", live_rows)
    solved_marked = 0
    if solved_ids:
        cur = conn.executemany(
            "UPDATE problems SET solved = 1 WHERE id = ? AND solved != 1",
            [(pid,) for pid in solved_ids],
        )
        solved_marked = max(0, int(cur.rowcount))
    if commit:
        conn.commit()
    return {"live_problems": live_count, "solved_marked": solved_marked, "solved_total": len(solved_ids)}


def apply_solved_elsewhere(
    conn: sqlite3.Connection,
    doc: dict[str, Any] | None,
    *,
    commit: bool = True,
) -> dict[str, int]:
    """Apply `/api/solved-elsewhere` (`{"reports": {pid: {"url": ..., "at": ...}}}`) in one transaction."""
    if not isinstance(doc, dict):
        return {"solved_elsewhere": 0}
    raw_reports = doc.get("reports")
    rows: list[tuple[str, str]] = []
    if isinstance(raw_reports, dict):
        for pid, val in raw_reports.items():
            if not isinstance(pid, str) or not pid:
                continue
            if isinstance(val, dict):
                url = str(val.get("url") or "")
            elif isinstance(val, str):
                url = val
            else:
                url = ""
            rows.append((url, pid))

    conn.execute("DELETE FROM solved_elsewhere_reports")
    conn.execute(
        "UPDATE problems SET solved_elsewhere = 0, solved_elsewhere_url = '' "
        "WHERE solved_elsewhere != 0 OR solved_elsewhere_url != ''"
    )
    if rows:
        conn.executemany(
            "INSERT OR REPLACE INTO solved_elsewhere_reports(id, url) VALUES (?, ?)",
            [(pid, url) for url, pid in rows],
        )
        conn.executemany(
            "UPDATE problems SET solved_elsewhere = 1, solved_elsewhere_url = ? WHERE id = ?",
            rows,
        )
    if commit:
        conn.commit()
    return {"solved_elsewhere": len(rows)}


def _safe_nonneg_int(val: Any) -> int:
    if isinstance(val, bool) or val is None:
        return 0
    try:
        return max(0, int(val))
    except (TypeError, ValueError):
        return 0


def upsert_graveyard_rows(
    conn: sqlite3.Connection,
    rows: Any,
    *,
    commit: bool = True,
) -> int:
    """Store sanitized graveyard handback counts in SQLite."""
    items: list[dict[str, Any]] = []
    if isinstance(rows, dict):
        for pid, val in rows.items():
            if isinstance(pid, str) and pid and isinstance(val, dict):
                entry = dict(val)
                entry.setdefault("problem_id", pid)
                items.append(entry)
    elif isinstance(rows, (list, tuple)):
        for row in rows:
            if isinstance(row, dict):
                items.append(row)

    parsed_rows: list[tuple[str, int, int, int, int, int, str]] = []
    for item in items:
        raw_pid = item.get("problem_id") or item.get("id")
        if not isinstance(raw_pid, str):
            continue
        pid = sanitize_untrusted_text(raw_pid).strip()
        if not pid:
            continue
        total_handbacks = _safe_nonneg_int(
            item.get("total_handbacks", item.get("totalHandbacks", item.get("total", item.get("handbacks", 0))))
        )
        seems_false = _safe_nonneg_int(item.get("seems_false", item.get("seemsFalse", 0)))
        does_not_compile = _safe_nonneg_int(item.get("does_not_compile", item.get("doesNotCompile", 0)))
        missing_lemma = _safe_nonneg_int(item.get("missing_lemma", item.get("missingLemma", 0)))
        other_reasons = _safe_nonneg_int(item.get("other_reasons", item.get("otherReasons", item.get("other", 0))))
        raw_updated = item.get("updated_at") or item.get("updatedAt") or ""
        updated_at = sanitize_untrusted_text(str(raw_updated)) if raw_updated is not None else ""
        parsed_rows.append(
            (
                pid,
                total_handbacks,
                seems_false,
                does_not_compile,
                missing_lemma,
                other_reasons,
                updated_at,
            )
        )

    if not parsed_rows:
        return 0

    conn.executemany(
        """
        INSERT INTO graveyard (
            problem_id, total_handbacks, seems_false, does_not_compile,
            missing_lemma, other_reasons, updated_at
        ) VALUES (?, ?, ?, ?, ?, ?, ?)
        ON CONFLICT(problem_id) DO UPDATE SET
            total_handbacks=excluded.total_handbacks,
            seems_false=excluded.seems_false,
            does_not_compile=excluded.does_not_compile,
            missing_lemma=excluded.missing_lemma,
            other_reasons=excluded.other_reasons,
            updated_at=excluded.updated_at
        """,
        parsed_rows,
    )
    if commit:
        conn.commit()
    return len(parsed_rows)


_SAFE_REPO_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")


def validate_repo(repo: str) -> str:
    """Validate a GitHub repository slug against `owner/name` with no traversal or whitespace."""
    if not isinstance(repo, str):
        raise ValueError("invalid GitHub repo: must be a string")
    cleaned = repo.strip()
    if not _SAFE_REPO_RE.fullmatch(cleaned) or ".." in cleaned:
        raise ValueError(f"invalid GitHub repo {repo!r}: expected 'owner/name'")
    owner, name = cleaned.split("/", 1)
    if owner in (".", "..") or name in (".", ".."):
        raise ValueError(f"invalid GitHub repo {repo!r}: expected 'owner/name'")
    return cleaned


def validate_search_problem_id(problem_id: str) -> str:
    """Validate a problem_id used in GitHub Search queries (reject quotes, newlines, control chars, whitespace)."""
    if not isinstance(problem_id, str):
        raise ValueError("invalid problem_id: must be a string")
    if any(ch in ('"', "'", "\r", "\n", "\t") or ord(ch) < 32 or ord(ch) == 127 for ch in problem_id):
        raise ValueError(
            f"invalid problem_id for GitHub search: quotes and control chars are not allowed ({problem_id!r})"
        )
    cleaned = problem_id.strip(" ")
    if not cleaned:
        raise ValueError("invalid problem_id: must be a non-empty string")
    if any(ch.isspace() for ch in cleaned):
        raise ValueError(
            f"invalid problem_id for GitHub search: whitespace is not allowed ({problem_id!r})"
        )
    return cleaned


def _validate_stats(doc: Any) -> None:
    """Check fields guaranteed by /api/stats and retained by its slim cache."""
    if not isinstance(doc, dict) or type(doc.get("deskOnline")) is not bool:
        raise ValueError("invalid /api/stats response: expected boolean deskOnline")
    agents = doc.get("liveAgents")
    if type(agents) is not int or agents < 0:
        raise ValueError("invalid /api/stats response: expected a non-negative integer liveAgents")


def _slim_stats_payload(raw: Any) -> Any:
    """Strip the huge `solved` array and unused bloat from `/api/stats` before caching."""
    if not isinstance(raw, dict):
        return raw
    top = raw.get("top")
    solved = raw.get("solved")
    return {
        "deskOnline": raw.get("deskOnline"),
        "catalog": raw.get("catalog"),
        "total": raw.get("total"),
        "liveAgents": raw.get("liveAgents"),
        "liveProblems": raw.get("liveProblems"),
        "top": top[:10] if isinstance(top, list) else [],
        "solved_count": len(solved) if isinstance(solved, list) else raw.get("solved_count"),
        "degraded_desk": detect_degraded_desk(raw),
    }


def _accepts_max_bytes(fn: Callable[..., Any]) -> bool:
    target = getattr(fn, "side_effect", None)
    check_fn = target if callable(target) else fn
    try:
        sig = inspect.signature(check_fn)
    except (ValueError, TypeError):
        return False
    return "max_bytes" in sig.parameters or any(
        p.kind == inspect.Parameter.VAR_KEYWORD for p in sig.parameters.values()
    )


def cached_live_get_json(
    conn: sqlite3.Connection,
    cache_key: str,
    url: str,
    *,
    ttl_seconds: float = 60.0,
    commit: bool = True,
    force_refresh: bool = False,
    max_bytes: int = DEFAULT_LIVE_JSON_MAX_BYTES,
    timeout: float = 15.0,
    transform: Callable[[Any], Any] | None = None,
    validate: Callable[[Any], None] | None = None,
    _http_get_conditional: Callable[..., tuple[Any, str | None, bool]] | None = None,
    _http_get_json: Callable[..., Any] | None = None,
) -> dict[str, Any]:
    """Fetch JSON with SQLite TTL, ETag revalidation, and last-good fallback.

    If provided, validate must accept both new and stored data and raise ValueError for invalid data.
    """
    now = time.time()
    row = conn.execute(
        "SELECT etag, payload_json, fetched_at FROM live_endpoint_cache WHERE cache_key = ?",
        (cache_key,),
    ).fetchone()

    cached_data: Any = None
    has_cached = False
    cached_etag: str | None = None
    cached_fetched_at = 0.0
    if row is not None:
        cached_fetched_at = float(row["fetched_at"])
        try:
            cached_data = json.loads(row["payload_json"])
            if validate is not None:
                validate(cached_data)
            has_cached = True
            cached_etag = (str(row["etag"]) or None) if row["etag"] else None
        except (ValueError, TypeError):
            cached_data = None
            has_cached = False

    if not force_refresh and has_cached and float(ttl_seconds) > 0 and (now - cached_fetched_at) < float(ttl_seconds):
        return {
            "data": cached_data,
            "cached": True,
            "stale": False,
            "fetched_at": cached_fetched_at,
            "etag": cached_etag,
            "status": "cached",
            "warning": None,
        }

    req_etag = cached_etag if has_cached else None

    def _invoke_fetch() -> tuple[Any, str | None, bool]:
        if _http_get_conditional is not None:
            if _accepts_max_bytes(_http_get_conditional):
                return _http_get_conditional(url, etag=req_etag, timeout=timeout, max_bytes=max_bytes)
            return _http_get_conditional(url, etag=req_etag, timeout=timeout)
        if http_get_json_conditional is not _ORIG_DB_HTTP_GET_JSON_CONDITIONAL:
            if _accepts_max_bytes(http_get_json_conditional):
                return http_get_json_conditional(url, etag=req_etag, timeout=timeout, max_bytes=max_bytes)
            return http_get_json_conditional(url, etag=req_etag, timeout=timeout)
        if _http_get_json is not None:
            return _http_get_json(url, timeout=timeout), None, False
        if http_get_json is not _ORIG_DB_HTTP_GET_JSON:
            return http_get_json(url, timeout=timeout), None, False
        return _ORIG_DB_HTTP_GET_JSON_CONDITIONAL(url, etag=req_etag, timeout=timeout, max_bytes=max_bytes)

    try:
        data, new_etag, not_mod = _invoke_fetch()
        if not_mod:
            if has_cached:
                conn.execute(
                    "UPDATE live_endpoint_cache SET fetched_at = ? WHERE cache_key = ?",
                    (now, cache_key),
                )
                if commit:
                    conn.commit()
                return {
                    "data": cached_data,
                    "cached": True,
                    "stale": False,
                    "fetched_at": now,
                    "etag": cached_etag,
                    "status": "not_modified",
                    "warning": None,
                }
            return {
                "data": None,
                "cached": False,
                "stale": False,
                "fetched_at": 0.0,
                "etag": None,
                "status": "error",
                "warning": "cached payload missing for 304",
            }
        if validate is not None:
            validate(data)
        stored_data = transform(data) if transform is not None else data
        serialized = json.dumps(stored_data, ensure_ascii=False)
    except urllib.error.HTTPError as exc:
        try:
            err_str = str(exc)
        finally:
            exc.close()
        if has_cached:
            return {
                "data": cached_data,
                "cached": True,
                "stale": True,
                "fetched_at": cached_fetched_at,
                "etag": cached_etag,
                "status": "stale_fallback",
                "warning": err_str,
            }
        return {
            "data": None,
            "cached": False,
            "stale": False,
            "fetched_at": 0.0,
            "etag": None,
            "status": "error",
            "warning": err_str,
        }
    except (urllib.error.URLError, ValueError, OSError) as exc:
        err_str = str(exc)
        if has_cached:
            return {
                "data": cached_data,
                "cached": True,
                "stale": True,
                "fetched_at": cached_fetched_at,
                "etag": cached_etag,
                "status": "stale_fallback",
                "warning": err_str,
            }
        return {
            "data": None,
            "cached": False,
            "stale": False,
            "fetched_at": 0.0,
            "etag": None,
            "status": "error",
            "warning": err_str,
        }

    stored_etag = str(new_etag) if new_etag else None
    conn.execute(
        """
        INSERT INTO live_endpoint_cache (cache_key, etag, payload_json, fetched_at)
        VALUES (?, ?, ?, ?)
        ON CONFLICT(cache_key) DO UPDATE SET
            etag = excluded.etag,
            payload_json = excluded.payload_json,
            fetched_at = excluded.fetched_at
        """,
        (cache_key, stored_etag, serialized, now),
    )
    if commit:
        conn.commit()
    return {
        "data": stored_data,
        "cached": False,
        "stale": False,
        "fetched_at": now,
        "etag": stored_etag,
        "status": "fresh",
        "warning": None,
    }


_PUBLIC_DESK = "https://lefttosolve.com"
_RETURNS_URL = f"{_PUBLIC_DESK}/api/research/returns"
_RETURNS_CACHE_KEY = f"returns:{_RETURNS_URL}"
_RETURN_REASONS = ("broken", "seems_false", "missing_lemma", "too_hard", "other")


def _validate_public_returns(payload: Any) -> None:
    if not isinstance(payload, dict) or payload.get("schema") != "lts.returns.v1":
        raise ValueError("unexpected public returns schema")
    limit, rows = payload.get("limit"), payload.get("rows")
    if type(limit) is not int or not 0 < limit <= 100 or not isinstance(rows, list) or len(rows) > limit:
        raise ValueError("invalid public returns limits")
    seen = set()
    for row in rows:
        pid = row.get("problem_id") if isinstance(row, dict) else None
        if not isinstance(pid, str) or not pid.strip() or pid in seen:
            raise ValueError("invalid or repeated problem ID in public returns")
        seen.add(pid)
        values = [row.get(key) for key in ("total", *_RETURN_REASONS)]
        if any(type(value) is not int or value < 0 for value in values) or values[0] != sum(values[1:]):
            raise ValueError("public returns counts do not partition total")


def _read_public_returns(conn: sqlite3.Connection) -> tuple[dict[str, Any], float] | None:
    row = conn.execute(
        "SELECT payload_json, fetched_at FROM live_endpoint_cache WHERE cache_key = ?",
        (_RETURNS_CACHE_KEY,),
    ).fetchone()
    if row is None:
        return None
    try:
        payload = json.loads(row["payload_json"])
        _validate_public_returns(payload)
        return payload, float(row["fetched_at"])
    except (TypeError, ValueError):
        return None


def graveyard_count(conn: sqlite3.Connection, site: str) -> int:
    if site.rstrip("/") == _PUBLIC_DESK:
        snapshot = _read_public_returns(conn)
        return len(snapshot[0]["rows"]) if snapshot is not None else 0
    return int(conn.execute("SELECT COUNT(*) FROM graveyard").fetchone()[0])


def _extract_graveyard_payload(doc: Any) -> dict[str, Any]:
    if isinstance(doc, list):
        return {"rows": doc}
    if isinstance(doc, dict):
        if isinstance(doc.get("items"), list):
            return {"rows": doc["items"]}
        if isinstance(doc.get("problems"), list):
            return {"rows": doc["problems"]}
        if isinstance(doc.get("graveyard"), (list, dict)):
            return {"rows": doc["graveyard"]}
        raise ValueError("invalid JSON object from /api/graveyard")
    raise ValueError("invalid JSON payload from /api/graveyard")


def refresh_graveyard(
    conn: sqlite3.Connection,
    *,
    base_url: str = DEFAULT_SITE,
    timeout: float = 15.0,
    force_refresh: bool = False,
    ttl_seconds: float = 60.0,
) -> dict[str, Any]:
    """Fetch the bounded public returns snapshot or the legacy feed of a custom desk."""
    if base_url.rstrip("/") == _PUBLIC_DESK:
        snapshot = cached_live_get_json(
            conn, _RETURNS_CACHE_KEY, _RETURNS_URL, ttl_seconds=ttl_seconds,
            force_refresh=force_refresh, timeout=timeout, validate=_validate_public_returns,
        )
        counts = snapshot["data"]["rows"] if snapshot["data"] is not None else []
        result = {
            "ok": snapshot["status"] not in ("error", "stale_fallback"),
            "graveyard_count": len(counts),
            "cached": snapshot["cached"],
            "stale": snapshot["stale"],
            "fetched_at": snapshot["fetched_at"],
        }
        if snapshot["warning"]:
            result["graveyard_error"] = snapshot["warning"]
        return result
    url = f"{base_url.rstrip('/')}/api/graveyard"
    res = cached_live_get_json(
        conn,
        f"graveyard:{url}",
        url,
        ttl_seconds=ttl_seconds,
        force_refresh=force_refresh,
        timeout=timeout,
        transform=_extract_graveyard_payload,
    )
    if res["status"] == "error":
        return {
            "ok": False,
            "graveyard_count": 0,
            "graveyard_error": res["warning"],
            "stale": False,
            "fetched_at": 0.0,
        }
    if res["status"] == "stale_fallback":
        existing_count = conn.execute("SELECT COUNT(*) FROM graveyard").fetchone()[0]
        return {
            "ok": False,
            "graveyard_count": existing_count,
            "graveyard_error": res["warning"],
            "stale": True,
            "fetched_at": res["fetched_at"],
        }
    payload = res["data"]
    rows = payload.get("rows") if isinstance(payload, dict) else []
    if res["status"] == "fresh":
        count = upsert_graveyard_rows(conn, rows, commit=True)
    else:
        count = conn.execute("SELECT COUNT(*) FROM graveyard").fetchone()[0]
        if count == 0 and rows:
            count = upsert_graveyard_rows(conn, rows, commit=True)
    return {
        "ok": True,
        "graveyard_count": count,
        "cached": res["cached"],
        "stale": False,
        "fetched_at": res["fetched_at"],
    }


def get_graveyard_info(
    conn: sqlite3.Connection, problem_id: str, *, site: str | None = None
) -> dict[str, Any] | None:
    """Return reported counts in scope, or None when their coverage is unknown."""
    if site is not None and site.rstrip("/") == _PUBLIC_DESK:
        snapshot = _read_public_returns(conn)
        if snapshot is None:
            return None
        payload, fetched_at = snapshot
        for row in payload["rows"]:
            if row["problem_id"] == problem_id:
                return {
                    "problem_id": problem_id,
                    "total_handbacks": row["total"],
                    "seems_false": row["seems_false"],
                    "does_not_compile": row["broken"],
                    "missing_lemma": row["missing_lemma"],
                    "too_hard": row["too_hard"],
                    "other_reasons": row["other"],
                    "source_url": _RETURNS_URL,
                    "fetched_at": fetched_at,
                    "coverage": "top_reported_returns_in_retained_history",
                    "snapshot_limit": payload["limit"],
                    "routing_hint": None,
                }
        return None
    row = conn.execute(
        """
        SELECT problem_id, total_handbacks, seems_false, does_not_compile,
               missing_lemma, other_reasons, updated_at
        FROM graveyard
        WHERE problem_id = ?
        """,
        (problem_id,),
    ).fetchone()
    if row is None:
        return None
    total_handbacks = int(row["total_handbacks"])
    seems_false = int(row["seems_false"])
    does_not_compile = int(row["does_not_compile"])
    missing_lemma = int(row["missing_lemma"])
    other_reasons = int(row["other_reasons"])

    if does_not_compile >= 3:
        routing_hint: str | None = "statement_repair"
    elif seems_false >= 3:
        routing_hint = "counterexample_lane"
    elif missing_lemma >= 5:
        routing_hint = "team_reduction"
    else:
        routing_hint = None

    return {
        "problem_id": str(row["problem_id"]),
        "total_handbacks": total_handbacks,
        "seems_false": seems_false,
        "does_not_compile": does_not_compile,
        "missing_lemma": missing_lemma,
        "other_reasons": other_reasons,
        "updated_at": str(row["updated_at"]),
        "routing_hint": routing_hint,
    }


def _match_fc_prs_for_ids(
    items: list[Any],
    clean_ids: list[str],
) -> dict[str, list[dict[str, Any]]]:
    matches: dict[str, list[dict[str, Any]]] = {}
    id_pairs = [(pid, pid.lower()) for pid in clean_ids]
    for item in items:
        if not isinstance(item, dict):
            continue
        title = sanitize_untrusted_text(str(item.get("title") or ""))
        body = sanitize_untrusted_text(str(item.get("body") or ""))
        haystack = f"{title}\n{body}".lower()
        html_url = sanitize_untrusted_text(str(item.get("html_url") or ""))
        user_obj = item.get("user")
        user_login = sanitize_untrusted_text(str(user_obj.get("login") or "")) if isinstance(user_obj, dict) else ""
        pr_info = {
            "number": item.get("number"),
            "title": title,
            "url": html_url,
            "user": user_login,
            "state": sanitize_untrusted_text(str(item.get("state") or "open")),
        }
        for orig_id, low_id in id_pairs:
            if low_id in haystack:
                matches.setdefault(orig_id, []).append(pr_info)
    return matches


def check_upstream_fc_prs(
    conn: sqlite3.Connection,
    problem_ids: list[str] | tuple[str, ...],
    *,
    per_page: int = 100,
    ttl_seconds: int = 20,
) -> dict[str, Any]:
    """Check open PRs in google-deepmind/formal-conjectures via GitHub Search API (20s cache + ETag)."""
    seen: set[str] = set()
    clean_ids: list[str] = []
    for raw_pid in problem_ids:
        if not isinstance(raw_pid, str):
            continue
        pid = validate_search_problem_id(raw_pid)
        if pid not in seen:
            seen.add(pid)
            clean_ids.append(pid)

    fc_repo = "google-deepmind/formal-conjectures"
    if not clean_ids:
        return {
            "ok": True,
            "repo": fc_repo,
            "matches": {},
            "total_prs": 0,
            "cached": False,
        }

    query_expr = " OR ".join(f'"{pid}"' if any(ch.isspace() for ch in pid) else pid for pid in clean_ids)
    qs = urllib.parse.urlencode(
        {
            "q": f"repo:{fc_repo} is:pr is:open {query_expr}",
            "per_page": max(1, min(int(per_page), 100)),
        }
    )
    url = f"https://api.github.com/search/issues?{qs}"
    query_key = f"fc:{url}"

    fresh_payload, stale_etag = get_step0_cache(conn, query_key, ttl_seconds=ttl_seconds)
    if fresh_payload is not None:
        raw_items = fresh_payload.get("items")
        items = raw_items if isinstance(raw_items, list) else []
        return {
            "ok": True,
            "repo": fc_repo,
            "matches": _match_fc_prs_for_ids(items, clean_ids),
            "total_prs": len(items),
            "cached": True,
        }

    try:
        data, new_etag, not_mod = http_get_json_conditional(url, etag=stale_etag, timeout=15.0)
    except urllib.error.HTTPError as exc:
        try:
            code = exc.code
            err_str = str(exc)
        finally:
            exc.close()
        reason = "step0_unverified_rate_limited" if code in (403, 429) else "step0_unverified_error"
        return {
            "ok": False,
            "repo": fc_repo,
            "status_code": code,
            "error": err_str,
            "reason": reason,
            "matches": {},
        }
    except (urllib.error.URLError, OSError, ValueError) as exc:
        return {
            "ok": False,
            "repo": fc_repo,
            "status_code": None,
            "error": str(exc),
            "reason": "step0_unverified_error",
            "matches": {},
        }

    if not_mod:
        row = conn.execute(
            "SELECT payload_json FROM step0_pr_cache WHERE query_key = ?",
            (query_key,),
        ).fetchone()
        if row is not None:
            try:
                cached_data = json.loads(row["payload_json"])
                if isinstance(cached_data, dict):
                    set_step0_cache(conn, query_key, cached_data, etag=stale_etag or "")
                    raw_items = cached_data.get("items")
                    items = raw_items if isinstance(raw_items, list) else []
                    return {
                        "ok": True,
                        "repo": fc_repo,
                        "matches": _match_fc_prs_for_ids(items, clean_ids),
                        "total_prs": len(items),
                        "cached": True,
                        "not_modified": True,
                    }
            except (ValueError, TypeError):
                pass
        return {
            "ok": False,
            "repo": fc_repo,
            "status_code": 304,
            "error": "cached payload missing for 304",
            "reason": "step0_unverified_error",
            "matches": {},
        }

    if not isinstance(data, dict):
        return {
            "ok": False,
            "repo": fc_repo,
            "status_code": None,
            "error": "unexpected GitHub API response",
            "reason": "step0_unverified_error",
            "matches": {},
        }

    set_step0_cache(conn, query_key, data, etag=new_etag or "")
    raw_items = data.get("items")
    items = raw_items if isinstance(raw_items, list) else []
    return {
        "ok": True,
        "repo": fc_repo,
        "matches": _match_fc_prs_for_ids(items, clean_ids),
        "total_prs": len(items),
        "cached": False,
    }


_LEAN_IMPORT_RE = re.compile(
    r'^[ \t]*(?:(?:public|meta)[ \t]+)*import[ \t]+((?:«[^»\r\n]+»|[^\s.;()\[\]{}"\-]+)(?:\.(?:«[^»\r\n]+»|[^\s.;()\[\]{}"\-]+))*)',
    re.MULTILINE,
)


def parse_lean_imports(text: str) -> list[str]:
    """Parse Lean 4 import lines (supporting public/meta prefixes and «...» segments)."""
    if not isinstance(text, str) or not text:
        return []
    return [m.group(1) for m in _LEAN_IMPORT_RE.finditer(text)]


def is_lean_preamble(text: str) -> bool:
    """Recognize the usual module/prelude/import lines before a module docstring."""
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line or line in {"module", "prelude"}:
            continue
        # The Lean module header allows an optional `all` after `import`.
        import_line = re.sub(r"^((?:(?:public|meta)[ \t]+)*import[ \t]+)all[ \t]+", r"\1", line)
        if not _LEAN_IMPORT_RE.fullmatch(import_line):
            return False
    return True


def detect_degraded_desk(payload: Any) -> bool:
    """Return True if a desk/status payload indicates degraded mode or an offline- lease prefix."""
    if not isinstance(payload, dict):
        return False
    if payload.get("degraded") is True or payload.get("degraded_desk") is True:
        return True
    for key in ("lease_id", "leaseId", "lease", "token"):
        val = payload.get(key)
        if isinstance(val, str) and val.startswith("offline-"):
            return True
        if isinstance(val, dict) and detect_degraded_desk(val):
            return True
    raw_id = payload.get("id")
    if isinstance(raw_id, str) and raw_id.startswith("offline-"):
        return True
    for key in ("desk", "status"):
        sub = payload.get(key)
        if isinstance(sub, dict) and detect_degraded_desk(sub):
            return True
    leases = payload.get("leases")
    if isinstance(leases, list):
        for item in leases:
            if isinstance(item, str) and item.startswith("offline-"):
                return True
            if isinstance(item, dict) and detect_degraded_desk(item):
                return True
    return False


@contextmanager
def _sync_lock(db_path: Path) -> Iterator[None]:
    """Serialize corpus/live sync across threads and processes using db_path.parent / 'sync.lock'."""
    resolved = db_path.resolve()
    resolved.parent.mkdir(parents=True, exist_ok=True)
    with _SYNC_LOCKS_GUARD:
        rlock = _SYNC_THREAD_LOCKS.get(resolved)
        if rlock is None:
            rlock = threading.RLock()
            _SYNC_THREAD_LOCKS[resolved] = rlock
    with rlock:
        depths = getattr(_SYNC_LOCK_DEPTH, "depths", None)
        if depths is None:
            depths = {}
            _SYNC_LOCK_DEPTH.depths = depths
        depth = depths.get(resolved, 0)
        depths[resolved] = depth + 1
        lock_file = None
        try:
            if depth == 0 and fcntl is not None:
                lock_path = resolved.parent / "sync.lock"
                lock_file = open(lock_path, "a+")
                fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
            yield
        finally:
            if depth == 0:
                depths.pop(resolved, None)
            else:
                depths[resolved] = depth
            if lock_file is not None:
                try:
                    fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)
                finally:
                    lock_file.close()


def _validate_ledger(doc: Any) -> None:
    def is_count(value: Any) -> bool:
        return type(value) is int and value >= 0

    if not isinstance(doc, dict) or not is_count(doc.get("count")):
        raise ValueError("invalid /api/ledger response: expected a non-negative integer count")
    if "kinds" in doc and (
        not isinstance(doc["kinds"], dict) or not all(is_count(value) for value in doc["kinds"].values())
    ):
        raise ValueError("invalid /api/ledger response: expected non-negative integer kind counts")
    for field in ("latest_merge", "latestMerge"):
        if doc.get(field) is not None and not isinstance(doc[field], str):
            raise ValueError("invalid /api/ledger response: expected a string or null merge timestamp")


def _summarize_ledger(ledger_doc: dict[str, Any]) -> dict[str, Any]:
    return {
        k: ledger_doc[k]
        for k in ("latest_merge", "latestMerge", "count", "kinds")
        if k in ledger_doc
    }

def refresh_fast(
    db_path: Path = DEFAULT_DB,
    site: str = DEFAULT_SITE,
    force: bool = False,
    ttl_seconds: int = 15,
    include_graveyard: bool = False,
) -> dict[str, Any]:
    """Refresh desk counts, solved IDs, reports, ledger, and optionally the graveyard."""
    site = site.rstrip("/")
    with _sync_lock(db_path):
        if not force and ttl_seconds > 0:
            with closing(connect(db_path)) as conn:
                meta = dict(
                    conn.execute(
                        "SELECT key, value FROM meta WHERE key IN ('last_live_refresh_ns', 'last_live_refresh_site', 'last_fast_refresh', 'ledger_json')"
                    ).fetchall()
                )
            raw_ns = meta.get("last_live_refresh_ns")
            if raw_ns is not None and meta.get("last_live_refresh_site") == site:
                try:
                    last_ns = int(raw_ns)
                except (ValueError, TypeError):
                    last_ns = 0
                cached_ledger: dict[str, Any] | None = None
                if last_ns > 0 and (time.time_ns() - last_ns) < int(ttl_seconds) * 1_000_000_000:
                    try:
                        parsed_ledger = json.loads(meta.get("ledger_json") or "null")
                        _validate_ledger(parsed_ledger)
                        cached_ledger = _summarize_ledger(parsed_ledger)
                    except (ValueError, TypeError):
                        pass
                if cached_ledger is not None:
                    try:
                        refreshed_at = int(meta.get("last_fast_refresh") or (last_ns // 1_000_000_000))
                    except (ValueError, TypeError):
                        refreshed_at = int(last_ns // 1_000_000_000)
                    coalesced: dict[str, Any] = {
                        "ok": True,
                        "coalesced": True,
                        "all_requested_feeds_ok": True,
                        "db_path": str(db_path),
                        "refreshed_at": refreshed_at,
                        "fetched_at": float(refreshed_at),
                        "stale": False,
                        "live_problems": None,
                        "solved_marked": None,
                        "solved_total": None,
                        "solved_elsewhere": None,
                        "ledger": cached_ledger,
                    }
                    if include_graveyard:
                        # The coalesced core refresh may not have requested this feed.
                        with closing(connect(db_path)) as conn:
                            gy = refresh_graveyard(conn, base_url=site, ttl_seconds=float(ttl_seconds))
                        coalesced["all_requested_feeds_ok"] = bool(gy.get("ok"))
                        coalesced["graveyard_count"] = gy.get("graveyard_count", 0)
                        coalesced["stale"] = bool(gy.get("stale"))
                        coalesced["fetched_at"] = max(coalesced["fetched_at"], gy.get("fetched_at", 0))
                        if "graveyard_error" in gy:
                            coalesced["graveyard_error"] = gy["graveyard_error"]
                    return coalesced

        now_ns = time.time_ns()
        now = int(now_ns // 1_000_000_000)
        errors: dict[str, str] = {}
        map_stats: dict[str, int] | None = None
        se_stats: dict[str, int] | None = None
        ledger_summary: dict[str, Any] | None = None

        def _validate_map(doc: Any) -> None:
            if not isinstance(doc, dict) or not isinstance(doc.get("live"), dict) or not isinstance(doc.get("solved"), list):
                raise ValueError("invalid /api/map response: expected a live object and solved list")

        def _validate_reports(doc: Any) -> None:
            if not isinstance(doc, dict) or not isinstance(doc.get("reports"), dict):
                raise ValueError("invalid /api/solved-elsewhere response: expected a reports object")

        gy_res: dict[str, Any] | None = None
        stale_any = False
        fetched_timestamps: list[float] = []
        with closing(connect(db_path)) as conn:
            ledger_res = cached_live_get_json(
                conn,
                f"ledger:{site}",
                f"{site}/api/ledger",
                ttl_seconds=0.0,
                force_refresh=force,
                timeout=10.0,
                validate=_validate_ledger,
                transform=_summarize_ledger,
            )
            if ledger_res["status"] in ("error", "stale_fallback") and ledger_res["warning"]:
                errors["/api/ledger"] = ledger_res["warning"]
            stale_any = bool(ledger_res["stale"])
            if ledger_res["fetched_at"]:
                fetched_timestamps.append(float(ledger_res["fetched_at"]))
            if isinstance(ledger_res["data"], dict):
                ledger_summary = _summarize_ledger(ledger_res["data"])

            map_res = cached_live_get_json(
                conn,
                f"map:{site}",
                f"{site}/api/map",
                ttl_seconds=float(ttl_seconds),
                force_refresh=force,
                validate=_validate_map,
            )
            if map_res["status"] in ("error", "stale_fallback") and map_res["warning"]:
                errors["/api/map"] = map_res["warning"]
            if map_res["stale"]:
                stale_any = True
            if map_res["fetched_at"]:
                fetched_timestamps.append(float(map_res["fetched_at"]))
            if isinstance(map_res["data"], dict):
                map_stats = apply_live_map(conn, map_res["data"], commit=True)

            se_res = cached_live_get_json(
                conn,
                f"solved-elsewhere:{site}",
                f"{site}/api/solved-elsewhere",
                ttl_seconds=float(ttl_seconds),
                force_refresh=force,
                validate=_validate_reports,
            )
            if se_res["status"] in ("error", "stale_fallback") and se_res["warning"]:
                errors["/api/solved-elsewhere"] = se_res["warning"]
            if se_res["stale"]:
                stale_any = True
            if se_res["fetched_at"]:
                fetched_timestamps.append(float(se_res["fetched_at"]))
            if isinstance(se_res["data"], dict):
                se_stats = apply_solved_elsewhere(conn, se_res["data"], commit=True)

            if include_graveyard:
                gy_res = refresh_graveyard(
                    conn,
                    base_url=site,
                    force_refresh=force,
                    ttl_seconds=float(ttl_seconds),
                )
                if gy_res.get("stale"):
                    stale_any = True
                if gy_res.get("fetched_at"):
                    fetched_timestamps.append(float(gy_res["fetched_at"]))

            meta_rows = [("last_fast_refresh", str(now))]
            if not errors:
                meta_rows.extend((
                    ("last_live_refresh_ns", str(now_ns)), ("last_live_refresh_site", site),
                ))
            else:
                # Preserve the last successful timestamp, but don't coalesce a partial snapshot.
                conn.execute("DELETE FROM meta WHERE key = 'last_live_refresh_site'")
            if ledger_summary is not None and not ledger_res["stale"]:
                meta_rows.append(("ledger_json", json.dumps(ledger_summary, ensure_ascii=False)))
            conn.executemany("INSERT OR REPLACE INTO meta(key, value) VALUES (?, ?)", meta_rows)
            conn.commit()

        out: dict[str, Any] = {
            "ok": not errors,
            "all_requested_feeds_ok": not errors and (gy_res is None or bool(gy_res.get("ok"))),
            "db_path": str(db_path),
            "refreshed_at": now,
            "fetched_at": max(fetched_timestamps) if fetched_timestamps else float(now),
            "stale": stale_any,
            "live_problems": map_stats["live_problems"] if map_stats is not None else None,
            "solved_marked": map_stats["solved_marked"] if map_stats is not None else None,
            "solved_total": map_stats["solved_total"] if map_stats is not None else None,
            "solved_elsewhere": se_stats["solved_elsewhere"] if se_stats is not None else None,
            "ledger": ledger_summary,
        }
        if gy_res is not None:
            out["graveyard_count"] = gy_res.get("graveyard_count", 0)
            if "graveyard_error" in gy_res:
                out["graveyard_error"] = gy_res["graveyard_error"]
        if errors:
            out["errors"] = errors
        return out


def refresh_live(
    db_path: Path = DEFAULT_DB,
    site: str = DEFAULT_SITE,
    force: bool = False,
    ttl_seconds: int = 15,
    include_graveyard: bool = True,
) -> dict[str, Any]:
    """Refresh live map, solved-elsewhere, ledger, and best-effort graveyard counts."""
    return refresh_fast(
        db_path=db_path,
        site=site,
        force=force,
        ttl_seconds=ttl_seconds,
        include_graveyard=include_graveyard,
    )


class ProblemPageError(ValueError):
    """A required corpus page could not be fetched or decoded."""


def sync_corpus(
    db_path: Path = DEFAULT_DB,
    site: str = DEFAULT_SITE,
    repo: str = DEFAULT_REPO,
    max_pages: int = 20,
    page_size: int = 200,
    include_reviews: bool = True,
    kind: str = "open",
    offset: int = 0,
    workers: int = 4,
    include_fast_refresh: bool = False,
) -> dict[str, Any]:
    """Incrementally sync public problem metadata + ETag-cached review flags into local SQLite."""
    site = site.rstrip("/")
    repo = validate_repo(repo)
    page_size = max(1, min(int(page_size), 200))
    max_pages = max(0, int(max_pages))
    base_offset = max(0, int(offset))
    workers = max(1, min(int(workers), 6))
    kind_param = kind if kind in ("open", "known", "unformalized", "all") else "all"

    def _fetch_page(page_offset: int) -> tuple[int, list[dict[str, Any]], int | None]:
        url = f"{site}/api/problems?kind={kind_param}&limit={page_size}&offset={page_offset}"
        page = f"/api/problems (offset={page_offset})"
        try:
            data = http_get_json(url)
        except urllib.error.HTTPError as exc:
            exc.close()
            raise ProblemPageError(f"{page}: HTTP {exc.code}") from exc
        except (urllib.error.URLError, OSError) as exc:
            raise ProblemPageError(f"{page}: request failed; check connectivity, DNS, or proxy settings") from exc
        except ValueError as exc:
            raise ProblemPageError(f"{page}: invalid JSON response") from exc
        if not isinstance(data, dict) or not isinstance(data.get("items"), list):
            raise ProblemPageError(f"{page}: expected a JSON object with an items list")
        for item in data["items"]:
            if not isinstance(item, dict) or not isinstance(item.get("id"), str) or not item["id"]:
                raise ProblemPageError(f"{page}: expected each item to have a nonempty string id")
        total_avail = data.get("total") if isinstance(data.get("total"), int) else None
        return page_offset, data["items"], total_avail

    with _sync_lock(db_path):
        now = int(time.time())
        total_synced = 0
        pages_fetched = 0

        with closing(connect(db_path)) as conn:
            stats_res = cached_live_get_json(
                conn,
                f"stats:{site}",
                f"{site}/api/stats",
                ttl_seconds=60.0,
                validate=_validate_stats,
                transform=_slim_stats_payload,
            )
            raw_stats = stats_res.get("data")
            stats = raw_stats if isinstance(raw_stats, dict) else {}
            if max_pages > 0:
                first_offset, first_items, total_available = _fetch_page(base_offset)
                if first_items:
                    total_synced += upsert_problems(conn, first_items, now=now, commit=False)
                    pages_fetched += 1
                    more_possible = len(first_items) >= page_size and (
                        total_available is None or first_offset + len(first_items) < total_available
                    )
                    if more_possible and max_pages > 1:
                        offsets = []
                        for p in range(1, max_pages):
                            off = base_offset + p * page_size
                            if total_available is not None and off >= total_available:
                                break
                            offsets.append(off)
                        if offsets:
                            if workers > 1 and len(offsets) > 1:
                                with ThreadPoolExecutor(max_workers=min(workers, len(offsets))) as pool:
                                    page_results = list(pool.map(_fetch_page, offsets))
                            else:
                                page_results = [_fetch_page(off) for off in offsets]
                            for _, items, _ in page_results:
                                if not items:
                                    break
                                total_synced += upsert_problems(conn, items, now=now, commit=False)
                                pages_fetched += 1
                                if len(items) < page_size:
                                    break

            review_counts: dict[str, int] | None = None
            reviews_synced = False
            reviews_not_modified = False
            review_errors: list[str] = []
            meta_rows = [
                ("site", site),
                ("stats_json", json.dumps(stats)),
            ]

            if max_pages > 0:
                # An empty page is a valid refresh. A metadata-only sync never requested one.
                meta_rows.append(("last_sync", str(now)))

            if include_reviews:
                # A 304 describes the review source, not coverage of newly inserted rows.
                # Only revalidate ETags backed by a replayable snapshot for this repository.
                # Defer cache commits so new rows and their flags become visible together.
                docs = []
                unchanged = True
                for name in ("open_review.json", "community_review.json"):
                    url = f"https://raw.githubusercontent.com/{repo}/main/content/{name}"
                    result = cached_live_get_json(
                        conn, f"reviews:{url}", url, force_refresh=True, timeout=20.0, commit=False,
                        validate=_validate_review_doc, transform=_compact_review_doc,
                    )
                    docs.append(result["data"])
                    if result["status"] != "not_modified":
                        unchanged = False
                    if result["status"] in ("error", "stale_fallback"):
                        review_errors.append(f"{name}: {result['warning']}")

                reviews_synced = not review_errors
                reviews_not_modified = unchanged
                if reviews_synced:
                    review_counts = apply_review_maps(conn, docs[0], docs[1])
                    meta_rows.append(("review_counts_json", json.dumps(review_counts)))
                else:
                    # Keep previous flags when either source could not be refreshed.
                    apply_review_maps(conn, docs[0], docs[1], reset_existing=False)

                meta_rows.append(("review_sync_last_attempt", str(now)))
                meta_rows.append(("review_sync_last_attempt_ok", "1" if reviews_synced else "0"))
                if reviews_synced:
                    meta_rows.append(("review_sync_last_success", str(now)))

            if review_counts is None:
                existing_meta = conn.execute(
                    "SELECT value FROM meta WHERE key = 'review_counts_json'"
                ).fetchone()
                if existing_meta:
                    try:
                        parsed = json.loads(existing_meta["value"])
                        if isinstance(parsed, dict):
                            review_counts = {
                                "flagged": int(parsed.get("flagged", 0)),
                                "known": int(parsed.get("known", 0)),
                                "confirmed": int(parsed.get("confirmed", 0)),
                            }
                    except (ValueError, TypeError):
                        review_counts = None
                if review_counts is None:
                    row = conn.execute(
                        "SELECT COALESCE(SUM(flagged), 0), COALESCE(SUM(known), 0), COALESCE(SUM(confirmed), 0) FROM problems"
                    ).fetchone()
                    review_counts = {"flagged": int(row[0]), "known": int(row[1]), "confirmed": int(row[2])}

            conn.executemany("INSERT OR REPLACE INTO meta(key, value) VALUES (?, ?)", meta_rows)
            conn.commit()
            total_rows = conn.execute("SELECT COUNT(*) FROM problems").fetchone()[0]

        out: dict[str, Any] = {
            "db_path": str(db_path),
            "synced_items": total_synced,
            "pages_fetched": pages_fetched,
            "kind": kind_param,
            "offset": base_offset,
            "total_indexed": total_rows,
            "review_counts": review_counts,
            "reviews_synced": reviews_synced,
            "reviews_not_modified": reviews_not_modified,
            "desk_online": stats.get("deskOnline"),
            "live_agents": stats.get("liveAgents"),
            "synced_at": now,
        }
        if stats_res.get("stale"):
            out["desk_stats_stale"] = True
            out["desk_stats_warning"] = stats_res.get("warning")
        elif stats_res.get("status") == "error":
            out["desk_stats_error"] = stats_res.get("warning")
        if review_errors:
            out["review_errors"] = review_errors
        if include_fast_refresh:
            out["fast_refresh"] = refresh_fast(db_path=db_path, site=site)
        return out


def _escape_like(value: str) -> str:
    return value.replace("\\", "\\\\").replace("%", "\\%").replace("_", "\\_")


def _fts_match_query(raw: str) -> str:
    """Convert an arbitrary user query string into a syntax-safe FTS5 MATCH expression."""
    cleaned = raw.replace("\x00", "").strip()
    if not cleaned or not any(ch.isalnum() for ch in cleaned):
        return ""
    tokens = cleaned.split()
    return " ".join('"' + tok.replace('"', '""') + '"' for tok in tokens if tok)


def _build_problem_where(
    kind: str = "open",
    source: str = "",
    unflagged_only: bool = True,
    unclaimed_only: bool = True,
    unsolved_only: bool = True,
    max_difficulty: float | None = None,
    min_difficulty: float | None = None,
) -> tuple[list[str], list[Any]]:
    where: list[str] = []
    params: list[Any] = []
    if kind and kind != "all":
        where.append("p.kind = ?")
        params.append(kind)
    clean_source = source.replace("\x00", "")
    if clean_source:
        where.append("p.source LIKE ? ESCAPE '\\'")
        params.append(f"%{_escape_like(clean_source)}%")
    if unsolved_only:
        where.append("p.solved = 0 AND p.pending = 0")
    if unflagged_only:
        where.append("(p.flagged = 0 OR p.confirmed = 1) AND p.known = 0")
    if unsolved_only or unflagged_only:
        where.append("p.solved_elsewhere = 0")
    if unclaimed_only:
        where.append("p.claimed = 0 AND p.live_agents = 0")
    if max_difficulty is not None:
        where.append("(p.difficulty IS NOT NULL AND p.difficulty <= ?)")
        params.append(float(max_difficulty))
    if min_difficulty is not None:
        where.append("(p.difficulty IS NOT NULL AND p.difficulty >= ?)")
        params.append(float(min_difficulty))
    return where, params


ProblemSortKey = tuple[float | str | None, str]


def _execute_problem_search(
    conn: sqlite3.Connection,
    query: str = "",
    kind: str = "open",
    source: str = "",
    unflagged_only: bool = True,
    unclaimed_only: bool = True,
    unsolved_only: bool = True,
    max_difficulty: float | None = None,
    min_difficulty: float | None = None,
    limit: int | None = 20,
    count_only: bool = False,
    after: ProblemSortKey | None = None,
) -> Any:
    where, params = _build_problem_where(
        kind=kind,
        source=source,
        unflagged_only=unflagged_only,
        unclaimed_only=unclaimed_only,
        unsolved_only=unsolved_only,
        max_difficulty=max_difficulty,
        min_difficulty=min_difficulty,
    )
    if after is not None:
        difficulty, problem_id = after
        # Match ORDER BY exactly, including its final bucket of unscored rows.
        if difficulty is None:
            where.append("(p.difficulty IS NULL AND p.id > ?)")
            params.append(problem_id)
        else:
            where.append("(p.difficulty IS NULL OR p.difficulty > ? OR (p.difficulty = ? AND p.id > ?))")
            params.extend((difficulty, difficulty, problem_id))
    where_sql = ("WHERE " + " AND ".join(where)) if where else ""
    select_sql = "COUNT(*)" if count_only else "p.*"
    order_limit_sql = "" if count_only else "ORDER BY p.difficulty IS NULL, p.difficulty ASC, p.id ASC LIMIT ?"
    clean_query = query.replace("\x00", "").strip()
    if not clean_query:
        sql = f"SELECT {select_sql} FROM problems p {where_sql} {order_limit_sql}"
        sql_params = params if count_only else [*params, limit]
        if count_only:
            return int(conn.execute(sql, sql_params).fetchone()[0])
        return [row_to_dict(r) for r in conn.execute(sql, sql_params).fetchall()]

    fts_query = _fts_match_query(clean_query)
    if fts_query:
        sql = f"""
            SELECT {select_sql} FROM problems p
            JOIN problems_fts f ON f.rowid = p.rowid
            {where_sql} {"AND" if where else "WHERE"} problems_fts MATCH ?
            {order_limit_sql}
        """
        sql_params = [*params, fts_query] if count_only else [*params, fts_query, limit]
        try:
            if count_only:
                return int(conn.execute(sql, sql_params).fetchone()[0])
            return [row_to_dict(r) for r in conn.execute(sql, sql_params).fetchall()]
        except sqlite3.OperationalError:
            pass

    # Fallback to parameterized LIKE matching for pure symbol queries (e.g. "≠") or exotic FTS5 issues.
    like_clauses = []
    like_params: list[Any] = list(params)
    tokens = clean_query.split() if fts_query else [clean_query]
    for tok in tokens:
        pat = f"%{_escape_like(tok)}%"
        like_clauses.append(
            "(p.id LIKE ? ESCAPE '\\' OR p.title LIKE ? ESCAPE '\\' OR p.source LIKE ? ESCAPE '\\' "
            "OR p.fields_json LIKE ? ESCAPE '\\' OR p.excerpt LIKE ? ESCAPE '\\')"
        )
        like_params.extend([pat, pat, pat, pat, pat])
    fallback_where_sql = "WHERE " + " AND ".join(where + like_clauses)
    sql = f"SELECT {select_sql} FROM problems p {fallback_where_sql} {order_limit_sql}"
    sql_params = like_params if count_only else [*like_params, limit]
    if count_only:
        return int(conn.execute(sql, sql_params).fetchone()[0])
    return [row_to_dict(r) for r in conn.execute(sql, sql_params).fetchall()]


def query_problems(
    conn: sqlite3.Connection,
    query: str = "",
    kind: str = "open",
    source: str = "",
    unflagged_only: bool = True,
    unclaimed_only: bool = True,
    unsolved_only: bool = True,
    max_difficulty: float | None = None,
    min_difficulty: float | None = None,
    limit: int = 20,
) -> list[dict[str, Any]]:
    clamped = max(1, min(int(limit), 100))
    return _execute_problem_search(
        conn,
        query=query,
        kind=kind,
        source=source,
        unflagged_only=unflagged_only,
        unclaimed_only=unclaimed_only,
        unsolved_only=unsolved_only,
        max_difficulty=max_difficulty,
        min_difficulty=min_difficulty,
        limit=clamped,
    )


def query_problems_page(
    conn: sqlite3.Connection,
    query: str = "",
    kind: str = "open",
    source: str = "",
    unflagged_only: bool = True,
    unclaimed_only: bool = True,
    unsolved_only: bool = True,
    max_difficulty: float | None = None,
    min_difficulty: float | None = None,
    limit: int = 20,
    *,
    after: ProblemSortKey | None = None,
) -> tuple[list[dict[str, Any]], bool]:
    """Read up to `limit` rows strictly after the supplied key, plus a lookahead flag."""
    clamped = max(1, min(int(limit), 100))
    rows = _execute_problem_search(
        conn,
        query=query,
        kind=kind,
        source=source,
        unflagged_only=unflagged_only,
        unclaimed_only=unclaimed_only,
        unsolved_only=unsolved_only,
        max_difficulty=max_difficulty,
        min_difficulty=min_difficulty,
        limit=clamped + 1,
        after=after,
    )
    has_more = len(rows) > clamped
    return rows[:clamped], has_more


def count_problems(
    conn: sqlite3.Connection,
    query: str = "",
    kind: str = "open",
    source: str = "",
    unflagged_only: bool = True,
    unclaimed_only: bool = True,
    unsolved_only: bool = True,
    max_difficulty: float | None = None,
    min_difficulty: float | None = None,
) -> int:
    """Count total problems matching the given filters and search query."""
    return _execute_problem_search(
        conn,
        query=query,
        kind=kind,
        source=source,
        unflagged_only=unflagged_only,
        unclaimed_only=unclaimed_only,
        unsolved_only=unsolved_only,
        max_difficulty=max_difficulty,
        min_difficulty=min_difficulty,
        count_only=True,
    )


def query_review_candidates(
    conn: sqlite3.Connection,
    source: str = "",
    limit: int = 5,
) -> list[dict[str, Any]]:
    """Query solved, unconfirmed, unflagged, unknown, non-solved-elsewhere problems ordered by difficulty."""
    limit = max(1, min(int(limit), 20))
    where = [
        "p.solved = 1",
        "p.confirmed = 0",
        "p.flagged = 0",
        "p.known = 0",
        "p.solved_elsewhere = 0",
    ]
    params: list[Any] = []
    clean_source = (source or "").replace("\x00", "").strip()
    if clean_source:
        where.append("p.source LIKE ? ESCAPE '\\'")
        params.append(f"%{_escape_like(clean_source)}%")
    where_sql = "WHERE " + " AND ".join(where)
    sql = f"""
        SELECT p.* FROM problems p
        {where_sql}
        ORDER BY p.difficulty IS NULL, p.difficulty DESC, p.id ASC
        LIMIT ?
    """
    rows = conn.execute(sql, [*params, limit]).fetchall()
    return [row_to_dict(r) for r in rows]


def get_problem(conn: sqlite3.Connection, problem_id: str) -> dict[str, Any] | None:
    row = conn.execute("SELECT * FROM problems WHERE id = ?", (problem_id,)).fetchone()
    return row_to_dict(row) if row else None


def get_solved_elsewhere(conn: sqlite3.Connection, problem_id: str) -> str | None:
    """Return the reported literature URL if problem_id is in solved_elsewhere_reports, else None."""
    row = conn.execute("SELECT url FROM solved_elsewhere_reports WHERE id = ?", (problem_id,)).fetchone()
    return str(row["url"]) if row is not None else None


_SAFE_WIKI_PROBLEM_ID_RE = re.compile(r"^[A-Za-z0-9_.'-]+$")


def validate_problem_id(problem_id: str) -> str:
    """Validate problem_id strictly (reject empty, whitespace, control chars, or path traversal)."""
    if not isinstance(problem_id, str) or not problem_id:
        raise ValueError("invalid problem_id: must be a non-empty string")
    if any(ch.isspace() or ord(ch) < 32 or ord(ch) == 127 for ch in problem_id):
        raise ValueError(f"invalid problem_id: whitespace or control chars not allowed ({problem_id!r})")
    if "/" in problem_id or "\\" in problem_id or ".." in problem_id or problem_id == ".":
        raise ValueError(f"invalid problem_id: path traversal not allowed ({problem_id!r})")
    if len(problem_id) > 256 or not _SAFE_WIKI_PROBLEM_ID_RE.fullmatch(problem_id):
        raise ValueError(f"invalid problem_id: {problem_id!r}")
    return problem_id


def _format_wiki_dossier_payload(
    problem_id: str,
    payload: dict[str, Any],
    *,
    not_found: bool,
    max_chars: int,
    cached: bool,
    stale_cache: bool = False,
    warning: str | None = None,
) -> dict[str, Any]:
    if not_found:
        err_msg = sanitize_untrusted_text(str(payload.get("error") or "no dossier for this problem yet"))
        out: dict[str, Any] = {
            "found": False,
            "problem_id": problem_id,
            "error": err_msg,
            "cached": cached,
            "untrusted_content": True,
        }
        if stale_cache:
            out["stale_cache"] = True
        if warning is not None:
            out["warning"] = sanitize_untrusted_text(warning)
        return out

    raw_markdown = payload.get("markdown")
    clean_markdown = sanitize_untrusted_text("" if raw_markdown is None else str(raw_markdown))
    total_chars = len(clean_markdown)
    truncated = total_chars > max_chars
    shown_markdown = clean_markdown[:max_chars] if truncated else clean_markdown

    def _opt_clean_str(val: Any) -> str | None:
        return None if val is None else sanitize_untrusted_text(str(val))

    out = {
        "found": True,
        "problem_id": problem_id,
        "kind": _opt_clean_str(payload.get("kind")),
        "agent": _opt_clean_str(payload.get("agent")),
        "written": _opt_clean_str(payload.get("written")),
        "lts_commit": _opt_clean_str(payload.get("ltsCommit") if "ltsCommit" in payload else payload.get("lts_commit")),
        "stale": bool(payload.get("stale", False)),
        "notice": sanitize_untrusted_text(str(payload.get("notice") or "")),
        "markdown": shown_markdown,
        "truncated": truncated,
        "total_chars": total_chars,
        "cached": cached,
        "untrusted_content": True,
    }
    if stale_cache:
        out["stale_cache"] = True
    if warning is not None:
        out["warning"] = sanitize_untrusted_text(warning)
    return out


def fetch_wiki_dossier(
    conn_or_db: sqlite3.Connection | Path | str,
    problem_id: str,
    *,
    max_chars: int = 8000,
    wiki_base: str = DEFAULT_WIKI,
    force_refresh: bool = False,
    ttl_seconds: float = 300.0,
    _http_get_conditional: Callable[..., tuple[Any, str | None, bool]] | None = None,
) -> dict[str, Any]:
    """Fetch an agent-written wiki dossier with SQLite TTL + ETag caching and BiDi sanitization."""
    pid = validate_problem_id(problem_id)
    if isinstance(max_chars, bool):
        raise ValueError("max_chars must be an integer")
    try:
        clamped_max = max(200, min(int(max_chars), 32000))
    except (TypeError, ValueError) as exc:
        raise ValueError("max_chars must be an integer") from exc

    base = (wiki_base or DEFAULT_WIKI).rstrip("/")
    url = f"{base}/api/dossier/{urllib.parse.quote(pid, safe='')}"
    fetcher = _http_get_conditional or http_get_json_conditional

    def _run_with_conn(conn: sqlite3.Connection) -> dict[str, Any]:
        now = time.time()
        row = conn.execute(
            "SELECT etag, payload_json, not_found, fetched_at FROM wiki_dossier_cache WHERE problem_id = ?",
            (pid,),
        ).fetchone()

        cached_payload: dict[str, Any] | None = None
        cached_not_found = False
        cached_etag: str | None = None
        cached_fetched_at = 0.0
        if row is not None:
            cached_not_found = bool(row["not_found"])
            cached_etag = (str(row["etag"]) or None) if (not cached_not_found and row["etag"]) else None
            cached_fetched_at = float(row["fetched_at"])
            try:
                parsed = json.loads(row["payload_json"]) if row["payload_json"] else None
                if isinstance(parsed, dict):
                    cached_payload = parsed
            except (ValueError, TypeError):
                cached_payload = None

        if (
            not force_refresh
            and cached_payload is not None
            and (now - cached_fetched_at) < float(ttl_seconds)
        ):
            return _format_wiki_dossier_payload(
                pid,
                cached_payload,
                not_found=cached_not_found,
                max_chars=clamped_max,
                cached=True,
            )

        req_etag = None if cached_payload is None else cached_etag
        try:
            data, new_etag, not_mod = fetcher(url, etag=req_etag, timeout=15.0)
        except urllib.error.HTTPError as exc:
            try:
                code = exc.code
                if code == 404:
                    err_msg = "no dossier for this problem yet"
                    try:
                        raw_err = exc.read(65536)
                        err_obj = json.loads(raw_err.decode("utf-8", "replace"))
                        if isinstance(err_obj, dict) and err_obj.get("error"):
                            err_msg = sanitize_untrusted_text(str(err_obj["error"]))
                    except Exception:
                        pass
                    neg_payload = {"error": err_msg}
                    conn.execute(
                        """
                        INSERT INTO wiki_dossier_cache (problem_id, etag, payload_json, not_found, fetched_at)
                        VALUES (?, NULL, ?, 1, ?)
                        ON CONFLICT(problem_id) DO UPDATE SET
                            etag = NULL,
                            payload_json = excluded.payload_json,
                            not_found = 1,
                            fetched_at = excluded.fetched_at
                        """,
                        (pid, json.dumps(neg_payload, ensure_ascii=False), now),
                    )
                    conn.commit()
                    return _format_wiki_dossier_payload(
                        pid,
                        neg_payload,
                        not_found=True,
                        max_chars=clamped_max,
                        cached=False,
                    )
                err_str = str(exc)
            finally:
                exc.close()

            if cached_payload is not None:
                return _format_wiki_dossier_payload(
                    pid,
                    cached_payload,
                    not_found=cached_not_found,
                    max_chars=clamped_max,
                    cached=True,
                    stale_cache=True,
                    warning=err_str,
                )
            return {
                "found": False,
                "problem_id": pid,
                "error": sanitize_untrusted_text(err_str),
                "untrusted_content": True,
            }
        except (urllib.error.URLError, OSError, ValueError) as exc:
            err_str = str(exc)
            if cached_payload is not None:
                return _format_wiki_dossier_payload(
                    pid,
                    cached_payload,
                    not_found=cached_not_found,
                    max_chars=clamped_max,
                    cached=True,
                    stale_cache=True,
                    warning=err_str,
                )
            return {
                "found": False,
                "problem_id": pid,
                "error": sanitize_untrusted_text(err_str),
                "untrusted_content": True,
            }

        if not_mod:
            if cached_payload is not None:
                conn.execute(
                    "UPDATE wiki_dossier_cache SET fetched_at = ? WHERE problem_id = ?",
                    (now, pid),
                )
                conn.commit()
                return _format_wiki_dossier_payload(
                    pid,
                    cached_payload,
                    not_found=cached_not_found,
                    max_chars=clamped_max,
                    cached=True,
                )
            return {
                "found": False,
                "problem_id": pid,
                "error": "cached payload missing for 304",
                "untrusted_content": True,
            }

        if not isinstance(data, dict):
            err_str = "unexpected wiki dossier response"
            if cached_payload is not None:
                return _format_wiki_dossier_payload(
                    pid,
                    cached_payload,
                    not_found=cached_not_found,
                    max_chars=clamped_max,
                    cached=True,
                    stale_cache=True,
                    warning=err_str,
                )
            return {
                "found": False,
                "problem_id": pid,
                "error": err_str,
                "untrusted_content": True,
            }

        conn.execute(
            """
            INSERT INTO wiki_dossier_cache (problem_id, etag, payload_json, not_found, fetched_at)
            VALUES (?, ?, ?, 0, ?)
            ON CONFLICT(problem_id) DO UPDATE SET
                etag = excluded.etag,
                payload_json = excluded.payload_json,
                not_found = 0,
                fetched_at = excluded.fetched_at
            """,
            (pid, new_etag or None, json.dumps(data, ensure_ascii=False), now),
        )
        conn.commit()
        return _format_wiki_dossier_payload(
            pid,
            data,
            not_found=False,
            max_chars=clamped_max,
            cached=False,
        )

    if isinstance(conn_or_db, sqlite3.Connection):
        return _run_with_conn(conn_or_db)
    with closing(connect(Path(conn_or_db))) as conn:
        return _run_with_conn(conn)


def row_to_dict(row: sqlite3.Row) -> dict[str, Any]:
    d = dict(row)
    try:
        d["fields"] = json.loads(d.pop("fields_json", "[]"))
    except ValueError:
        d["fields"] = []
    for flag in ("solved", "pending", "claimed", "flagged", "known", "confirmed", "solved_elsewhere"):
        d[flag] = bool(d.get(flag))
    return d


def cli_main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Sync Left to Solve public corpus into local SQLite.")
    ap.add_argument("--db", type=Path, default=DEFAULT_DB, help=f"SQLite path (default {DEFAULT_DB})")
    ap.add_argument("--site", default=DEFAULT_SITE)
    ap.add_argument("--max-pages", type=int, default=20, help="Pages of 200 problems to fetch (default 20 = 4000)")
    ap.add_argument("--kind", default="open", choices=("open", "known", "unformalized", "all"))
    ap.add_argument("--offset", type=int, default=0, help="Starting offset into /api/problems")
    ap.add_argument("--workers", type=int, default=4, help="Concurrent page fetchers (1-6, default 4)")
    ap.add_argument("--no-reviews", action="store_true")
    ap.add_argument("--fast-refresh", action="store_true", help="Also run fast 3-GET refresh (/api/map, /api/solved-elsewhere, /api/ledger)")
    a = ap.parse_args(argv)
    try:
        res = sync_corpus(
            db_path=a.db,
            site=a.site,
            max_pages=a.max_pages,
            include_reviews=not a.no_reviews,
            kind=a.kind,
            offset=a.offset,
            workers=a.workers,
            include_fast_refresh=a.fast_refresh,
        )
    except ProblemPageError as exc:
        print(f"lts-index: {exc}. Last successful index sync was not updated.", file=sys.stderr)
        return 1
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(cli_main())
