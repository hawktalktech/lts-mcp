"""Prior-art collision checker: is this problem already solved somewhere else?

Motivation: template case erdos-530 / LTS PR #287860 -- Conjectures.io certified a
solution 2026-12-04, LTS merged its own 2026-12-10. Swarm effort is the scarce
resource; spending it re-solving a problem whose answer already exists (or whose
statement is already formalized upstream) is pure waste. This module is the
advisory check an agent runs *before* claiming work. It never blocks a claim --
it returns a verdict for the agent/maintainer to act on.

Three tiers, cheapest first:

Tier 1 -- local-mirror join. Mirrors cached on disk (refresh_mirrors / the
``lts_prior_art_refresh`` tool), joined by normalized problem id:
  * erdosproblems.com ``data/problems.yaml`` (teorth/erdosproblems): informal /
    formal status per Erdos number.
  * LTS ``/api/solved-elsewhere`` reports + ``content/open_review.json``
    (lefttosolve2/open-math-agents): maintainer/community known-solved flags.
  * formal-conjectures ``@[category research solved]`` tags, scanned from a
    local checkout (``LTS_FC_DIR``) -- no bulk GitHub fetching.
  * Conjectures.io / Palomar Registry: no verified public JSON endpoint as of
    2026-12, so these are drop-in local mirrors (``conjectures_io.json`` /
    ``palomar.json`` in the mirror dir, generic list format -- see
    parse_registry_json). Refresh preserves them; it never invents data.

Tier 2 -- live delta (opt-in, ``live=True``): free endpoints only, disk-cached
with TTL, polite spacing. MathOverflow + Math StackExchange search (answers
*and* comments -- solutions often live in comments), arXiv abstract search
(self-collision: the "open" problem may be a theorem in a recent paper),
OpenAlex works search.

Tier 3 -- BM25 similarity over mirror statement/title text, for statements
arriving without a usable source id.

Verdict schema: {collision: unknown|none|possible|confirmed, matches: [{source, id,
status, url, similarity}], formalization_still_useful: bool|null, notes: [...]}.
``formalization_still_useful`` is False only when a *formal* (Lean/certified)
solution already exists; an informal literature solution still leaves the
formalization worth doing. An offline check without cached records reports
unknown with no recommendation.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import re
import time
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any, Callable

from . import __version__
from .teamwork import _atomic_write_text

DEFAULT_PRIOR_ART_DIR = Path(
    os.environ.get("LTS_PRIOR_ART_DIR", Path.home() / ".cache" / "lts-mcp" / "prior-art")
)
USER_AGENT = f"lts-mcp/{__version__} (+https://github.com/hawktalktech/lts-mcp)"
LIVE_CACHE_TTL = 7 * 24 * 3600
MAX_MATCHES = 20
DEFAULT_MIRROR_MAX_AGE_SECONDS = 14 * 24 * 3600


def _mirror_max_age_seconds(max_age_seconds: int | None = None) -> int:
    if max_age_seconds is not None:
        return max(60, int(max_age_seconds))
    raw = os.environ.get("LTS_PRIOR_ART_MAX_AGE_HOURS", "").strip()
    if raw:
        try:
            return max(60, int(float(raw) * 3600))
        except ValueError:
            pass
    return DEFAULT_MIRROR_MAX_AGE_SECONDS

ERDOS_YAML_URL = "https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml"
LTS_SOLVED_ELSEWHERE_URL = "https://lefttosolve.com/api/solved-elsewhere"
LTS_OPEN_REVIEW_URL = (
    "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/content/open_review.json"
)

# Statuses meaning "an answer exists". Formal subset kills formalization value.
SOLVED_STATUSES = frozenset({"solved", "disproved", "certified", "formalized", "known"})
FORMAL_STATUSES = frozenset({"certified", "formalized"})

Fetcher = Callable[[str], str]


def _default_fetch(url: str, timeout: float = 60.0) -> str:
    # Delegate to db.py's pooled transport: it honors HTTPS_PROXY/CONNECT and
    # survives the multi-MB solved-elsewhere payload that truncates urllib.
    from .db import http_get_text

    return http_get_text(url, timeout=timeout, max_bytes=64 * 1024 * 1024)


# ---------------------------------------------------------------- id handling

def normalize_id(raw: str) -> str:
    """Canonical join key: 'erdos-530' / 'Erdos530.erdos_530' / '530' -> 'erdos530'."""
    s = (raw or "").strip().lower()
    s = s.split(".")[-1] if s.startswith("erdos") and "." in s else s
    s = re.sub(r"[^a-z0-9]+", "", s)
    if s.isdigit():
        return f"erdos{s}"
    return s


def _id_keys(raw: str) -> set[str]:
    # Only erdos-shaped ids get the erdosN alias; a trailing digit on an
    # arbitrary id (OeisA92243.conjecture1) must not alias to erdos-1.
    keys = {normalize_id(raw)}
    m = re.fullmatch(r"erdos(\d+)", keys.copy().pop())
    if m:
        keys.add(f"erdos{m.group(1)}")
    return {k for k in keys if k}


# ------------------------------------------------------------------- parsers
# A mirror record: {source, id, status, url, text, aliases}

def _record(source: str, rid: str, status: str, url: str, text: str = "") -> dict[str, Any]:
    return {
        "source": source,
        "id": rid,
        "status": status,
        "url": url,
        "text": text,
        "aliases": sorted(_id_keys(rid)),
    }


def parse_erdos_yaml(text: str) -> list[dict[str, Any]]:
    """Parse teorth/erdosproblems data/problems.yaml (no yaml dep: line scan)."""
    records: list[dict[str, Any]] = []
    number: str | None = None
    informal = formal = tags = ""
    section = ""

    def flush() -> None:
        if number is None:
            return
        if informal in ("solved", "disproved", "proved"):
            status = "disproved" if informal == "disproved" else "solved"
        elif formal.lower() == "lean":
            status = "formalized"
        elif informal == "open":
            status = "open"
        else:
            status = informal or "unknown"
        records.append(
            _record(
                "erdosproblems",
                f"erdos-{number}",
                status,
                f"https://www.erdosproblems.com/{number}",
                f"erdos problem {number} {tags}".strip(),
            )
        )

    for line in text.splitlines():
        m = re.match(r'- number:\s*"?(\d+)"?', line)
        if m:
            flush()
            number, informal, formal, tags, section = m.group(1), "", "", "", ""
            continue
        if number is None:
            continue
        m = re.match(r"\s{2}(\w+):", line)
        if m:
            section = m.group(1)
        m = re.match(r'\s+state:\s*"?([^"\n]+)"?', line)
        if m and section == "informal_status":
            informal = m.group(1).strip().lower()
        elif m and section == "formal_status":
            formal = m.group(1).strip()
        m = re.match(r"\s+tags:\s*\[(.*)\]", line)
        if m:
            tags = m.group(1).replace('"', "").replace(",", " ")
    flush()
    return records


def parse_solved_elsewhere(doc: Any) -> list[dict[str, Any]]:
    """LTS /api/solved-elsewhere: {"reports": {pid: {"url": ..., "at": ...}}}."""
    records = []
    reports = doc.get("reports") if isinstance(doc, dict) else None
    if isinstance(reports, dict):
        for pid, val in reports.items():
            if not isinstance(pid, str) or not pid:
                continue
            url = str(val.get("url") or "") if isinstance(val, dict) else str(val or "")
            records.append(_record("lts-solved-elsewhere", pid, "known", url, pid.replace("-", " ")))
    return records


def parse_open_review(doc: Any) -> list[dict[str, Any]]:
    """LTS content/open_review.json: {flagged|known|confirmed: {pid: reason|{...}}}."""
    records: list[dict[str, Any]] = []
    if not isinstance(doc, dict):
        return records
    for key, status in (("known", "known"), ("flagged", "possible"), ("confirmed", "open")):
        raw = doc.get(key)
        if not isinstance(raw, dict):
            continue
        for pid, val in raw.items():
            if not isinstance(pid, str) or not pid:
                continue
            reason = str(val.get("reason") or "") if isinstance(val, dict) else str(val or "")
            records.append(
                _record("lts-open-review", pid, status, f"https://lefttosolve.com/problems/{pid}", reason)
            )
    return records


_FC_SOLVED_RE = re.compile(r"@\[category\s+research\s+solved[^\]]*\]\s*\n\s*(?:theorem|lemma)\s+([\w.']+)")


def parse_formal_conjectures_dir(root: Path) -> list[dict[str, Any]]:
    """Scan a local formal-conjectures checkout for @[category research solved]."""
    records = []
    base = root / "FormalConjectures" if (root / "FormalConjectures").is_dir() else root
    for path in sorted(base.rglob("*.lean")):
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        for m in _FC_SOLVED_RE.finditer(text):
            name = m.group(1)
            rel = path.relative_to(root).as_posix() if path.is_relative_to(root) else path.name
            records.append(
                _record(
                    "formal-conjectures",
                    name,
                    "formalized",
                    f"https://github.com/google-deepmind/formal-conjectures/blob/main/{rel}",
                    name.replace("_", " ").replace(".", " "),
                )
            )
    return records


def parse_registry_json(doc: Any, source: str) -> list[dict[str, Any]]:
    """Generic drop-in mirror (Conjectures.io / Palomar): list of
    {id, status, url, title?/statement?} or {problems: [...]} / {id: {...}}."""
    items: list[Any] = []
    if isinstance(doc, list):
        items = doc
    elif isinstance(doc, dict):
        for key in ("problems", "entries", "items", "certified"):
            if isinstance(doc.get(key), list):
                items = doc[key]
                break
        else:
            items = [{"id": k, **(v if isinstance(v, dict) else {"status": v})} for k, v in doc.items()]
    records = []
    for item in items:
        if not isinstance(item, dict) or not item.get("id"):
            continue
        status = str(item.get("status") or "certified").strip().lower()
        if status in ("certified", "verified", "accepted"):
            status = "certified"
        text = str(item.get("title") or item.get("statement") or item["id"])
        records.append(_record(source, str(item["id"]), status, str(item.get("url") or ""), text))
    return records


# ------------------------------------------------------------------- mirrors

def _mirror_path(mirror_dir: Path) -> Path:
    return mirror_dir / "mirrors.json"


def load_mirrors(mirror_dir: Path = DEFAULT_PRIOR_ART_DIR) -> dict[str, Any]:
    path = _mirror_path(mirror_dir)
    if not path.exists():
        return {"records": [], "refreshed_at": None, "sources": {}}
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {"records": [], "refreshed_at": None, "sources": {}}
    if not isinstance(data, dict) or not isinstance(data.get("records"), list):
        return {"records": [], "refreshed_at": None, "sources": {}}
    return data


def mirror_status(
    mirror_dir: Path = DEFAULT_PRIOR_ART_DIR,
    max_age_seconds: int | None = None,
) -> dict[str, Any]:
    """Expose Tier-1 mirror freshness without performing network I/O."""
    mirror_dir = Path(mirror_dir)
    mirrors = load_mirrors(mirror_dir)
    records = [r for r in mirrors.get("records") or [] if isinstance(r, dict)]
    refreshed_raw = mirrors.get("refreshed_at")
    refreshed_at: int | None = None
    if isinstance(refreshed_raw, (int, float)) and not isinstance(refreshed_raw, bool):
        refreshed_at = int(refreshed_raw)
    max_age = _mirror_max_age_seconds(max_age_seconds)
    age_seconds: int | None = None
    stale = True
    if refreshed_at is not None:
        age_seconds = max(0, int(time.time()) - refreshed_at)
        stale = age_seconds > max_age
    if not records:
        stale = True
    return {
        "exists": _mirror_path(mirror_dir).exists(),
        "records": len(records),
        "refreshed_at": refreshed_at,
        "age_seconds": age_seconds,
        "max_age_seconds": max_age,
        "stale": stale,
        "sources": mirrors.get("sources") if isinstance(mirrors.get("sources"), dict) else {},
    }


def auto_refresh_mirrors(
    mirror_dir: Path = DEFAULT_PRIOR_ART_DIR,
    fetch: Fetcher | None = None,
    fc_dir: Path | None = None,
    max_age_seconds: int | None = None,
) -> dict[str, Any]:
    """Refresh Tier-1 mirrors only when missing or older than the cadence."""
    before = mirror_status(mirror_dir, max_age_seconds=max_age_seconds)
    if not before["stale"]:
        return {"ok": True, "refreshed": False, "reason": "fresh", **before}
    result = refresh_mirrors(mirror_dir=mirror_dir, fetch=fetch, fc_dir=fc_dir)
    after = mirror_status(mirror_dir, max_age_seconds=max_age_seconds)
    return {**result, "refreshed": True, "status": after}


def refresh_mirrors(
    mirror_dir: Path = DEFAULT_PRIOR_ART_DIR,
    fetch: Fetcher | None = None,
    fc_dir: Path | None = None,
) -> dict[str, Any]:
    """Refresh Tier-1 mirrors. Per-source failures keep the previous records
    for that source (stale beats empty) and are reported, never raised."""
    fetch = fetch or _default_fetch
    mirror_dir.mkdir(parents=True, exist_ok=True)
    old = load_mirrors(mirror_dir)
    by_source: dict[str, list[dict[str, Any]]] = {}
    for rec in old["records"]:
        if isinstance(rec, dict) and rec.get("source"):
            by_source.setdefault(rec["source"], []).append(rec)

    errors: dict[str, str] = {}
    fetched: dict[str, list[dict[str, Any]]] = {}

    def attempt(source: str, fn: Callable[[], list[dict[str, Any]]]) -> None:
        try:
            fetched[source] = fn()
        except Exception as exc:  # network/parse: keep stale, report
            errors[source] = f"{type(exc).__name__}: {exc}"[:200]

    def solved_elsewhere() -> list[dict[str, Any]]:
        doc = json.loads(fetch(LTS_SOLVED_ELSEWHERE_URL))
        if not isinstance(doc, dict) or not isinstance(doc.get("reports"), dict):
            raise ValueError("expected a reports object")
        return parse_solved_elsewhere(doc)

    def open_review() -> list[dict[str, Any]]:
        from .db import _validate_review_doc

        doc = json.loads(fetch(LTS_OPEN_REVIEW_URL))
        _validate_review_doc(doc)
        return parse_open_review(doc)

    attempt("erdosproblems", lambda: parse_erdos_yaml(fetch(ERDOS_YAML_URL)))
    attempt("lts-solved-elsewhere", solved_elsewhere)
    attempt("lts-open-review", open_review)

    fc_root = fc_dir or (Path(os.environ["LTS_FC_DIR"]) if os.environ.get("LTS_FC_DIR") else None)
    if fc_root is not None and Path(fc_root).is_dir():
        attempt("formal-conjectures", lambda: parse_formal_conjectures_dir(Path(fc_root)))

    # Drop-in registries: preserved across refresh, re-parsed if present.
    for fname, source in (("conjectures_io.json", "conjectures.io"), ("palomar.json", "palomar")):
        path = mirror_dir / fname
        if path.exists():
            try:
                fetched[source] = parse_registry_json(
                    json.loads(path.read_text(encoding="utf-8")), source
                )
            except Exception as exc:  # keep stale on malformed drop-in
                errors[source] = f"{type(exc).__name__}: {exc}"[:200]

    for source, records in fetched.items():
        by_source[source] = records
    all_records = [rec for records in by_source.values() for rec in records]
    payload = {
        "records": all_records,
        # A partial refresh must not defer retries for previously stale sources.
        "refreshed_at": old.get("refreshed_at") if errors else int(time.time()),
        "sources": {s: len(r) for s, r in sorted(by_source.items())},
    }
    _atomic_write_text(_mirror_path(mirror_dir), json.dumps(payload, ensure_ascii=False) + "\n")
    return {
        "ok": not errors,
        "records": len(all_records),
        "sources": payload["sources"],
        "errors": errors,
        "mirror_dir": str(mirror_dir),
        "refreshed_at": payload["refreshed_at"],
    }


# ---------------------------------------------------------------------- BM25

_TOKEN_RE = re.compile(r"[a-z0-9]+")
_STOP = frozenset("the a an of to in is are for with and or on that this be as by at from".split())


def _tokens(text: str) -> list[str]:
    return [t for t in _TOKEN_RE.findall((text or "").lower()) if t not in _STOP and len(t) > 1]


def bm25_scores(query: str, docs: list[str]) -> list[float]:
    """Okapi BM25, normalized to [0,1] by the query's self-score ceiling."""
    q = _tokens(query)
    if not q or not docs:
        return [0.0] * len(docs)
    tokenized = [_tokens(d) for d in docs]
    n = len(docs)
    avg_len = sum(len(t) for t in tokenized) / max(n, 1) or 1.0
    df: dict[str, int] = {}
    for toks in tokenized:
        for tok in set(toks):
            df[tok] = df.get(tok, 0) + 1
    idf = {t: math.log(1 + (n - c + 0.5) / (c + 0.5)) for t, c in df.items()}
    k1, b = 1.5, 0.75
    scores = []
    for toks in tokenized:
        tf: dict[str, int] = {}
        for tok in toks:
            tf[tok] = tf.get(tok, 0) + 1
        score = 0.0
        for tok in set(q):
            if tok not in tf:
                continue
            denom = tf[tok] + k1 * (1 - b + b * len(toks) / avg_len)
            score += idf.get(tok, 0.0) * tf[tok] * (k1 + 1) / denom
        scores.append(score)
    # Terms absent from the whole corpus cannot match anything; excluding them
    # from the ceiling keeps short mirror docs from being diluted to ~0.
    ceiling = sum(idf[t] for t in set(q) if t in idf) or 1.0
    return [min(1.0, s / ceiling) for s in scores]


# ------------------------------------------------------------------ Tier 2

def _live_cached(mirror_dir: Path, key: str, fetch: Fetcher, url: str) -> str:
    cache_dir = mirror_dir / "live-cache"
    cache_dir.mkdir(parents=True, exist_ok=True)
    path = cache_dir / (hashlib.sha256(key.encode()).hexdigest()[:24] + ".txt")
    if path.exists() and time.time() - path.stat().st_mtime < LIVE_CACHE_TTL:
        return path.read_text(encoding="utf-8", errors="replace")
    text = fetch(url)
    _atomic_write_text(path, text)
    return text


def _se_matches(statement: str, mirror_dir: Path, fetch: Fetcher) -> list[dict[str, Any]]:
    """MathOverflow + Math.SE: answered questions, plus comment solutions."""
    matches: list[dict[str, Any]] = []
    q = " ".join(_tokens(statement)[:8])
    if not q:
        return matches
    for site in ("mathoverflow", "math"):
        qs = urllib.parse.urlencode(
            {"order": "desc", "sort": "relevance", "q": q, "site": site, "pagesize": 5, "filter": "withbody"}
        )
        url = f"https://api.stackexchange.com/2.3/search/advanced?{qs}"
        try:
            doc = json.loads(_live_cached(mirror_dir, url, fetch, url))
        except Exception:
            continue
        for item in doc.get("items", []) if isinstance(doc, dict) else []:
            if not isinstance(item, dict):
                continue
            answered = bool(item.get("is_answered") or item.get("accepted_answer_id"))
            title = re.sub(r"<[^>]+>", " ", str(item.get("title") or ""))
            sim = bm25_scores(statement, [title + " " + re.sub(r"<[^>]+>", " ", str(item.get("body") or ""))])[0]
            matches.append(
                {
                    "source": f"stackexchange:{site}",
                    "id": str(item.get("question_id") or ""),
                    "status": "solved" if answered else "open",
                    "url": str(item.get("link") or ""),
                    "similarity": round(sim, 3),
                    "title": title.strip()[:200],
                }
            )
            # Comments often contain the actual solution on MO.
            qid = item.get("question_id")
            if answered and qid:
                cqs = urllib.parse.urlencode({"site": site, "filter": "withbody", "pagesize": 10})
                curl = f"https://api.stackexchange.com/2.3/questions/{qid}/comments?{cqs}"
                try:
                    cdoc = json.loads(_live_cached(mirror_dir, curl, fetch, curl))
                except Exception:
                    continue
                for comment in cdoc.get("items", []) if isinstance(cdoc, dict) else []:
                    body = re.sub(r"<[^>]+>", " ", str(comment.get("body") or ""))
                    if re.search(r"\b(proof|proved|solution|see|reference|paper)\b", body, re.I):
                        matches.append(
                            {
                                "source": f"stackexchange:{site}:comment",
                                "id": str(comment.get("comment_id") or ""),
                                "status": "possible",
                                "url": str(item.get("link") or ""),
                                "similarity": round(sim, 3),
                                "title": body.strip()[:200],
                            }
                        )
                        break
    return matches


def _arxiv_matches(statement: str, mirror_dir: Path, fetch: Fetcher) -> list[dict[str, Any]]:
    terms = _tokens(statement)[:6]
    if not terms:
        return []
    query = " AND ".join(f'all:"{t}"' for t in terms)
    qs = urllib.parse.urlencode({"search_query": query, "start": 0, "max_results": 5})
    url = f"https://export.arxiv.org/api/query?{qs}"
    try:
        xml = _live_cached(mirror_dir, url, fetch, url)
    except Exception:
        return []
    matches: list[dict[str, Any]] = []
    for entry in re.findall(r"<entry>(.*?)</entry>", xml, re.S):
        title_match = re.search(r"<title>(.*?)</title>", entry, re.S)
        title = re.sub(r"\s+", " ", title_match.group(1)).strip() if title_match else ""
        summary_match = re.search(r"<summary>(.*?)</summary>", entry, re.S)
        summary = re.sub(r"\s+", " ", summary_match.group(1)).strip() if summary_match else ""
        link = re.search(r"<id>(https?://[^<]+)</id>", entry)
        sim = bm25_scores(statement, [title + " " + summary])[0]
        matches.append(
            {
                "source": "arxiv",
                "id": link.group(1).rsplit("/", 1)[-1] if link else "",
                "status": "possible",
                "url": link.group(1) if link else "",
                "similarity": round(sim, 3),
                "title": title[:200],
            }
        )
    return matches


def _openalex_matches(statement: str, mirror_dir: Path, fetch: Fetcher) -> list[dict[str, Any]]:
    q = " ".join(_tokens(statement)[:10])
    if not q:
        return []
    qs = urllib.parse.urlencode({"search": q, "per-page": 5, "mailto": "lts-mcp@hawktalktech.github"})
    url = f"https://api.openalex.org/works?{qs}"
    try:
        doc = json.loads(_live_cached(mirror_dir, url, fetch, url))
    except Exception:
        return []
    matches = []
    for work in doc.get("results", []) if isinstance(doc, dict) else []:
        if not isinstance(work, dict):
            continue
        title = str(work.get("title") or "")
        sim = bm25_scores(statement, [title])[0]
        matches.append(
            {
                "source": "openalex",
                "id": str(work.get("id") or "").rsplit("/", 1)[-1],
                "status": "possible",
                "url": str(work.get("doi") or work.get("id") or ""),
                "similarity": round(sim, 3),
                "title": title[:200],
            }
        )
    return matches


# --------------------------------------------------------------------- check

def prior_art_check(
    statement_text: str = "",
    source_id: str = "",
    live: bool = False,
    limit: int = 10,
    mirror_dir: Path = DEFAULT_PRIOR_ART_DIR,
    fetch: Fetcher | None = None,
) -> dict[str, Any]:
    """Verdict: is this statement/problem already solved or formalized elsewhere?

    Exact id join against Tier-1 mirrors first (similarity 1.0), then BM25 over
    mirror text, then optional Tier-2 live delta. Advisory only.
    """
    statement_text = (statement_text or "")[:20_000]
    source_id = (source_id or "").strip()[:200]
    if not statement_text.strip() and not source_id:
        raise ValueError("provide statement_text and/or source_id")
    limit = max(1, min(int(limit), MAX_MATCHES))
    fetch = fetch or _default_fetch
    mirror_dir = Path(mirror_dir)
    mirrors = load_mirrors(mirror_dir)
    records = [r for r in mirrors["records"] if isinstance(r, dict)]
    notes: list[str] = []
    mstatus = mirror_status(mirror_dir)
    if not records:
        notes.append("no Tier-1 mirrors cached; run lts_prior_art_refresh first")
    elif mstatus["age_seconds"] is not None and mstatus["stale"]:
        age_days = mstatus["age_seconds"] / 86400
        notes.append(f"mirrors are {age_days:.0f} days old; consider lts_prior_art_refresh")

    matches: list[dict[str, Any]] = []
    seen: set[tuple[str, str]] = set()

    def add(match: dict[str, Any]) -> None:
        key = (match["source"], match["id"])
        if key not in seen:
            seen.add(key)
            matches.append(match)

    # Tier 1a: exact id join.
    if source_id:
        keys = _id_keys(source_id)
        for rec in records:
            if keys & set(rec.get("aliases") or [normalize_id(str(rec.get("id") or ""))]):
                add(
                    {
                        "source": rec["source"],
                        "id": rec["id"],
                        "status": rec["status"],
                        "url": rec.get("url", ""),
                        "similarity": 1.0,
                    }
                )

    # Tier 1b/3: BM25 over mirror text.
    if statement_text.strip() and records:
        docs = [f"{rec.get('id', '')} {rec.get('text', '')}" for rec in records]
        scores = bm25_scores(statement_text, docs)
        ranked = sorted(zip(scores, records), key=lambda p: -p[0])
        for score, rec in ranked[:limit]:
            if score < 0.35:
                break
            add(
                {
                    "source": rec["source"],
                    "id": rec["id"],
                    "status": rec["status"],
                    "url": rec.get("url", ""),
                    "similarity": round(score, 3),
                }
            )

    # Tier 2: live delta.
    if live and statement_text.strip():
        for fn in (_se_matches, _arxiv_matches, _openalex_matches):
            try:
                for match in fn(statement_text, mirror_dir, fetch):
                    if match["similarity"] >= 0.35:
                        add(match)
            except Exception as exc:  # live tier is best-effort
                notes.append(f"{fn.__name__} failed: {type(exc).__name__}")

    matches.sort(key=lambda m: -m["similarity"])
    matches = matches[:limit]

    confirmed = any(
        m["status"] in SOLVED_STATUSES and m["similarity"] >= 0.85 for m in matches
    )
    possible = any(
        (m["status"] in SOLVED_STATUSES or m["status"] == "possible") and m["similarity"] >= 0.35
        for m in matches
    )
    collision = "confirmed" if confirmed else "possible" if possible else "none"
    if not records and not live:
        collision = "unknown"
    formal_done = any(
        m["status"] in FORMAL_STATUSES and m["similarity"] >= 0.85 for m in matches
    )
    if collision == "confirmed" and not formal_done:
        notes.append("informal solution exists; formalization may still be useful")
    if formal_done:
        notes.append("formal/certified solution already exists; formalization likely redundant")
    open_exact = [m for m in matches if m["status"] == "open" and m["similarity"] == 1.0]
    if open_exact and collision == "none":
        notes.append(f"{open_exact[0]['source']} lists this id as open")

    return {
        "ok": True,
        "collision": collision,
        "matches": matches,
        "formalization_still_useful": None if collision == "unknown" else not formal_done,
        "notes": notes,
        "mirrors": {
            "records": len(records),
            "refreshed_at": mirrors.get("refreshed_at"),
            "age_seconds": mstatus["age_seconds"],
            "stale": mstatus["stale"],
            "max_age_seconds": mstatus["max_age_seconds"],
        },
    }


def _cli(argv: list[str] | None = None) -> int:
    import argparse

    parser = argparse.ArgumentParser(prog="lts-prior-art", description=__doc__)
    sub = parser.add_subparsers(dest="cmd", required=True)
    sub.add_parser("refresh", help="refresh Tier-1 mirrors")
    check = sub.add_parser("check", help="check a statement / source id")
    check.add_argument("statement", nargs="?", default="")
    check.add_argument("--source-id", default="")
    check.add_argument("--live", action="store_true")
    args = parser.parse_args(argv)
    if args.cmd == "refresh":
        print(json.dumps(refresh_mirrors(), indent=2))
    else:
        print(json.dumps(prior_art_check(args.statement, args.source_id, live=args.live), indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(_cli())
