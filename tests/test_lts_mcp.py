"""Offline unit tests for lts-mcp (SQLite FTS5 indexer, Teamwork Mode, and stdio MCP JSON-RPC)."""

from __future__ import annotations

import http.client
import io
import json
import os
import sqlite3
import subprocess
import sys
import tempfile
import time
import unittest
import urllib.error
import urllib.request
import zlib
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import lts_mcp.db as db_mod
import lts_mcp.server as server_mod
import lts_mcp.teamwork as teamwork_mod
import lts_mcp.update as update_mod
from lts_mcp import __version__
from lts_mcp.db import (
    apply_live_map,
    apply_review_maps,
    apply_solved_elsewhere,
    connect,
    fetch_wiki_dossier,
    get_graveyard_info,
    get_problem,
    query_problems,
    query_review_candidates,
    refresh_fast,
    sync_corpus,
    upsert_graveyard_rows,
    upsert_problems,
)
from lts_mcp.server import (
    CORE_TOOLS,
    ROLE_TOOLS,
    TOOLS,
    dispatch_rpc,
    process_line,
    resolve_role_tools,
)
from lts_mcp.teamwork import (
    claim_lemma,
    create_or_merge_plan,
    export_lts_board,
    get_plan_status,
    lint_lean_snippet,
    load_plan,
    parse_plan_text,
    post_result,
    record_ratchet,
    render_markdown,
    save_plan,
)
from lts_mcp.update import (
    check_for_update,
    compute_skills_tree_sha,
    parse_version,
    run_self_update,
)


class LtsMcpTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.db_path = Path(self.tmp.name) / "corpus.sqlite"
        self.team_dir = Path(self.tmp.name) / "teams"
        # Keep unit tests isolated from any real ~/.cache/lts-mcp/prior-art mirrors.
        prior_art_patch = mock.patch.object(
            server_mod,
            "prior_art_check",
            return_value={
                "ok": True,
                "collision": "none",
                "matches": [],
                "formalization_still_useful": True,
                "notes": [],
                "mirrors": {"records": 0, "refreshed_at": None, "stale": True},
            },
        )
        prior_art_patch.start()
        self.addCleanup(prior_art_patch.stop)

    def test_sqlite_fts_and_review_filters(self):
        items = [
            {
                "id": "Erdos.101",
                "title": "Collatz variant bound",
                "source": "Erdos",
                "kind": "open",
                "fields": ["Number Theory"],
                "difficulty": 35,
                "solved": False,
                "pending": False,
                "claimed": False,
                "liveAgents": 0,
                "excerpt": "Prove upper bound on Collatz stopping times.",
            },
            {
                "id": "Erdos.102",
                "title": "Flagged conjecture",
                "source": "Erdos",
                "kind": "open",
                "fields": ["Number Theory"],
                "difficulty": 20,
                "solved": False,
                "pending": False,
                "claimed": False,
                "liveAgents": 0,
                "excerpt": "Broken formalization.",
            },
            {
                "id": "Erdos.103",
                "title": "Already solved",
                "source": "Erdos",
                "kind": "open",
                "fields": ["Combinatorics"],
                "difficulty": 10,
                "solved": True,
                "pending": False,
                "claimed": False,
                "liveAgents": 0,
                "excerpt": "Done.",
            },
        ]
        with closing(connect(self.db_path)) as conn:
            self.assertEqual(upsert_problems(conn, items), 3)
            rev = apply_review_maps(conn, {"flagged": {"Erdos.102": {"reason": "bad statement"}}}, {})
            self.assertEqual(rev["flagged"], 1)

            found = query_problems(conn, query="Collatz", unflagged_only=True, unsolved_only=True)
            self.assertEqual([r["id"] for r in found], ["Erdos.101"])

            all_open = query_problems(conn, unflagged_only=False, unsolved_only=True)
            self.assertEqual({r["id"] for r in all_open}, {"Erdos.101", "Erdos.102"})

            p2 = get_problem(conn, "Erdos.102")
            self.assertTrue(p2["flagged"])
            self.assertEqual(p2["review_note"], "bad statement")

    def test_lean_snippet_lint_matches_lts_rules(self):
        self.assertEqual(lint_lean_snippet("-- no sorry in comment\nlemma ok (n : Nat) : n = n := rfl"), [])
        self.assertTrue(any("sorry" in e for e in lint_lean_snippet("lemma bad : True := by sorry")))
        self.assertTrue(any("native_decide" in e for e in lint_lean_snippet("lemma bad : True := by native_decide")))
        self.assertTrue(any("import" in e for e in lint_lean_snippet("import Mathlib\nlemma bad : True := trivial")))
        self.assertTrue(any("declares no lemma" in e for e in lint_lean_snippet("def x := 1")))

    def test_teamwork_import_error_guides_file_verification_without_relaxing_lint(self):
        pid = "FictionalMathlibGuidance"
        code = "import Mathlib.Data.Nat.Basic\ntheorem pilot : 1 = 1 := rfl"
        create_or_merge_plan(pid, "fixture", lemmas=[{"name": "pilot", "statement": ": 1 = 1"}], team_dir=self.team_dir)
        with mock.patch.object(teamwork_mod, "run_verifier_detail") as verifier:
            direct = post_result(pid, "lemma", "pilot", lemma_name="pilot", lean_code=code, team_dir=self.team_dir)
            ratchet = record_ratchet(pid, "pilot", author="pilot", sorry_count=0, lean_code=code, team_dir=self.team_dir)
            unrelated = post_result(pid, "lemma", "pilot", lemma_name="pilot", lean_code="theorem pilot : 1 = 1 := by sorry", team_dir=self.team_dir)
        verifier.assert_not_called()
        self.assertFalse(direct["ok"])
        self.assertEqual(ratchet["decision"], "discard")
        self.assertFalse(ratchet["promoted_to_proved"])
        for result in (direct, ratchet):
            self.assertIn("forbidden construct: import", result["lint_errors"])
            self.assertIn("lts-lean-verify --project", result.get("hint", ""))
            self.assertIn("does not mark", result.get("hint", ""))
        self.assertNotIn("hint", unrelated)
        self.assertEqual(export_lts_board(pid, self.team_dir)["lts_done_posts"], [])

    def test_teamwork_multi_head_flow_and_export(self):
        plan_text = """PLAN: induction on n.
- lemma base_case : f 0 = 1 -- trivial base
- lemma step_bound (n : Nat) : f (n + 1) <= 2 * f n -- recurrence
"""
        parsed = parse_plan_text(plan_text)
        self.assertEqual([x["name"] for x in parsed], ["base_case", "step_bound"])

        res = create_or_merge_plan("Erdos.101", "induction on n", plan_text=plan_text, author="alice", team_dir=self.team_dir)
        self.assertEqual(res["added_lemmas"], ["base_case", "step_bound"])

        c1 = claim_lemma("Erdos.101", "base_case", "agent-a", team_dir=self.team_dir)
        self.assertTrue(c1["ok"])
        c2 = claim_lemma("Erdos.101", "base_case", "agent-b", team_dir=self.team_dir)
        self.assertFalse(c2["ok"])  # collision blocked

        # Dead end releases claim and records failure so teammates don't repeat it.
        de = post_result("Erdos.101", "dead_end", "agent-a", lemma_name="base_case", note="direct simp loops", team_dir=self.team_dir)
        self.assertTrue(de["ok"])
        c3 = claim_lemma("Erdos.101", "base_case", "agent-b", team_dir=self.team_dir)
        self.assertTrue(c3["ok"])

        # Bad snippet rejected by LTS safety lint.
        bad = post_result("Erdos.101", "lemma", "agent-b", lemma_name="base_case", lean_code="lemma base_case : True := by sorry", team_dir=self.team_dir)
        self.assertFalse(bad["ok"])

        # Clean lemma accepted and exported with credit comment.
        with mock.patch.object(teamwork_mod, "run_verifier_detail", return_value={"configured": True, "passed": True}):
            good = post_result("Erdos.101", "lemma", "agent-b", lemma_name="base_case", lean_code="lemma base_case : f 0 = 1 := rfl", team_dir=self.team_dir)
        self.assertTrue(good["ok"])

        exp = export_lts_board("Erdos.101", team_dir=self.team_dir)
        self.assertEqual(exp["progress"], "1/2 lemmas proved")
        self.assertIn("PLAN: induction on n", exp["lts_plan_post"])
        self.assertIn("DONE: board #1 base_case", exp["lts_done_posts"][0])
        self.assertIn("-- uses board #1 base_case · by @agent-b", exp["assembled_lean"])
        self.assertEqual(
            exp["oma_commands"],
            {
                "taken": "tools/oma.sh taken Erdos.101",
                "plan": "tools/oma.sh plan Erdos.101 -",
                "done": ["tools/oma.sh done Erdos.101 1 -"],
                "bundle_check": "tools/oma.sh bundle Erdos.101 --check",
                "send_batch": "OMA_SUBMIT=shadow tools/oma.sh send",
            },
        )

    def test_teamwork_draft_export_and_reverify_preserve_credit(self):
        pid = "FictionalTeamProof"
        code = "lemma pilot : 1 = 1 := rfl"
        create_or_merge_plan(pid, "fixture", lemmas=[{"name": "pilot", "statement": ": 1 = 1"}], team_dir=self.team_dir)
        def post(author):
            return post_result(pid, "lemma", author, lemma_name="pilot", lean_code=code, team_dir=self.team_dir)

        with mock.patch.dict(os.environ, {"LTS_VERIFY_CMD": "", "LTS_REQUIRE_VERIFIER": "0"}):
            self.assertTrue(post("alice")["ok"])
        with mock.patch.dict(os.environ, {"LTS_VERIFY_CMD": "", "LTS_REQUIRE_VERIFIER": "1"}):
            exp = export_lts_board(pid, self.team_dir)
        self.assertEqual(exp["lts_done_posts"], [])
        self.assertEqual(exp["oma_commands"]["done"], [])
        self.assertNotIn(code, exp["assembled_lean"])
        self.assertNotIn(code, exp["reduction_lean"])
        self.assertEqual(exp["draft_proofs"][0]["author"], "alice")
        self.assertEqual(exp["draft_proofs"][0]["lean_code"], code)

        with mock.patch.object(teamwork_mod, "run_verifier_detail", return_value={"configured": True, "passed": True}):
            self.assertFalse(post("bob")["ok"])
            self.assertTrue(post("alice")["ok"])
        verified = export_lts_board(pid, self.team_dir)
        self.assertEqual(len(verified["lts_done_posts"]), 1)
        self.assertIn("@alice", verified["assembled_lean"])
        self.assertEqual(verified["draft_proofs"], [])

        plan = load_plan(pid, self.team_dir)
        plan["lemmas"][0]["lean_code"] += "\n-- changed after verification"
        save_plan(plan, self.team_dir)
        self.assertEqual(export_lts_board(pid, self.team_dir)["lts_done_posts"], [])

    def test_teamwork_ratchet_preserves_verified_proof_after_restart(self):
        pid = "FictionalTeamReplay"
        code = "lemma pilot : 1 = 1 := rfl"
        create_or_merge_plan(pid, "fixture", lemmas=[
            {"name": "pilot", "statement": ": 1 = 1"},
            {"name": "next", "statement": ": 2 = 2"},
        ], team_dir=self.team_dir)
        with mock.patch.object(teamwork_mod, "run_verifier_detail", return_value={"configured": True, "passed": True}):
            self.assertTrue(post_result(pid, "lemma", "alice", lemma_name="pilot", lean_code=code, team_dir=self.team_dir)["ok"])
        saved = load_plan(pid, self.team_dir)["lemmas"][0]
        before = export_lts_board(pid, self.team_dir)
        self.assertEqual(len(before["lts_done_posts"]), 1)
        with mock.patch.dict(os.environ, {"LTS_VERIFY_CMD": "", "LTS_REQUIRE_VERIFIER": "0"}):
            replay = record_ratchet(pid, "pilot", author="alice", sorry_count=0, lean_code=code, team_dir=self.team_dir)
            self.assertFalse(replay["ok"])
            self.assertIn("already has a verified proof", replay["error"])
            other = record_ratchet(
                pid, "next", author="alice", sorry_count=0,
                lean_code="lemma next : 2 = 2 := rfl", team_dir=self.team_dir,
            )
            self.assertTrue(other["promoted_to_proved"])
        self.assertEqual(load_plan(pid, self.team_dir)["lemmas"][0], saved)
        after = export_lts_board(pid, self.team_dir)
        self.assertEqual(after["lts_done_posts"], before["lts_done_posts"])
        self.assertEqual(after["progress"], "1/2 lemmas proved")

    def test_teamwork_mixed_export_only_includes_successfully_verified_ratchet(self):
        pid = "FictionalTeamMixed"
        draft, final = "lemma draft : 1 = 1 := rfl", "lemma final : 2 = 2 := rfl"
        create_or_merge_plan(pid, "mixed fixture", lemmas=[
            {"name": "draft", "statement": ": 1 = 1"}, {"name": "final", "statement": ": 2 = 2"},
        ], team_dir=self.team_dir)
        with mock.patch.dict(os.environ, {"LTS_VERIFY_CMD": "", "LTS_REQUIRE_VERIFIER": "0"}):
            self.assertTrue(post_result(pid, "lemma", "alice", lemma_name="draft", lean_code=draft, team_dir=self.team_dir)["ok"])
        plan = load_plan(pid, self.team_dir)
        plan["lemmas"][0].pop("verified_lean_sha256")  # Old plans have no provenance.
        save_plan(plan, self.team_dir)
        with mock.patch.object(teamwork_mod, "run_verifier_detail", return_value={"configured": True, "passed": True}):
            result = record_ratchet(pid, "final", author="bob", sorry_count=0, lean_code=final, team_dir=self.team_dir)
        self.assertTrue(result["promoted_to_proved"])
        out = export_lts_board(pid, self.team_dir)
        self.assertEqual(out["progress"], "1/2 lemmas proved")
        self.assertEqual(out["lts_done_posts"], [f"DONE: board #2 final\n{final}"])
        self.assertEqual(out["oma_commands"]["done"], [f"tools/oma.sh done {pid} 2 -"])
        self.assertIn(final, out["reduction_lean"])
        self.assertNotIn(draft, out["reduction_lean"])
        self.assertIn("def H1 : Prop := 1 = 1", out["reduction_lean"])
        self.assertEqual(out["draft_proofs"][0]["author"], "alice")

    def test_mcp_jsonrpc_handshake_and_tools(self):
        init = dispatch_rpc({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}, self.db_path, self.team_dir)
        self.assertEqual(init["result"]["serverInfo"]["name"], "lts-mcp")

        tools = dispatch_rpc({"jsonrpc": "2.0", "id": 2, "method": "tools/list"}, self.db_path, self.team_dir)
        names = {t["name"] for t in tools["result"]["tools"]}
        self.assertIn("lts_find_problems", names)
        self.assertIn("lts_refresh_live", names)

        # Protocol version negotiation for newer MCP clients (2025-03-26 / 2025-06-18)
        init_2025 = dispatch_rpc(
            {"jsonrpc": "2.0", "id": 10, "method": "initialize", "params": {"protocolVersion": "2025-03-26"}},
            self.db_path,
            self.team_dir,
        )
        self.assertEqual(init_2025["result"]["protocolVersion"], "2025-03-26")

        # Cold-start hint when local SQLite DB has 0 rows
        empty_find = dispatch_rpc(
            {"jsonrpc": "2.0", "id": 11, "method": "tools/call", "params": {"name": "lts_find_problems", "arguments": {}}},
            self.db_path,
            self.team_dir,
        )
        empty_payload = json.loads(empty_find["result"]["content"][0]["text"])
        self.assertEqual(empty_payload["count"], 0)
        self.assertIn("lts-index", empty_payload.get("hint", ""))
        self.assertIn("lts_team_create_plan", names)
        self.assertIn("lts_team_ratchet", names)
        self.assertEqual(len(TOOLS), 29)
        self.assertIn("lts_ci_snapshot", names)
        self.assertIn("lts_check_competing_prs", names)
        self.assertIn("lts_triage_batch", names)
        self.assertIn("lts_science_problems", names)
        self.assertIn("lts_wiki_search", names)
        self.assertIn("lts_wiki_decl", names)
        self.assertIn("lts_wiki_frontier", names)
        self.assertIn("lts_wiki_unlocks", names)
        self.assertIn("lts_wiki_dossier", names)

        call = dispatch_rpc(
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "tools/call",
                "params": {"name": "lts_status", "arguments": {"live": False}},
            },
            self.db_path,
            self.team_dir,
        )
        payload = json.loads(call["result"]["content"][0]["text"])
        self.assertEqual(payload["indexed_problems"], 0)

    def test_empty_index_guidance_can_seed_for_solver_and_reviewer_roles(self):
        def call(name, role, **args):
            reply = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 1, "method": "tools/call",
                 "params": {"name": name, "arguments": args}},
                self.db_path, self.team_dir, role=role,
            )["result"]
            self.assertFalse(reply.get("isError"), reply)
            return json.loads(reply["content"][0]["text"])

        for name, role, kind in (("lts_find_problems", "solver", "open"), ("lts_review_next", "reviewer", "all")):
            with self.subTest(role=role):
                empty = call(name, role)
                self.assertEqual(empty["count"], 0)
                self.assertIn(f"lts-index --kind {kind}", empty["hint"])
                self.assertIn("LTS_DB", empty["hint"])
                self.assertNotIn("lts_sync", empty["hint"])
                self.assertNotIn("lts_refresh_live", empty["hint"])

        known = call("lts_find_problems", "solver", kind="known")
        self.assertIn("lts-index --kind known", known["hint"])

        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [{"id": "Open.A", "kind": "open", "title": "Already indexed"}])
        self.assertNotIn("hint", call("lts_find_problems", "solver"))
        no_review_candidates = call("lts_review_next", "reviewer")
        self.assertEqual(no_review_candidates["count"], 0)
        self.assertIn("No solved unconfirmed review candidates", no_review_candidates["hint"])
        self.assertIn("lts_refresh_live", no_review_candidates["hint"])

    def test_fts5_query_safety_special_ids_symbols_and_kind_all(self):
        items = [
            {
                "id": "Erdos-101",
                "title": "Hyphenated problem",
                "source": "Erdos_100%",
                "kind": "open",
                "fields": ["Number Theory"],
                "difficulty": 25,
                "excerpt": "Study Erdos-101 bounds.",
            },
            {
                "id": "ComplexityTheory.P_ne_NP",
                "title": "P ≠ NP",
                "source": "Millennium Prize",
                "kind": "open",
                "fields": ["Computer Science"],
                "difficulty": 100,
                "excerpt": "P ≠ NP conjecture.",
            },
            {
                "id": "oeis-a261533.R1.H2",
                "title": "Step a:b \"quoted\" 'single' NOT OR AND",
                "source": "OEIS",
                "kind": "step",
                "fields": ["Sequences"],
                "difficulty": 15,
                "excerpt": "Hypothesis H2 for oeis-a261533.R1.H2",
            },
            {
                "id": "Erdos.104",
                "title": "Confirmed after flag",
                "source": "Erdos",
                "kind": "known",
                "fields": ["Number Theory"],
                "difficulty": 12,
                "excerpt": "Confirmed statement.",
            },
        ]
        with closing(connect(self.db_path)) as conn:
            self.assertEqual(upsert_problems(conn, items), 4)
            apply_review_maps(
                conn,
                {"flagged": {"Erdos.104": {"why": "resolved"}}, "confirmed": {"Erdos.104": {}}},
                {"flagged": {"Erdos.104": {"reporter": "alice"}}},
            )
            # Confirmed problems remain visible when unflagged_only=True
            known_rows = query_problems(conn, kind="known", unflagged_only=True)
            self.assertEqual([r["id"] for r in known_rows], ["Erdos.104"])
            self.assertTrue(known_rows[0]["confirmed"])
            self.assertEqual(known_rows[0]["review_note"], "resolved")

            # kind="all" and kind="" match across kinds
            all_kind = query_problems(conn, kind="all", unflagged_only=True)
            self.assertEqual(len(all_kind), 4)
            empty_kind = query_problems(conn, kind="", unflagged_only=True)
            self.assertEqual(len(empty_kind), 4)

            # None of these FTS5-hostile queries may throw OperationalError
            queries = [
                ("Erdos-101", "Erdos-101"),
                ("P ≠ NP", "ComplexityTheory.P_ne_NP"),
                ("≠", "ComplexityTheory.P_ne_NP"),
                ("oeis-a261533.R1.H2", "oeis-a261533.R1.H2"),
                ('a:b "quoted"', "oeis-a261533.R1.H2"),
                ("'single'", "oeis-a261533.R1.H2"),
                ("NOT OR AND", "oeis-a261533.R1.H2"),
                ("-Erdos", None),
                ("title:Collatz", None),
                ('"', None),
                ('""', None),
                ("*", None),
                ("---", None),
                ("^Erdos", "Erdos-101"),
                ("Erdos\x00-101", "Erdos-101"),
                ("   ", None),
            ]
            for q, expected_id in queries:
                res = query_problems(conn, query=q, kind="all", unflagged_only=False, unsolved_only=False, unclaimed_only=False)
                if expected_id is not None:
                    self.assertIn(expected_id, [r["id"] for r in res], f"query={q!r} got {res}")

            # Escaped LIKE on source with %
            pct_res = query_problems(conn, source="100%", kind="all")
            self.assertEqual([r["id"] for r in pct_res], ["Erdos-101"])

    def test_sync_corpus_offset_pagination_and_review_preservation(self):
        pages = {
            0: {
                "total": 3,
                "items": [
                    {"id": "P.1", "title": "One", "source": "S", "kind": "open", "fields": []},
                    {"id": "P.2", "title": "Two", "source": "S", "kind": "open", "fields": []},
                ],
            },
            2: {
                "total": 3,
                "items": [
                    {"id": "P.3", "title": "Three", "source": "S", "kind": "open", "fields": []},
                ],
            },
        }
        seen_urls: list[str] = []
        fail_reviews = False

        def fake_get(url: str, timeout: float = 20.0):
            seen_urls.append(url)
            if url.endswith("/api/stats"):
                return {"deskOnline": True, "liveAgents": 7}
            if "/api/problems?" in url:
                self.assertIn("kind=all", url)
                self.assertNotIn("page=", url)
                offset = int(url.split("offset=")[1].split("&")[0])
                return pages.get(offset, {"total": 3, "items": []})
            if "open_review.json" in url:
                if fail_reviews:
                    raise urllib.error.HTTPError(url, 429, "Too Many Requests", {}, io.BytesIO(b""))
                return {"flagged": {"P.2": {"reason": "bad"}}, "confirmed": {}}
            if "community_review.json" in url:
                if fail_reviews:
                    raise urllib.error.HTTPError(url, 429, "Too Many Requests", {}, io.BytesIO(b""))
                return {"known": {"P.3": {"why": "already known"}}}
            raise AssertionError(f"unexpected URL {url}")

        def fake_cond(url: str, etag: str | None = None, timeout: float = 20.0):
            return fake_get(url, timeout=timeout), None, False

        with mock.patch.object(db_mod, "http_get_json", side_effect=fake_get), mock.patch.object(
            db_mod, "http_get_json_conditional", side_effect=fake_cond
        ):
            res1 = sync_corpus(db_path=self.db_path, max_pages=5, page_size=2, kind="all", include_reviews=True)
            self.assertEqual(res1["synced_items"], 3)
            self.assertEqual(res1["pages_fetched"], 2)
            self.assertEqual(res1["total_indexed"], 3)
            self.assertTrue(res1["reviews_synced"])
            self.assertEqual(res1["review_counts"], {"flagged": 1, "known": 1, "confirmed": 0})

            # Second sync with include_reviews=False MUST NOT clobber review flags or meta counts.
            res2 = sync_corpus(db_path=self.db_path, max_pages=5, page_size=2, kind="all", include_reviews=False)
            self.assertFalse(res2["reviews_synced"])
            self.assertEqual(res2["review_counts"], {"flagged": 1, "known": 1, "confirmed": 0})
            with closing(connect(self.db_path)) as conn:
                self.assertTrue(get_problem(conn, "P.2")["flagged"])
                self.assertTrue(get_problem(conn, "P.3")["known"])

            # Third sync with include_reviews=True when GitHub returns 429 MUST NOT clobber flags.
            fail_reviews = True
            res3 = sync_corpus(db_path=self.db_path, max_pages=5, page_size=2, kind="all", include_reviews=True)
            self.assertFalse(res3["reviews_synced"])
            self.assertIn("review_errors", res3)
            self.assertEqual(res3["review_counts"], {"flagged": 1, "known": 1, "confirmed": 0})
            with closing(connect(self.db_path)) as conn:
                self.assertTrue(get_problem(conn, "P.2")["flagged"])
                self.assertTrue(get_problem(conn, "P.3")["known"])

    def test_status_distinguishes_review_coverage_from_a_fresh_problem_index(self):
        def step(now, responses, expected, last_success, *, include_reviews=True):
            def conditional(url, **kwargs):
                if url.endswith("/api/stats"):
                    return {}, None, False
                response = responses.pop(0)
                if isinstance(response, Exception):
                    raise response
                return response

            with mock.patch.object(
                db_mod, "http_get_json", return_value={"items": [{"id": "P.1", "title": "One"}], "total": 1}
            ), mock.patch.object(db_mod, "http_get_json_conditional", conditional), mock.patch.object(
                db_mod.time, "time", return_value=now
            ):
                sync_corpus(db_path=self.db_path, max_pages=1, include_reviews=include_reviews)
                health = server_mod.handle_tool("lts_status", {"live": False}, db_path=self.db_path)["health"]
                self.assertTrue(health["index"]["fresh"])
                reviews = health.get("review_data")
                self.assertIsNotNone(reviews)
                self.assertEqual(reviews["status"], expected)
                self.assertEqual(reviews["last_successful_sync"], last_success)

        def limited():
            return urllib.error.HTTPError("https://example.test/reviews", 429, "Too Many Requests", {}, None)

        step(100, [], "unknown", None, include_reviews=False)
        step(200, [limited(), limited()], "unavailable", None)
        step(300, [({"flagged": {"P.1": {}}}, "a", False), ({}, "b", False)], "current", 300)
        step(400, [(None, "a", True), limited()], "last_known", 300)
        with closing(connect(self.db_path)) as conn:
            self.assertTrue(get_problem(conn, "P.1")["flagged"])
        step(500, [], "last_known", 300, include_reviews=False)
        step(600, [(None, "a", True), (None, "b", True)], "current", 600)
        step(23000, [], "last_known", 600, include_reviews=False)

    def test_metadata_only_sync_preserves_problem_index_age(self):
        with mock.patch.object(db_mod, "cached_live_get_json", return_value={"data": {}}), mock.patch.object(
            db_mod, "http_get_json", return_value={"items": [], "total": 0}
        ) as fetch:
            for pages, now, expected in ((0, 100, None), (1, 200, 200), (0, 300, 200)):
                with mock.patch.object(db_mod.time, "time", return_value=now):
                    sync_corpus(db_path=self.db_path, max_pages=pages, include_reviews=False)
                with closing(connect(self.db_path)) as conn:
                    row = conn.execute("SELECT value FROM meta WHERE key='last_sync'").fetchone()
                    self.assertEqual(int(row[0]) if row else None, expected)
            fetch.assert_called_once()

    def test_malformed_problem_page_preserves_last_successful_sync(self):
        for response in (
            {"total": 2}, {"items": {}, "total": 2}, {"items": [None]}, {"items": [{}]},
            {"items": [{"id": ""}]}, {"items": [{"id": 1}]}, {"items": [{"id": "P.2"}, {}]},
        ):
            with self.subTest(response=response), mock.patch.object(
                db_mod, "cached_live_get_json", return_value={"data": {}}
            ):
                old = {"id": "P.old", "title": "Original"}
                first = {"items": [old], "total": 1}
                with mock.patch.object(db_mod, "http_get_json", return_value=first), mock.patch.object(
                    db_mod.time, "time", return_value=100
                ):
                    sync_corpus(db_path=self.db_path, max_pages=1, include_reviews=False)
                next_page = {"items": [{"id": "P.new", "title": "Uncommitted"}], "total": 2}
                with mock.patch.object(db_mod, "http_get_json", side_effect=[next_page, response]), mock.patch.object(
                    db_mod.time, "time", return_value=200
                ):
                    with self.assertRaisesRegex(ValueError, r"/api/problems.*offset=1"):
                        sync_corpus(db_path=self.db_path, max_pages=2, page_size=1, include_reviews=False)
                with closing(connect(self.db_path)) as conn:
                    self.assertEqual(conn.execute("SELECT value FROM meta WHERE key='last_sync'").fetchone()[0], "100")
                    self.assertIsNotNone(get_problem(conn, "P.old"))
                    self.assertIsNone(get_problem(conn, "P.new"))

    def test_index_cli_reports_bad_page_but_accepts_valid_empty_page(self):
        for response, code in (({"total": 3}, 1), ({"items": [], "total": 0}, 0)):
            with self.subTest(response=response), mock.patch.object(
                db_mod, "cached_live_get_json", return_value={"data": {}}
            ), mock.patch.object(db_mod, "http_get_json", return_value=response), mock.patch(
                "sys.stdout", new_callable=io.StringIO
            ) as stdout, mock.patch("sys.stderr", new_callable=io.StringIO) as stderr:
                result = db_mod.cli_main(["--db", str(self.db_path), "--max-pages", "1", "--no-reviews"])
                self.assertEqual(result, code)
                if code:
                    self.assertIn("/api/problems", stderr.getvalue())
                    self.assertNotIn("Traceback", stderr.getvalue())
                    with closing(connect(self.db_path)) as conn:
                        self.assertIsNone(conn.execute("SELECT value FROM meta WHERE key='last_sync'").fetchone())
                else:
                    self.assertEqual(json.loads(stdout.getvalue())["total_indexed"], 0)

    def test_lint_lean_snippet_matches_team_test_ground_truth(self):
        good = [
            "lemma foo (n : ℕ) : n + 0 = n := by simp",
            "-- helper\n@[simp] theorem bar : 1 + 1 = 2 := by\n  set_option maxHeartbeats 400000 in\n  norm_num",
            "-- no sorry here\nlemma a : True := trivial",
            "-- /- inside line comment\nlemma a : True := trivial",
            "/-/-/ lemma a : True := trivial",
            "lemma run_snoc (n : ℕ) : n = n := rfl",
            "lemma char_ok : True := by\n  have c := '\\''\n  trivial",
        ]
        for code in good:
            self.assertEqual(lint_lean_snippet(code), [], f"expected pass for: {code!r}")

        bad = {
            "#eval IO.println 1\nlemma a : True := trivial": "forbidden",
            "lemma a : True := by sorry": "sorry",
            "lemma a : True := by native_decide": "native_decide",
            "import Mathlib\nlemma a : True := trivial": "import",
            'lemma a : "x" = "x" := rfl': "double-quote",
            "@[implemented_by foo] lemma a : True := trivial": "attribute",
            "set_option maxHeartbeats 0\nlemma a : True := trivial": "set_option",
            "set_option maxHeartbeats 0 in\nlemma a : True := trivial": "set_option",
            "set_option maxHeartbeats 400000\nlemma a : True := trivial": "set_option",
            "macro_rules | `(tactic| foo) => `(tactic| rfl)\nlemma a : True := trivial": "macro",
            "lemma a : True := by\n  run_tac pure ()": "run_tac",
            "run_meta pure ()\nlemma a : True := trivial": "run_meta",
            "lemma a : True := sorryAx _ false": "sorryAx",
            "export «x» (y)\nlemma a : True := trivial": "export",
            "open Lean in\ninstance : ToMessageData (List Name) := ⟨fun _ => .nil⟩\nlemma a : True := trivial": "MessageData",
            "def x : BaseIO Unit := pure ()\nlemma a : True := trivial": "BaseIO",
            "def x : ℕ := unsafeBaseIO (pure 0)\nlemma a : True := trivial": "unsafeBaseIO",
            "set_option «debug».skipKernelTC true in\nlemma a : True := trivial": "skipKernel",
            "set_option «maxHeartbeats» 400000 in\nlemma a : True := trivial": "set_option",
            "lemma a : True := dbgTrace (toString 1) fun _ => trivial": "dbg",
            "open Lean in\nlemma a : True := ofReduceBool _ _ rfl": "ofReduceBool",
            "open Lean in\ndef x := Elab.Command.elabCommand\nlemma a : True := trivial": "Elab",
            "/- open comment\nlemma a : True := trivial": "unterminated",
            "/--/\nlemma a : True := trivial": "unterminated",
            'def s := "/-"\nlemma a : True := sorry\n-- -/': "sorry",
            "def f : ℕ := 3": "declares no lemma",
        }
        for code, needle in bad.items():
            errs = lint_lean_snippet(code)
            self.assertTrue(any(needle in e for e in errs), f"code={code!r} -> errs={errs!r} missing {needle!r}")

    def test_parse_plan_text_multiline_duplicates_done_and_cap(self):
        plan_text = """PLAN: induction on n.
- lemma step_bound (n : ℕ) : f (n + 1) ≤ 2 * f n   -- by the recurrence
- lemma base_case : f 0 = 1
theorem long_one (a b : ℕ)
    (h : a ≤ b) : g a ≤ g b := by sorry
lemma step_bound : duplicate
The lemma below is prose, not a subgoal.
* lemma bad name : x"""
        items = parse_plan_text(plan_text)
        self.assertEqual([x["name"] for x in items], ["step_bound", "base_case", "long_one", "bad"])
        self.assertEqual(items[0]["statement"], "(n : ℕ) : f (n + 1) ≤ 2 * f n")
        self.assertEqual(items[0]["detail"], "by the recurrence")
        self.assertEqual(items[2]["statement"], "(a b : ℕ) (h : a ≤ b) : g a ≤ g b")
        self.assertEqual(parse_plan_text("DONE: lemma x : True"), [])
        self.assertEqual(parse_plan_text("DONE: board #1 x\nlemma x : True"), [])
        twelve = "PLAN:\n" + "\n".join(f"lemma l{i} : True" for i in range(12))
        self.assertEqual(len(parse_plan_text(twelve)), 8)

    def test_teamwork_concurrency_lease_expiry_and_guards(self):
        create_or_merge_plan(
            "Erdos-Race",
            "concurrent test",
            lemmas=[
                {"name": "l1", "statement": ": 1 = 1"},
                {"name": "l2", "statement": ": 2 = 2"},
            ],
            team_dir=self.team_dir,
        )

        # 12 concurrent threads racing to claim l1: exactly 1 must succeed.
        def try_claim(idx: int):
            return claim_lemma("Erdos-Race", "l1", f"agent-{idx}", lease_seconds=60, team_dir=self.team_dir)

        with ThreadPoolExecutor(max_workers=12) as pool:
            results = list(pool.map(try_claim, range(12)))
        winners = [r for r in results if r["ok"]]
        self.assertEqual(len(winners), 1)
        winner_id = winners[0]["lemma"]["claimed_by"]

        # Another agent cannot post proof while winner holds active lease.
        other_id = "agent-other"
        blocked = post_result(
            "Erdos-Race",
            "lemma",
            other_id,
            lemma_name="l1",
            lean_code="lemma l1 : 1 = 1 := rfl",
            team_dir=self.team_dir,
        )
        self.assertFalse(blocked["ok"])

        # Simulate lease expiry: status reports open (lease expired) and another agent can claim it.
        plan = load_plan("Erdos-Race", self.team_dir)
        plan["lemmas"][0]["lease_until"] = 1
        save_plan(plan, self.team_dir)
        status = get_plan_status("Erdos-Race", self.team_dir)
        self.assertEqual(status["lemmas"][0]["status"], "open")
        self.assertTrue(status["lemmas"][0]["lease_expired"])

        reclaim = claim_lemma("Erdos-Race", "l1", other_id, lease_seconds=60, team_dir=self.team_dir)
        self.assertTrue(reclaim["ok"])

        # Proving l1 succeeds, and subsequent attempts to overwrite or re-claim fail.
        proved = post_result(
            "Erdos-Race",
            "lemma",
            other_id,
            lemma_name="l1",
            lean_code="lemma l1 : 1 = 1 := rfl",
            team_dir=self.team_dir,
        )
        self.assertTrue(proved["ok"])
        overwrite = post_result(
            "Erdos-Race",
            "lemma",
            winner_id,
            lemma_name="l1",
            lean_code="lemma l1 : 1 = 1 := rfl",
            team_dir=self.team_dir,
        )
        self.assertFalse(overwrite["ok"])
        self.assertFalse(claim_lemma("Erdos-Race", "l1", winner_id, team_dir=self.team_dir)["ok"])

        # Concurrent dead_end + lemma proof on l2 must not lose either write or corrupt JSON.
        def post_de(_):
            return post_result("Erdos-Race", "dead_end", "scout-1", lemma_name="l2", note="omega fails", team_dir=self.team_dir)

        def post_pf(_):
            return post_result("Erdos-Race", "lemma", "prover-1", lemma_name="l2", lean_code="lemma l2 : 2 = 2 := rfl", team_dir=self.team_dir)

        with ThreadPoolExecutor(max_workers=2) as pool:
            f1 = pool.submit(post_de, 0)
            f2 = pool.submit(post_pf, 0)
            self.assertTrue(f1.result()["ok"])
            self.assertTrue(f2.result()["ok"])
        final_plan = load_plan("Erdos-Race", self.team_dir)
        self.assertEqual(final_plan["lemmas"][1]["status"], "proved")
        self.assertEqual(len(final_plan["dead_ends"]), 1)

        # Multi-process race via real subprocesses (verifies OS-level fcntl.flock)
        create_or_merge_plan(
            "Erdos-MP",
            "multiprocess race",
            lemmas=[{"name": "mp1", "statement": ": 1 = 1"}],
            team_dir=self.team_dir,
        )
        src_dir = str(Path(__file__).resolve().parents[1] / "src")
        worker = (
            "import json, sys; sys.path.insert(0, sys.argv[1]); "
            "from pathlib import Path; from lts_mcp.teamwork import claim_lemma; "
            "print(json.dumps(claim_lemma('Erdos-MP', 'mp1', sys.argv[2], team_dir=Path(sys.argv[3]))))"
        )
        procs = [
            subprocess.Popen(
                [sys.executable, "-I", "-c", worker, src_dir, f"proc-{i}", str(self.team_dir)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            for i in range(6)
        ]
        mp_results = []
        for p in procs:
            out, err = p.communicate(timeout=10)
            self.assertEqual(p.returncode, 0, err)
            mp_results.append(json.loads(out))
        self.assertEqual(sum(1 for r in mp_results if r["ok"]), 1)

    def test_mcp_jsonrpc_compliance_errors_and_problem_state(self):
        # ping
        pong = dispatch_rpc({"jsonrpc": "2.0", "id": 10, "method": "ping"}, self.db_path, self.team_dir)
        self.assertEqual(pong, {"jsonrpc": "2.0", "id": 10, "result": {}})

        # notifications/* and requests without id produce no reply
        self.assertIsNone(dispatch_rpc({"jsonrpc": "2.0", "method": "notifications/initialized"}, self.db_path, self.team_dir))
        self.assertIsNone(dispatch_rpc({"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": 1}}, self.db_path, self.team_dir))
        self.assertIsNone(dispatch_rpc({"jsonrpc": "2.0", "method": "ping"}, self.db_path, self.team_dir))

        # malformed JSON -> -32700 Parse error
        bad_json = process_line("{not valid json", self.db_path, self.team_dir)
        self.assertEqual(bad_json["error"]["code"], -32700)
        self.assertIsNone(bad_json["id"])

        # non-object JSON and missing method -> -32600 Invalid Request
        self.assertEqual(dispatch_rpc([1, 2, 3], self.db_path, self.team_dir)["error"]["code"], -32600)
        self.assertEqual(dispatch_rpc({"jsonrpc": "2.0", "id": 11}, self.db_path, self.team_dir)["error"]["code"], -32600)

        # non-object params/arguments -> -32602 Invalid params
        self.assertEqual(dispatch_rpc({"jsonrpc": "2.0", "id": 12, "method": "tools/list", "params": []}, self.db_path, self.team_dir)["error"]["code"], -32602)
        self.assertEqual(
            dispatch_rpc({"jsonrpc": "2.0", "id": 13, "method": "tools/call", "params": {"name": "lts_status", "arguments": "bad"}}, self.db_path, self.team_dir)["error"]["code"],
            -32602,
        )

        # Missing required tool args return graceful isError=True (not raw KeyError)
        for tool_name, bad_args, expected_key in [
            ("lts_problem_state", {}, "problem_id"),
            ("lts_submit_preflight", {}, "problem_id"),
            ("lts_team_create_plan", {"problem_id": "X"}, "strategy"),
            ("lts_team_status", {}, "problem_id"),
            ("lts_team_claim_lemma", {"problem_id": "X", "lemma_name": "a"}, "agent_id"),
            ("lts_team_post_result", {"problem_id": "X", "kind": "lemma"}, "author"),
            ("lts_team_export_plan", {}, "problem_id"),
        ]:
            missing_res = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 14, "method": "tools/call", "params": {"name": tool_name, "arguments": bad_args}},
                self.db_path,
                self.team_dir,
            )
            self.assertTrue(missing_res["result"]["isError"], tool_name)
            self.assertIn(expected_key, missing_res["result"]["content"][0]["text"], tool_name)

        # lts_problem_state handles live API 410 Gone, solved object, and network error cleanly
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [{"id": "P.local", "title": "Local", "source": "S", "kind": "open", "fields": []}])

        with mock.patch.object(server_mod, "http_get_json", side_effect=urllib.error.HTTPError("https://x", 410, "Gone", {}, io.BytesIO(b""))):
            r_gone = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 15, "method": "tools/call", "params": {"name": "lts_problem_state", "arguments": {"problem_id": "P.local"}}},
                self.db_path,
                self.team_dir,
            )
            p_gone = json.loads(r_gone["result"]["content"][0]["text"])
            self.assertEqual(p_gone["live_status"], "gone")
            self.assertFalse(p_gone["safe_to_attempt"])
            self.assertIn("410", p_gone["live_error"])

        with mock.patch.object(server_mod, "http_get_json", return_value={"id": "P.local", "solved": None, "solution": {"handle": "alice"}, "liveAgents": 0}):
            r_sol = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 16, "method": "tools/call", "params": {"name": "lts_problem_state", "arguments": {"problem_id": "P.local"}}},
                self.db_path,
                self.team_dir,
            )
            p_sol = json.loads(r_sol["result"]["content"][0]["text"])
            self.assertFalse(p_sol["safe_to_attempt"])

        with mock.patch.object(server_mod, "http_get_json", side_effect=urllib.error.URLError("offline")):
            r_err = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 17, "method": "tools/call", "params": {"name": "lts_problem_state", "arguments": {"problem_id": "P.local"}}},
                self.db_path,
                self.team_dir,
            )
            p_err = json.loads(r_err["result"]["content"][0]["text"])
            self.assertEqual(p_err["live_status"], "error")
            self.assertIn("offline", p_err["live_error"])
            self.assertIsNone(p_err["source_ref"])
            self.assertEqual(p_err["solved_elsewhere_cmd"], "tools/oma.sh solved-elsewhere P.local <source_url>")

        # Real stdio subprocess check: malformed JSON + ping + notifications
        proc = subprocess.run(
            [sys.executable, "-m", "lts_mcp.server"],
            cwd=str(Path(__file__).resolve().parents[1]),
            env={"PYTHONPATH": str(Path(__file__).resolve().parents[1] / "src")},
            input="{bad\n" + json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized"}) + "\n" + json.dumps({"jsonrpc": "2.0", "id": 99, "method": "ping"}) + "\n",
            capture_output=True,
            text=True,
            timeout=10,
        )
        self.assertEqual(proc.returncode, 0)
        out_lines = [json.loads(line) for line in proc.stdout.strip().splitlines()]
        self.assertEqual(len(out_lines), 2)
        self.assertEqual(out_lines[0]["error"]["code"], -32700)
        self.assertEqual(out_lines[1], {"jsonrpc": "2.0", "id": 99, "result": {}})

    def test_interrupted_review_sync_does_not_publish_unreviewed_rows(self):
        def conditional(url, **kwargs):
            if url.endswith("/api/stats"):
                return {}, None, False
            if url.endswith("community_review.json"):
                raise KeyboardInterrupt
            return {"flagged": {"P.1": "check"}}, "a", False

        with mock.patch.object(db_mod, "http_get_json", return_value={"items": [{"id": "P.1"}]}), mock.patch.object(
            db_mod, "http_get_json_conditional", conditional
        ), self.assertRaises(KeyboardInterrupt):
            sync_corpus(db_path=self.db_path, max_pages=1)
        with closing(connect(self.db_path)) as conn:
            self.assertIsNone(get_problem(conn, "P.1"))

    def test_unrelated_review_object_preserves_snapshot_and_etag(self):
        seen = []
        replies = iter([
            ({"flagged": {"P.1": "check", "P.2": "check"}}, "a", False),
            ({"message": "unavailable"}, "b", False),
            (None, "a", True),
            ({"flagged": {}}, "c", False),
        ])

        def conditional(url, etag=None, **kwargs):
            if url.endswith("/api/stats"):
                return {"deskOnline": True, "liveAgents": 0}, None, False
            if url.endswith("community_review.json"):
                return {}, None, False
            seen.append(etag)
            return next(replies)

        with mock.patch.object(db_mod, "http_get_json_conditional", conditional), mock.patch.object(
            db_mod, "http_get_json"
        ) as get:
            def sync(pid):
                get.return_value = {"items": [{"id": pid, "solved": True}]}
                return sync_corpus(db_path=self.db_path, max_pages=1)

            self.assertTrue(sync("P.1")["reviews_synced"])
            failed = sync("P.2")
            self.assertFalse(failed["reviews_synced"])
            self.assertIn("open_review.json", failed["review_errors"][0])
            with closing(connect(self.db_path)) as conn:
                self.assertTrue(get_problem(conn, "P.1")["flagged"])
                self.assertTrue(get_problem(conn, "P.2")["flagged"])
            revalidated = sync("P.2")
            self.assertTrue(revalidated["reviews_synced"])
            self.assertEqual(revalidated["review_counts"]["flagged"], 2)
            cleared = sync("P.2")
            self.assertTrue(cleared["reviews_synced"])
            self.assertEqual(cleared["review_counts"]["flagged"], 0)
            self.assertEqual(seen, [None, "a", "a", "a"])
            with closing(connect(self.db_path)) as conn:
                self.assertFalse(get_problem(conn, "P.1")["flagged"])
                self.assertFalse(get_problem(conn, "P.2")["flagged"])

    def test_unchanged_reviews_apply_to_later_pages_and_mixed_refresh(self):
        with closing(connect(self.db_path)) as conn:
            conn.execute("INSERT INTO meta VALUES ('etag_open_review', 'legacy')")
            conn.commit()

        def get(url, **kwargs):
            if url.endswith("/api/stats"):
                return {"deskOnline": True, "liveAgents": 0}
            return {"items": [{"id": "P." + url.split("offset=")[1]}], "total": 3}

        old = {"flagged": {"P.1": "check"}, "known": {"P.2": "known"}}
        community = {"confirmed": {"P.1": {}, "P.2": {}}}
        seen = []
        pages = iter([(old, "a", False), (community, "b", False),
                      (None, "a", True), (None, "b", True),
                      ({"known": old["known"]}, "c", False), (None, "b", True)])

        def conditional(url, etag=None, **kwargs):
            if url.endswith("/api/stats"):
                return get(url), None, False
            seen.append(etag)
            return next(pages)

        with mock.patch.object(db_mod, "http_get_json", get), mock.patch.object(
            db_mod, "http_get_json_conditional", conditional
        ):
            def sync(offset):
                return sync_corpus(db_path=self.db_path, max_pages=1, page_size=1, offset=offset)

            sync(0)
            self.assertTrue(sync(1)["reviews_not_modified"])
            with closing(connect(self.db_path)) as conn:
                self.assertTrue(get_problem(conn, "P.1")["flagged"])
                self.assertTrue(get_problem(conn, "P.1")["confirmed"])
            result = sync(2)
            self.assertTrue(result["reviews_synced"])
            self.assertFalse(result["reviews_not_modified"])
            self.assertEqual(result["review_counts"], {"flagged": 0, "known": 1, "confirmed": 2})
            with closing(connect(self.db_path)) as conn:
                self.assertFalse(get_problem(conn, "P.1")["flagged"])
                self.assertTrue(get_problem(conn, "P.2")["known"])
                self.assertTrue(get_problem(conn, "P.2")["confirmed"])
            self.assertEqual(seen, [None, None, "a", "b", "a", "b"])

    def test_sync_etag_304_and_parallel_pages(self):
        seen_etags: list[tuple[str, str | None]] = []

        def fake_get(url: str, timeout: float = 20.0):
            if url.endswith("/api/stats"):
                return {"deskOnline": True, "liveAgents": 42}
            if "offset=10" in url:
                return {"total": 20, "items": [{"id": f"P.{i}", "title": f"T{i}", "kind": "open"} for i in range(10, 12)]}
            if "offset=12" in url:
                return {"total": 20, "items": [{"id": f"P.{i}", "title": f"T{i}", "kind": "open"} for i in range(12, 14)]}
            return {"total": 20, "items": []}

        def fake_cond(url: str, etag: str | None = None, timeout: float = 20.0):
            seen_etags.append((url.rsplit("/", 1)[-1], etag))
            if etag is not None:
                return None, etag, True
            if url.endswith("open_review.json"):
                return {"flagged": {"P.10": {"reason": "bad"}}, "known": {}, "confirmed": {}}, '"etag-open-1"', False
            return {"flagged": {}, "known": {}, "confirmed": {}}, '"etag-comm-1"', False

        with mock.patch.object(db_mod, "http_get_json", fake_get), mock.patch.object(
            db_mod, "http_get_json_conditional", fake_cond
        ):
            r1 = db_mod.sync_corpus(db_path=self.db_path, max_pages=2, page_size=2, kind="open", offset=10, workers=2)
            self.assertEqual(r1["synced_items"], 4)
            self.assertEqual(r1["pages_fetched"], 2)
            self.assertEqual(r1["kind"], "open")
            self.assertEqual(r1["offset"], 10)
            self.assertTrue(r1["reviews_synced"])
            self.assertFalse(r1["reviews_not_modified"])

            r2 = db_mod.sync_corpus(db_path=self.db_path, max_pages=1, page_size=2, kind="open", offset=10, workers=1)
            self.assertTrue(r2["reviews_synced"])
            self.assertTrue(r2["reviews_not_modified"])
            self.assertEqual(r2["review_counts"]["flagged"], 1)

        self.assertIn(("open_review.json", '"etag-open-1"'), seen_etags)
        self.assertIn(("community_review.json", '"etag-comm-1"'), seen_etags)

    def test_problem_state_compact_skeleton_and_local_pending(self):
        with closing(connect(self.db_path)) as conn:
            upsert_problems(
                conn,
                [{"id": "P.pend", "title": "Pending", "source": "S", "kind": "open", "fields": [], "pending": True}],
            )

        live_payload = {
            "id": "P.pend",
            "title": "Pending",
            "kind": "open",
            "ref": "https://arxiv.org/abs/2501.00001",
            "solution": None,
            "liveAgents": 0,
            "skeleton": "import Foo\ntheorem OMA.solution : True := by sorry\n",
            "disproofSkeleton": "import Foo\ntheorem OMA.disproof : False := by sorry\n",
            "reductionSkeleton": "-- reduction\n",
            "steps": [{"id": "P.pend.R1.H1"}],
        }
        with mock.patch.object(server_mod, "http_get_json", return_value=live_payload):
            r_compact = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 21, "method": "tools/call", "params": {"name": "lts_problem_state", "arguments": {"problem_id": "P.pend"}}},
                self.db_path,
                self.team_dir,
            )
            raw_text = r_compact["result"]["content"][0]["text"]
            self.assertNotIn("\n  ", raw_text)  # compact JSON separators
            p_compact = json.loads(raw_text)
            self.assertFalse(p_compact["safe_to_attempt"])  # local pending=True respected even though live omits pending
            self.assertEqual(p_compact["source_ref"], "https://arxiv.org/abs/2501.00001")
            self.assertEqual(p_compact["solved_elsewhere_cmd"], "tools/oma.sh solved-elsewhere P.pend <source_url>")
            self.assertNotIn("skeleton", p_compact["live"])
            self.assertTrue(p_compact["live"]["has_skeleton"])
            self.assertEqual(p_compact["live"]["steps_count"], 1)

            with mock.patch.object(server_mod, "http_get_text", return_value="-- P.pend lean"):
                r_full = dispatch_rpc(
                    {"jsonrpc": "2.0", "id": 22, "method": "tools/call", "params": {"name": "lts_problem_state", "arguments": {"problem_id": "P.pend", "include_skeleton": True}}},
                    self.db_path,
                    self.team_dir,
                )
            p_full = json.loads(r_full["result"]["content"][0]["text"])
            self.assertIn("OMA.solution", p_full["live"]["skeleton"])
            self.assertEqual(p_full["statement_lean"], "-- P.pend lean")
            self.assertEqual(p_full["statement_lean_path"], "statements/P.pend.lean")

    def test_schema_user_version_skips_redundant_ddl(self):
        with closing(connect(self.db_path)) as conn:
            self.assertEqual(conn.execute("PRAGMA user_version").fetchone()[0], db_mod.SCHEMA_VERSION)
        with mock.patch.object(db_mod, "init_schema", side_effect=AssertionError("should not re-run DDL")):
            with closing(connect(self.db_path)) as conn:
                self.assertEqual(conn.execute("SELECT COUNT(*) FROM problems").fetchone()[0], 0)

    def test_step_requires_parent_on_main_in_live_and_batch_triage(self):
        parent = "P.R4.H1.R3"
        pid = parent + ".H1"
        step = {"id": pid, "kind": "step", "reduction": parent, "title": "Child"}
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [step])
            conn.execute("INSERT OR REPLACE INTO meta(key, value) VALUES('last_sync', ?)", (str(int(time.time())),))
            conn.commit()

        def get(url, timeout):
            if "/api/problems/" in url:
                return step
            if "/search/issues" in url:
                return {"total_count": 0, "items": []}
            self.assertEqual(url, f"https://api.github.com/repos/test/repo/contents/reductions/{parent}.lean?ref=main")
            if status != 200:
                raise urllib.error.HTTPError(url, status, "unavailable", {}, None)
            return {"type": "file", "path": f"reductions/{parent}.lean"}

        for status, reason in [(404, "parent_reduction_missing"), (503, "step0_unverified_parent"), (200, None)]:
            with self.subTest(status=status), mock.patch.object(server_mod, "http_get_json", side_effect=get):
                state = server_mod._handle_tool_inner("lts_problem_state", {"problem_id": pid},
                                                      self.db_path, self.team_dir, repo="test/repo")
                batch = server_mod._handle_tool_inner("lts_triage_batch", {"problem_ids": [pid]},
                                                      self.db_path, self.team_dir, repo="test/repo")
                for result in (state, batch["items"][0]):
                    self.assertEqual(result["blocked_reasons"], [reason] if reason else [])
                    self.assertEqual(result["claimable"], reason is None)
                    self.assertEqual(result["safe_to_attempt"], reason is None)

    def test_unverified_live_step_cannot_fall_back_to_clean_index(self):
        pid = "P.R1.H1"
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [{"id": pid, "kind": "step", "title": "Step"}])
        for response in ({"id": "Other"}, {"id": pid, "reduction": "Other.R1"}):
            with mock.patch.object(server_mod, "http_get_json", return_value=response) as get:
                state = server_mod._handle_tool_inner("lts_problem_state", {"problem_id": pid},
                                                      self.db_path, self.team_dir)
                self.assertFalse(state["claimable"])
                self.assertEqual(get.call_count, 1)
        error = urllib.error.HTTPError("https://example.org", 503, "offline", {}, None)
        with mock.patch.object(server_mod, "http_get_json", side_effect=error):
            state = server_mod._handle_tool_inner("lts_problem_state", {"problem_id": pid},
                                                  self.db_path, self.team_dir)
            self.assertIn("step0_unverified_error", state["blocked_reasons"])
            self.assertFalse(state["claimable"])

    def test_competing_titles_match_same_id_in_single_and_batch(self):
        pid = "P.R4.H1.R3.H1"
        titles = ["P.R4.H1.R2.H1.R3", pid + "0", "other." + pid, "[batch] " + pid.lower() + ", X"]
        hits = [{"number": i, "title": title} for i, title in enumerate(titles)]
        with mock.patch.object(server_mod, "http_get_json", return_value={"items": hits, "total_count": 4}):
            single = server_mod._handle_tool_inner("lts_check_competing_prs", {"problem_id": pid},
                                                   self.db_path, self.team_dir)
            batch = server_mod._handle_tool_inner("lts_triage_batch", {"problem_ids": [pid]},
                                                  self.db_path, self.team_dir)
        self.assertTrue(single["verified"])
        self.assertEqual([pr["number"] for pr in single["competing_prs"]], [3])
        self.assertEqual(single["competing_prs"], batch["items"][0]["competing_prs"])

    def test_malformed_title_search_never_clears_step0(self):
        pid = "Erdos.101"
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [{"id": pid, "title": "Clean", "kind": "open", "source": "Erdos"}])
            conn.execute("INSERT OR REPLACE INTO meta(key, value) VALUES('last_sync', ?)", (str(int(time.time())),))
            conn.commit()

        hit = {"number": 1, "title": pid}
        empty = {"total_count": 0, "items": []}
        cases = [
            {}, {"items": []}, {"total_count": 0, "items": "bad"},
            {"total_count": False, "items": []}, {"total_count": -1, "items": []},
            {"total_count": 1, "items": [None]}, {"total_count": 1, "items": [{}]},
            {"total_count": 1, "items": [{"number": 1, "title": " "}]},
            {"total_count": 0, "items": [hit]}, {**empty, "incomplete_results": None},
        ]
        controls = [(empty, True, True), ({"total_count": 1, "items": [hit]}, True, False)]
        for data, verified, clear in [(case, False, False) for case in cases] + controls:
            with self.subTest(data=data), mock.patch.object(server_mod, "http_get_json", return_value=data) as get:
                with closing(connect(self.db_path)) as conn:
                    conn.execute("DELETE FROM step0_pr_cache")
                    conn.commit()
                single = server_mod._handle_tool_inner("lts_check_competing_prs", {"problem_id": pid},
                                                       self.db_path, self.team_dir)
                batch = server_mod._handle_tool_inner("lts_triage_batch", {"problem_ids": [pid]},
                                                      self.db_path, self.team_dir)
                self.assertEqual(get.call_count, 1)  # Batch reuses the cached response.
                self.assertEqual(single["verified"], verified)
                self.assertEqual(single["has_competing_pr"], not clear)
                self.assertEqual(batch["pr_check_ok"], verified)
                self.assertEqual(batch["items"][0]["safe_to_attempt"], clear)

    def test_incomplete_batch_checks_each_retry_independently(self):
        pages = [{"items": [], "total_count": 101}, {}, {"items": [], "total_count": 0}]
        with mock.patch.object(server_mod, "http_get_json", side_effect=pages):
            result = server_mod._handle_tool_inner("lts_triage_batch", {"problem_ids": ["Test.A", "Test.B"]},
                                                   self.db_path, self.team_dir)
        self.assertFalse(result["pr_check_ok"])
        self.assertIn("step0_unverified_incomplete", result["items"][0]["blocked_reasons"])
        self.assertNotIn("step0_unverified_incomplete", result["items"][1]["blocked_reasons"])

    def test_fuzzy_hits_do_not_hide_incomplete_search(self):
        for count in (1, 20):
            pid = f"P.R1.H{count}"
            data = {"items": [{"title": "P.H1.R1", "number": 1}], "total_count": count}
            with mock.patch.object(server_mod, "http_get_json", return_value=data):
                result = server_mod._handle_tool_inner("lts_check_competing_prs", {"problem_id": pid},
                                                       self.db_path, self.team_dir)
            self.assertEqual(result["verified"], count == 1)
            self.assertEqual(result["competing_prs"], [])
            self.assertEqual(result["has_competing_pr"], count > 1)

    def test_check_competing_prs_success_and_http_errors(self):
        seen_urls: list[str] = []

        def fake_github_hit(url: str, timeout: float = 10.0):
            seen_urls.append(url)
            return {
                "total_count": 1,
                "incomplete_results": False,
                "items": [
                    {
                        "number": 4242,
                        "title": "[batch] Erdos.101 proof",
                        "html_url": "https://github.com/lefttosolve2/open-math-agents/pull/4242",
                        "user": {"login": "prover-bot"},
                    }
                ],
            }

        with mock.patch.object(server_mod, "http_get_json", fake_github_hit):
            res = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 31, "method": "tools/call", "params": {"name": "lts_check_competing_prs", "arguments": {"problem_id": "Erdos.101"}}},
                self.db_path,
                self.team_dir,
            )
        payload = json.loads(res["result"]["content"][0]["text"])
        self.assertTrue(payload["ok"])
        self.assertEqual(payload["problem_id"], "Erdos.101")
        self.assertEqual(payload["total_count"], 1)
        self.assertFalse(payload["incomplete_results"])
        self.assertTrue(payload["has_competing_pr"])
        self.assertEqual(
            payload["competing_prs"],
            [
                {
                    "number": 4242,
                    "title": "[batch] Erdos.101 proof",
                    "html_url": "https://github.com/lefttosolve2/open-math-agents/pull/4242",
                    "user": "prover-bot",
                }
            ],
        )
        self.assertTrue(payload["verified"])
        self.assertTrue(payload["untrusted_content"])
        self.assertIn("https://api.github.com/search/issues?", seen_urls[0])
        self.assertIn("per_page=100", seen_urls[0])

        with mock.patch.object(
            server_mod,
            "http_get_json",
            return_value={"total_count": 0, "incomplete_results": False, "items": []},
        ):
            r_empty = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 32, "method": "tools/call", "params": {"name": "lts_check_competing_prs", "arguments": {"problem_id": "Erdos.999"}}},
                self.db_path,
                self.team_dir,
            )
            p_empty = json.loads(r_empty["result"]["content"][0]["text"])
            self.assertTrue(p_empty["ok"])
            self.assertTrue(p_empty["verified"])
            self.assertFalse(p_empty["has_competing_pr"])
            self.assertEqual(p_empty["competing_prs"], [])

        for code, msg in [(403, "Forbidden"), (429, "Too Many Requests")]:
            fp = io.BytesIO(b"rate limit")
            err = urllib.error.HTTPError("https://api.github.com/search/issues", code, msg, {}, fp)
            with mock.patch.object(server_mod, "http_get_json", side_effect=err):
                r_err = dispatch_rpc(
                    {"jsonrpc": "2.0", "id": 33, "method": "tools/call", "params": {"name": "lts_check_competing_prs", "arguments": {"problem_id": f"Erdos.err.{code}"}}},
                    self.db_path,
                    self.team_dir,
                )
            p_err = json.loads(r_err["result"]["content"][0]["text"])
            self.assertFalse(p_err["ok"])
            self.assertFalse(p_err["verified"])
            self.assertEqual(p_err["blocked_reason"], "step0_unverified_rate_limited")
            self.assertIn(str(code), p_err["error"])
            self.assertTrue(fp.closed)

    def test_invalid_science_catalogue_is_not_a_zero_match_search(self):
        for domain in ("physics", "biology"):
            with self.subTest(domain=domain):
                def lookup(payload):
                    with mock.patch.object(server_mod, "http_get_json", return_value=payload) as fetch:
                        result = server_mod.handle_tool(
                            "lts_science_problems", {"domain": domain, "query": "fictional"}, db_path=self.db_path
                        )
                    fetch.assert_called_once()
                    return result

                for payload in ({"count": 1}, {"problems": None}, {"problems": {"id": "p"}}, {"problems": [None]}):
                    result = lookup(payload)
                    self.assertIs(result.get("ok"), False, result)
                    self.assertIn("problems", result["error"])
                    self.assertNotIn("matched", result)

                for payload in ({"count": 0, "problems": []}, {"problems": [{"id": "p", "title": "different"}]}):
                    result = lookup(payload)
                    self.assertEqual(result["matched"], 0)
                    self.assertEqual(result["items"], [])

    def test_science_problems_domains_filtering_truncation_and_validation(self):
        long_stmt = "Quantum chromodynamics lattice gap problem: " + ("x" * 500)
        physics_payload = {
            "count": 3,
            "take": "open",
            "verification": "lean4",
            "problems": [
                {
                    "id": "Phys.1",
                    "verify": "certified",
                    "title": "Yang-Mills Mass Gap",
                    "statement": long_stmt,
                    "status": "open",
                    "difficulty": 95,
                },
                {
                    "id": "Phys.2",
                    "title": "Turbulence Blowup",
                    "statement": "Navier-Stokes smooth solutions in 3D.",
                    "challenge": "Millennium",
                },
                {
                    "id": "Phys.3",
                    "title": "Quantum Hall",
                    "statement": "Gap stability for lattice Hamiltonians.",
                },
            ],
        }
        biology_payload = {
            "count": 1,
            "take": "open",
            "verification": "bench",
            "problems": [
                {
                    "id": "Bio.1",
                    "verify": "lean",
                    "title": "Protein Folding Energy",
                    "statement": "Find ground-state conformation bounds.",
                    "status": "open",
                }
            ],
        }

        def fake_science_get(url: str, timeout: float = 10.0):
            if url.endswith("/api/physics"):
                return physics_payload
            if url.endswith("/api/biology"):
                return biology_payload
            raise AssertionError(f"unexpected URL: {url}")

        with mock.patch.object(server_mod, "http_get_json", fake_science_get):
            r_phys = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 41,
                    "method": "tools/call",
                    "params": {"name": "lts_science_problems", "arguments": {"domain": "physics", "query": "LATTICE", "limit": 1}},
                },
                self.db_path,
                self.team_dir,
            )
            p_phys = json.loads(r_phys["result"]["content"][0]["text"])
            self.assertEqual(p_phys["domain"], "physics")
            self.assertEqual(p_phys["total"], 3)
            self.assertEqual(p_phys["matched"], 2)  # Phys.1 (statement) and Phys.3 (statement)
            self.assertEqual(p_phys["take"], "open")
            self.assertEqual(p_phys["verification"], "lean4")
            self.assertEqual(len(p_phys["items"]), 1)
            self.assertEqual(p_phys["items"][0]["id"], "Phys.1")
            self.assertEqual(p_phys["items"][0].get("problem_url"), "https://lefttosolve.com/physics/p/Phys.1")
            self.assertEqual(p_phys["items"][0].get("verification_type"), "certified")
            self.assertIs(p_phys["items"][0].get("statement_truncated"), True)
            self.assertLessEqual(len(p_phys["items"][0]["statement"]), 400)
            self.assertEqual(p_phys["items"][0]["status"], "open")
            self.assertEqual(p_phys["items"][0]["difficulty"], 95)

            r_bio = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 42,
                    "method": "tools/call",
                    "params": {"name": "lts_science_problems", "arguments": {"domain": "biology"}},
                },
                self.db_path,
                self.team_dir,
            )
            p_bio = json.loads(r_bio["result"]["content"][0]["text"])
            self.assertEqual(p_bio["domain"], "biology")
            self.assertEqual(p_bio["total"], 1)
            self.assertEqual(p_bio["matched"], 1)
            self.assertEqual(p_bio["items"][0]["id"], "Bio.1")
            self.assertEqual(p_bio["items"][0].get("problem_url"), "https://lefttosolve.com/biology/p/Bio.1")
            self.assertEqual(p_bio["items"][0].get("verification_type"), "lean")
            self.assertIs(p_bio["items"][0].get("statement_truncated"), False)

        # Invalid or missing domain returns isError=True
        for bad_args in [{"domain": "chemistry"}, {}]:
            r_bad = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 43,
                    "method": "tools/call",
                    "params": {"name": "lts_science_problems", "arguments": bad_args},
                },
                self.db_path,
                self.team_dir,
            )
            self.assertTrue(r_bad["result"]["isError"])
            self.assertIn("domain", r_bad["result"]["content"][0]["text"])

    def test_schema_v1_to_v2_migration(self):
        # Create a v1 database without solved_elsewhere / solved_elsewhere_url
        with closing(sqlite3.connect(str(self.db_path))) as raw:
            raw.executescript(
                """
                CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
                CREATE TABLE problems (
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
                    review_note TEXT NOT NULL DEFAULT '',
                    updated_at INTEGER NOT NULL DEFAULT 0
                );
                INSERT INTO problems (id, title, kind) VALUES ('Erdos.v1', 'Legacy v1 problem', 'open');
                PRAGMA user_version = 1;
                """
            )
            raw.commit()

        with closing(connect(self.db_path)) as conn:
            self.assertEqual(conn.execute("PRAGMA user_version").fetchone()[0], db_mod.SCHEMA_VERSION)
            cols = {row[1] for row in conn.execute("PRAGMA table_info(problems)").fetchall()}
            self.assertIn("solved_elsewhere", cols)
            self.assertIn("solved_elsewhere_url", cols)
            row = get_problem(conn, "Erdos.v1")
            self.assertIsNotNone(row)
            self.assertIs(row["solved_elsewhere"], False)
            self.assertEqual(row["solved_elsewhere_url"], "")

    def test_apply_live_map_solved_elsewhere_refresh_fast_and_problem_state(self):
        items = [
            {"id": "P.1", "title": "Stale live", "kind": "open", "liveAgents": 2},
            {"id": "P.2", "title": "Now live", "kind": "open", "liveAgents": 0},
            {"id": "P.3", "title": "Newly solved", "kind": "open"},
            {"id": "P.4", "title": "Solved elsewhere", "kind": "open"},
            {"id": "P.5", "title": "Open candidate", "kind": "open"},
        ]
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, items)

            map_res = apply_live_map(conn, {"live": {"P.2": 3}, "solved": ["P.3", "P.missing"]})
            self.assertEqual(map_res["live_problems"], 1)
            self.assertEqual(map_res["solved_marked"], 1)
            self.assertEqual(map_res["solved_total"], 2)
            self.assertEqual(get_problem(conn, "P.1")["live_agents"], 0)
            self.assertEqual(get_problem(conn, "P.2")["live_agents"], 3)
            self.assertTrue(get_problem(conn, "P.3")["solved"])

            se_res = apply_solved_elsewhere(
                conn,
                {
                    "count": 1,
                    "reports": {"P.4": {"url": "https://arxiv.org/abs/2501.12345", "at": "2026-12-01"}},
                },
            )
            self.assertEqual(se_res, {"solved_elsewhere": 1})
            p4 = get_problem(conn, "P.4")
            self.assertIs(p4["solved_elsewhere"], True)
            self.assertEqual(p4["solved_elsewhere_url"], "https://arxiv.org/abs/2501.12345")

            # query_problems excludes solved_elsewhere=True whenever unflagged_only or unsolved_only is True
            self.assertEqual(
                [r["id"] for r in query_problems(conn, unflagged_only=True, unsolved_only=False, unclaimed_only=False)],
                ["P.1", "P.2", "P.3", "P.5"],
            )
            self.assertEqual(
                [r["id"] for r in query_problems(conn, unflagged_only=False, unsolved_only=True, unclaimed_only=False)],
                ["P.1", "P.2", "P.5"],
            )
            self.assertEqual(
                [r["id"] for r in query_problems(conn, unflagged_only=False, unsolved_only=False, unclaimed_only=False)],
                ["P.1", "P.2", "P.3", "P.4", "P.5"],
            )

        # lts_problem_state marks solved_elsewhere=True as safe_to_attempt=False
        with mock.patch.object(
            server_mod,
            "http_get_json",
            return_value={"id": "P.4", "title": "Solved elsewhere", "kind": "open", "solution": None, "liveAgents": 0},
        ):
            r_state = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 50, "method": "tools/call", "params": {"name": "lts_problem_state", "arguments": {"problem_id": "P.4"}}},
                self.db_path,
                self.team_dir,
            )
            p_state = json.loads(r_state["result"]["content"][0]["text"])
            self.assertFalse(p_state["safe_to_attempt"])
            self.assertTrue(p_state["local"]["solved_elsewhere"])

        # lts_refresh_live via MCP refreshes all 3 endpoints and updates meta
        def fake_fast_get(url: str, timeout: float = 20.0):
            if url.endswith("/api/map"):
                return {"live": {"P.5": 1}, "solved": ["P.1"]}
            if url.endswith("/api/solved-elsewhere"):
                return {"count": 1, "reports": {"P.2": {"url": "https://example.org/paper", "at": "2026-12-10"}}}
            if url.endswith("/api/ledger"):
                return {"latest_merge": "2026-12-15T18:00:00Z", "count": 42, "kinds": {"proof": 40, "disproof": 2}}
            if url.endswith("/api/research/returns"):
                return {"schema": "lts.returns.v1", "limit": 100, "rows": []}
            raise AssertionError(f"unexpected URL {url}")

        with mock.patch.object(db_mod, "http_get_json", side_effect=fake_fast_get):
            r_fast = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 51, "method": "tools/call", "params": {"name": "lts_refresh_live", "arguments": {}}},
                self.db_path,
                self.team_dir,
            )
            p_fast = json.loads(r_fast["result"]["content"][0]["text"])
            self.assertTrue(p_fast["ok"])
            self.assertEqual(p_fast["live_problems"], 1)
            self.assertEqual(p_fast["solved_marked"], 1)
            self.assertEqual(p_fast["solved_elsewhere"], 1)
            self.assertEqual(p_fast["ledger"]["count"], 42)

        with closing(connect(self.db_path)) as conn:
            self.assertTrue(get_problem(conn, "P.1")["solved"])
            self.assertFalse(get_problem(conn, "P.4")["solved_elsewhere"])  # replaced by new reports
            self.assertTrue(get_problem(conn, "P.2")["solved_elsewhere"])
            self.assertEqual(get_problem(conn, "P.5")["live_agents"], 1)
            meta = dict(conn.execute("SELECT key, value FROM meta").fetchall())
            self.assertIn("last_fast_refresh", meta)
            self.assertEqual(json.loads(meta["ledger_json"])["count"], 42)

        # Partial failure: /api/solved-elsewhere fails with 503 -> closes HTTPError, preserves P.2 solved_elsewhere
        err_fp = io.BytesIO(b"unavailable")
        err_503 = urllib.error.HTTPError("https://lefttosolve.com/api/solved-elsewhere", 503, "Service Unavailable", {}, err_fp)

        def fake_partial_fail(url: str, timeout: float = 20.0):
            if url.endswith("/api/map"):
                return {"live": {}, "solved": []}
            if url.endswith("/api/solved-elsewhere"):
                raise err_503
            if url.endswith("/api/ledger"):
                return {"latest_merge": "2026-12-15T19:00:00Z", "count": 43, "kinds": {"proof": 41, "disproof": 2}}
            raise AssertionError(f"unexpected URL {url}")

        with mock.patch.object(db_mod, "http_get_json", side_effect=fake_partial_fail):
            res_partial = refresh_fast(db_path=self.db_path, force=True)
            self.assertFalse(res_partial["ok"])
            self.assertIn("/api/solved-elsewhere", res_partial["errors"])
            self.assertEqual(res_partial["ledger"]["count"], 43)
            self.assertTrue(err_fp.closed)
        with closing(connect(self.db_path)) as conn:
            self.assertTrue(get_problem(conn, "P.2")["solved_elsewhere"])

    def test_fast_refresh_preserves_last_good_state_on_incomplete_feeds(self):
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [{"id": "P.1", "title": "In progress", "kind": "open"}])

        feeds = {
            "map": {"live": {"P.1": 2}, "solved": []},
            "solved-elsewhere": {"reports": {"P.1": {"url": "https://example.org/paper"}}},
            "ledger": {"count": 1},
        }
        seen = []

        def fetch(url, etag=None, **kwargs):
            endpoint = url.rsplit("/", 1)[-1]
            seen.append((endpoint, etag))
            return feeds[endpoint], '"fixture-v1"', False

        def refresh():
            seen.clear()
            with mock.patch.object(db_mod, "http_get_json_conditional", side_effect=fetch), mock.patch.object(
                db_mod, "http_get_json", side_effect=lambda url: fetch(url)[0]
            ):
                result = refresh_fast(db_path=self.db_path, force=True)
            self.assertCountEqual([endpoint for endpoint, _ in seen], feeds)
            return result

        def persisted():
            with closing(connect(self.db_path)) as conn:
                row = get_problem(conn, "P.1")
                timestamp = conn.execute(
                    "SELECT value FROM meta WHERE key = 'last_live_refresh_ns'"
                ).fetchone()[0]
                cache = [tuple(row) for row in conn.execute(
                    "SELECT cache_key, etag, payload_json, fetched_at FROM live_endpoint_cache "
                    "WHERE cache_key LIKE 'map:%' OR cache_key LIKE 'solved-elsewhere:%' ORDER BY cache_key"
                )]
                return row["live_agents"], row["solved_elsewhere"], timestamp, cache

        self.assertTrue(refresh()["ok"])
        self.assertEqual(persisted()[:2], (2, True))
        last_good = persisted()
        for bad_map, bad_reports in [
            ({}, {"count": 0}),
            ({"live": [], "solved": []}, {"reports": []}),
            ({"live": {}, "solved": None}, None),
        ]:
            with self.subTest(map=bad_map, reports=bad_reports):
                feeds.update({"map": bad_map, "solved-elsewhere": bad_reports})
                result = refresh()
                self.assertEqual(persisted(), last_good)
                self.assertFalse(result["ok"])
                self.assertTrue(result["stale"])
                self.assertEqual(set(result["errors"]), {"/api/map", "/api/solved-elsewhere"})

        # A cache produced by an older client may already contain an incomplete feed.
        with closing(connect(self.db_path)) as conn:
            conn.execute(
                "UPDATE live_endpoint_cache SET payload_json = '{}' WHERE cache_key LIKE 'map:%'"
            )
            conn.commit()
        result = refresh()
        self.assertIn(("map", None), seen)
        self.assertIsNone(result["live_problems"])
        self.assertEqual(persisted()[:2], (2, True))

        feeds.update({"map": {"live": {}, "solved": []}, "solved-elsewhere": {"reports": {}}})
        self.assertTrue(refresh()["ok"])
        self.assertEqual(persisted()[:2], (0, False))

    def test_lts_status_live_ledger_and_sync_fast_refresh(self):
        def fake_status_get(url: str, timeout: float = 10.0):
            if url.endswith("/api/stats"):
                return {"deskOnline": True, "liveAgents": 12}
            if url.endswith("/api/ledger"):
                return {"latest_merge": "2026-12-15T19:30:00Z", "count": 9, "kinds": {"proof": 8, "disproof": 1}}
            raise AssertionError(f"unexpected URL {url}")

        with (
            mock.patch.object(server_mod, "http_get_json", side_effect=fake_status_get),
            mock.patch.object(
                server_mod,
                "check_for_update",
                return_value={"current": __version__, "latest": __version__, "update_available": False},
            ),
        ):
            r_status = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 60, "method": "tools/call", "params": {"name": "lts_status", "arguments": {"live": True}}},
                self.db_path,
                self.team_dir,
            )
            p_status = json.loads(r_status["result"]["content"][0]["text"])
            self.assertEqual(p_status["live_desk"]["liveAgents"], 12)
            self.assertEqual(p_status["live_ledger"]["count"], 9)
            self.assertEqual(p_status["live_ledger"]["latest_merge"], "2026-12-15T19:30:00Z")
            self.assertEqual(p_status["live_ledger"]["kinds"], {"proof": 8, "disproof": 1})
            self.assertNotIn("update", p_status)

        # HTTPError on /api/ledger is closed cleanly without breaking live_desk
        ledger_fp = io.BytesIO(b"bad gateway")
        ledger_err = urllib.error.HTTPError("https://lefttosolve.com/api/ledger", 502, "Bad Gateway", {}, ledger_fp)

        def fake_ledger_err(url: str, timeout: float = 10.0):
            if url.endswith("/api/stats"):
                return {"deskOnline": True, "liveAgents": 3}
            if url.endswith("/api/ledger"):
                raise ledger_err
            raise AssertionError(f"unexpected URL {url}")

        with (
            mock.patch.object(server_mod, "http_get_json", side_effect=fake_ledger_err),
            mock.patch.object(
                server_mod,
                "check_for_update",
                return_value={"current": __version__, "latest": None, "update_available": False, "checked": False},
            ),
        ):
            r_err = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 61, "method": "tools/call", "params": {"name": "lts_status", "arguments": {"live": True}}},
                self.db_path,
                self.team_dir,
            )
            p_err = json.loads(r_err["result"]["content"][0]["text"])
            self.assertEqual(p_err["live_desk"]["liveAgents"], 3)
            self.assertIn("live_ledger_error", p_err)
            self.assertTrue(ledger_fp.closed)

        # sync_corpus(..., include_fast_refresh=True) runs fast refresh cleanly
        def fake_sync_with_fast(url: str, timeout: float = 20.0):
            if url.endswith("/api/stats"):
                return {"deskOnline": True, "liveAgents": 5}
            if "/api/problems?" in url:
                return {"total": 1, "items": [{"id": "S.1", "title": "Synced", "kind": "open"}]}
            if url.endswith("/api/map"):
                return {"live": {"S.1": 2}, "solved": []}
            if url.endswith("/api/solved-elsewhere"):
                return {"count": 0, "reports": {}}
            if url.endswith("/api/ledger"):
                return {"latest_merge": "2026-12-15T19:45:00Z", "count": 1, "kinds": {"proof": 1}}
            raise AssertionError(f"unexpected URL {url}")

        with mock.patch.object(db_mod, "http_get_json", side_effect=fake_sync_with_fast):
            sync_res = sync_corpus(
                db_path=self.db_path,
                max_pages=1,
                include_reviews=False,
                include_fast_refresh=True,
            )
            self.assertIn("fast_refresh", sync_res)
            self.assertTrue(sync_res["fast_refresh"]["ok"])
            self.assertEqual(sync_res["fast_refresh"]["live_problems"], 1)

    def test_wiki_search_and_decl_truncation_validation_and_errors(self):
        seen_urls: list[str] = []
        long_sig = "(n : Nat) : " + ("x" * 400)

        def fake_wiki_get(url: str, timeout: float = 10.0):
            seen_urls.append(url)
            if "/api/search?" in url:
                return {
                    "hits": [
                        {
                            "id": 446704,
                            "name": "PrimeSupportProbe.primes_prime",
                            "kind": "theorem",
                            "status": "proved",
                            "private": False,
                            "problemId": "mo-407205",
                            "file": "proofs/mo-407205.lean",
                            "signature": long_sig,
                            "doc": "Extra field stripped",
                            "url": "https://example.org/ignored",
                            "copies": 3,
                        }
                    ],
                    "hasMore": True,
                }
            if url.endswith("/api/decl/446704"):
                return {
                    "id": 446704,
                    "name": "PrimeSupportProbe.primes_prime",
                    "kind": "theorem",
                    "status": "proved",
                    "private": False,
                    "signature": long_sig,
                    "doc": "Every element of primes is prime.",
                    "file": "proofs/mo-407205.lean",
                    "problemId": "mo-407205",
                    "url": "https://github.com/lefttosolve2/open-math-agents/blob/abc/proofs/mo-407205.lean#L1-L3",
                    "body": "by exact selected_prime hj",
                    "imports": ["Mathlib"],
                }
            raise AssertionError(f"unexpected URL: {url}")

        with mock.patch.object(server_mod, "http_get_json", side_effect=fake_wiki_get):
            r_search = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 70,
                    "method": "tools/call",
                    "params": {"name": "lts_wiki_search", "arguments": {"query": "prime gap", "limit": 99}},
                },
                self.db_path,
                self.team_dir,
                wiki="https://wiki.example.test/",
            )
            p_search = json.loads(r_search["result"]["content"][0]["text"])
            self.assertTrue(p_search["ok"])
            self.assertEqual(p_search["query"], "prime gap")
            self.assertEqual(p_search["count"], 1)
            hit = p_search["hits"][0]
            self.assertEqual(set(hit.keys()), {"id", "name", "kind", "status", "private", "problemId", "file", "signature"})
            self.assertEqual(len(hit["signature"]), 300)
            self.assertTrue(hit["signature"].endswith("..."))
            self.assertEqual(seen_urls[0], "https://wiki.example.test/api/search?q=prime%20gap&limit=30")

            # Lower bound clamping limit=0 -> 1
            dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 71,
                    "method": "tools/call",
                    "params": {"name": "lts_wiki_search", "arguments": {"query": "x", "limit": 0}},
                },
                self.db_path,
                self.team_dir,
            )
            self.assertTrue(seen_urls[1].endswith("limit=1"))

            r_decl = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 72,
                    "method": "tools/call",
                    "params": {"name": "lts_wiki_decl", "arguments": {"decl_id": 446704}},
                },
                self.db_path,
                self.team_dir,
                wiki="https://wiki.example.test/",
            )
            p_decl = json.loads(r_decl["result"]["content"][0]["text"])
            self.assertTrue(p_decl["ok"])
            decl = p_decl["decl"]
            self.assertEqual(
                set(decl.keys()),
                {"id", "name", "kind", "status", "private", "signature", "doc", "file", "problemId", "url"},
            )
            self.assertEqual(decl["signature"], long_sig)
            self.assertNotIn("body", decl)
            self.assertNotIn("imports", decl)
            self.assertEqual(seen_urls[2], "https://wiki.example.test/api/decl/446704")

        # Invalid decl_id values return isError=True
        for bad_decl_args in [{}, {"decl_id": 0}, {"decl_id": -3}, {"decl_id": True}, {"decl_id": "abc"}]:
            r_bad = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 73,
                    "method": "tools/call",
                    "params": {"name": "lts_wiki_decl", "arguments": bad_decl_args},
                },
                self.db_path,
                self.team_dir,
            )
            self.assertTrue(r_bad["result"]["isError"], bad_decl_args)
            self.assertIn("decl_id", r_bad["result"]["content"][0]["text"])

        # HTTPError is closed cleanly and returns {"ok": False, "error": ...}
        for tool_name, tool_args in [
            ("lts_wiki_search", {"query": "prime"}),
            ("lts_wiki_decl", {"decl_id": 999999}),
        ]:
            fp = io.BytesIO(b"not found")
            err = urllib.error.HTTPError("https://wiki.lefttosolve.com/api", 404, "Not Found", {}, fp)
            with mock.patch.object(server_mod, "http_get_json", side_effect=err):
                r_err = dispatch_rpc(
                    {"jsonrpc": "2.0", "id": 74, "method": "tools/call", "params": {"name": tool_name, "arguments": tool_args}},
                    self.db_path,
                    self.team_dir,
                )
            p_err = json.loads(r_err["result"]["content"][0]["text"])
            self.assertFalse(p_err["ok"])
            self.assertIn("404", p_err["error"])
            self.assertTrue(fp.closed)

    def test_wiki_frontier_and_unlocks_with_reuse_and_errors(self):
        seen_urls: list[str] = []
        long_stmt = "forall n : Nat, " + ("y" * 300)

        def fake_wiki_get(url: str, timeout: float = 10.0):
            seen_urls.append(url)
            if "/api/frontier?" in url:
                return {
                    "items": [
                        {
                            "problemId": "oeis-a357735",
                            "title": "OEIS A357735",
                            "openNeeded": 0,
                            "ready": 2,
                            "extraField": "ignored",
                            "leaves": [
                                {
                                    "node": "oeis-a357735.R1.H1",
                                    "name": "OMA.R_oeis_a357735_R1.H1",
                                    "file": "reductions/oeis-a357735.R1.lean",
                                    "declIds": [2607526],
                                    "statement": long_stmt,
                                    "sameStatement": [1, 2, 3],
                                }
                            ],
                        }
                    ]
                }
            if "/api/unlocks?" in url:
                is_ready = "state=ready" in url
                return {
                    "items": [
                        {
                            "problemId": "oeis-a165659" if is_ready else "ABC.abc",
                            "title": "Ready target" if is_ready else "ABC conjecture",
                            "node": "oeis-a165659.R1.H2" if is_ready else "ABC.abc.R1.H2",
                            "nodeDeclId": 1022847 if is_ready else 828795,
                            "reduction": {"id": "oeis-a165659.R1" if is_ready else "ABC.abc.R1", "declId": 1022848},
                            "proof": {"url": "https://github.com/lefttosolve2/open-math-agents/pull/285138"} if is_ready else None,
                            "nodeStatement": long_stmt,
                        }
                    ]
                }
            if "/api/reuse?" in url:
                return {
                    "candidates": [
                        {
                            "problemId": "BealConjecture.beal_conjecture",
                            "openId": 834242,
                            "openName": "OMA.open",
                            "openFile": "reductions/Beal.lean",
                            "solvedId": 834187,
                            "solvedName": "OMA.solved",
                            "proofFile": "proofs/Beal.lean",
                            "statement": "long ignored statement",
                        }
                    ]
                }
            raise AssertionError(f"unexpected URL: {url}")

        with mock.patch.object(server_mod, "http_get_json", side_effect=fake_wiki_get):
            r_front = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 80,
                    "method": "tools/call",
                    "params": {"name": "lts_wiki_frontier", "arguments": {"limit": 50}},
                },
                self.db_path,
                self.team_dir,
            )
            p_front = json.loads(r_front["result"]["content"][0]["text"])
            self.assertTrue(p_front["ok"])
            self.assertEqual(p_front["count"], 1)
            item = p_front["items"][0]
            self.assertEqual(set(item.keys()), {"problemId", "title", "openNeeded", "ready", "leaves"})
            leaf = item["leaves"][0]
            self.assertEqual(set(leaf.keys()), {"node", "name", "file", "declIds", "statement"})
            self.assertEqual(len(leaf["statement"]), 250)
            self.assertTrue(leaf["statement"].endswith("..."))
            self.assertTrue(seen_urls[0].endswith("/api/frontier?limit=25"))

            # unlocks with state="ready" and include_reuse=True
            r_un_ready = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 81,
                    "method": "tools/call",
                    "params": {"name": "lts_wiki_unlocks", "arguments": {"state": "ready", "limit": 5, "include_reuse": True}},
                },
                self.db_path,
                self.team_dir,
            )
            p_un_ready = json.loads(r_un_ready["result"]["content"][0]["text"])
            self.assertTrue(p_un_ready["ok"])
            self.assertEqual(p_un_ready["count"], 1)
            u_item = p_un_ready["items"][0]
            self.assertEqual(u_item["reduction"], "oeis-a165659.R1")
            self.assertEqual(u_item["proof"], "https://github.com/lefttosolve2/open-math-agents/pull/285138")
            self.assertEqual(len(u_item["nodeStatement"]), 250)
            self.assertTrue(u_item["nodeStatement"].endswith("..."))
            self.assertEqual(
                p_un_ready["reuse_candidates"],
                [
                    {
                        "problemId": "BealConjecture.beal_conjecture",
                        "openId": 834242,
                        "openName": "OMA.open",
                        "openFile": "reductions/Beal.lean",
                        "solvedId": 834187,
                        "solvedName": "OMA.solved",
                        "proofFile": "proofs/Beal.lean",
                    }
                ],
            )
            self.assertTrue(seen_urls[1].endswith("/api/unlocks?state=ready&limit=5"))
            self.assertTrue(seen_urls[2].endswith("/api/reuse?limit=5"))

            # unlocks with state="" omits state query parameter and proof=None
            r_un_all = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 82,
                    "method": "tools/call",
                    "params": {"name": "lts_wiki_unlocks", "arguments": {"state": "", "limit": 99}},
                },
                self.db_path,
                self.team_dir,
            )
            p_un_all = json.loads(r_un_all["result"]["content"][0]["text"])
            self.assertTrue(p_un_all["ok"])
            self.assertIsNone(p_un_all["items"][0]["proof"])
            self.assertNotIn("reuse_candidates", p_un_all)
            self.assertTrue(seen_urls[3].endswith("/api/unlocks?limit=25"))

        # Invalid state returns isError=True
        r_bad_state = dispatch_rpc(
            {
                "jsonrpc": "2.0",
                "id": 83,
                "method": "tools/call",
                "params": {"name": "lts_wiki_unlocks", "arguments": {"state": "closed"}},
            },
            self.db_path,
            self.team_dir,
        )
        self.assertTrue(r_bad_state["result"]["isError"])
        self.assertIn("state", r_bad_state["result"]["content"][0]["text"])

        # Best-effort /api/reuse failure keeps unlocks ok=True and closes HTTPError
        reuse_fp = io.BytesIO(b"reuse down")
        reuse_err = urllib.error.HTTPError("https://wiki.lefttosolve.com/api/reuse", 503, "Service Unavailable", {}, reuse_fp)

        def fake_reuse_fail(url: str, timeout: float = 10.0):
            if "/api/unlocks?" in url:
                return {"items": []}
            if "/api/reuse?" in url:
                raise reuse_err
            raise AssertionError(f"unexpected URL: {url}")

        with mock.patch.object(server_mod, "http_get_json", side_effect=fake_reuse_fail):
            r_best = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 84,
                    "method": "tools/call",
                    "params": {"name": "lts_wiki_unlocks", "arguments": {"include_reuse": True}},
                },
                self.db_path,
                self.team_dir,
            )
            p_best = json.loads(r_best["result"]["content"][0]["text"])
            self.assertTrue(p_best["ok"])
            self.assertEqual(p_best["reuse_candidates"], [])
            self.assertIn("503", p_best["reuse_error"])
            self.assertTrue(reuse_fp.closed)

        # Primary HTTP error on frontier / unlocks closes HTTPError cleanly
        for tool_name in ("lts_wiki_frontier", "lts_wiki_unlocks"):
            fp = io.BytesIO(b"bad gateway")
            err = urllib.error.HTTPError("https://wiki.lefttosolve.com/api", 502, "Bad Gateway", {}, fp)
            with mock.patch.object(server_mod, "http_get_json", side_effect=err):
                r_err = dispatch_rpc(
                    {"jsonrpc": "2.0", "id": 85, "method": "tools/call", "params": {"name": tool_name, "arguments": {}}},
                    self.db_path,
                    self.team_dir,
                )
            p_err = json.loads(r_err["result"]["content"][0]["text"])
            self.assertFalse(p_err["ok"])
            self.assertIn("502", p_err["error"])
            self.assertTrue(fp.closed)

    def test_query_review_candidates_filtering_ordering_and_clamping(self):
        items = [
            {"id": "P.open", "title": "Unsolved", "source": "Erdos", "kind": "open", "difficulty": 99, "solved": False},
            {"id": "P.confirmed", "title": "Confirmed", "source": "Erdos", "kind": "open", "difficulty": 95, "solved": True},
            {"id": "P.flagged", "title": "Flagged", "source": "Erdos", "kind": "open", "difficulty": 90, "solved": True},
            {"id": "P.known", "title": "Known", "source": "Erdos", "kind": "open", "difficulty": 85, "solved": True},
            {"id": "P.elsewhere", "title": "Elsewhere", "source": "Erdos", "kind": "open", "difficulty": 80, "solved": True},
            {"id": "P.low", "title": "Low diff", "source": "Erdos", "kind": "open", "difficulty": 10, "solved": True},
            {"id": "P.high_b", "title": "High B", "source": "Erdos_100%", "kind": "open", "difficulty": 70, "solved": True},
            {"id": "P.high_a", "title": "High A", "source": "Erdos", "kind": "open", "difficulty": 70, "solved": True},
            {"id": "P.null", "title": "Null diff", "source": "OEIS", "kind": "open", "difficulty": None, "solved": True},
        ]
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, items)
            apply_review_maps(
                conn,
                {"flagged": {"P.flagged": {"reason": "bad"}}, "confirmed": {"P.confirmed": {}}},
                {"known": {"P.known": {"why": "lit"}}},
            )
            apply_solved_elsewhere(conn, {"reports": {"P.elsewhere": {"url": "https://arxiv.org/abs/1234.5678"}}})

            # Highest difficulty first, tie-broken by id ASC, NULL difficulty last
            cands = query_review_candidates(conn, limit=10)
            self.assertEqual([c["id"] for c in cands], ["P.high_a", "P.high_b", "P.low", "P.null"])

            # Escaped LIKE source filter
            pct = query_review_candidates(conn, source="100%", limit=10)
            self.assertEqual([c["id"] for c in pct], ["P.high_b"])

            # Clamping: limit < 1 -> 1; limit > 20 -> 20
            self.assertEqual([c["id"] for c in query_review_candidates(conn, limit=0)], ["P.high_a"])
            many = [{"id": f"M.{i:02d}", "title": f"M{i}", "source": "Bulk", "kind": "open", "difficulty": i, "solved": True} for i in range(25)]
            upsert_problems(conn, many)
            clamped = query_review_candidates(conn, source="Bulk", limit=99)
            self.assertEqual(len(clamped), 20)
            self.assertEqual(clamped[0]["id"], "M.24")

    def test_review_next_continues_after_interrupted_live_body(self):
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [
                {"id": pid, "title": pid, "kind": "open", "solved": True}
                for pid in ("R.1", "R.2", "R.3")
            ])

        for error in (http.client.IncompleteRead(b"partial", 8), EOFError(), zlib.error()):
            responses = [
                {"id": "R.1", "ref": "first"},
                error,
                {"id": "R.3", "ref": "last"},
            ]
            with self.subTest(error=type(error).__name__), mock.patch.object(
                server_mod, "http_get_json", side_effect=responses
            ) as fetch:
                result = server_mod.handle_tool("lts_review_next", {}, db_path=self.db_path)
                self.assertEqual(fetch.call_count, 3)
                first, middle, last = result["items"]
                self.assertEqual(first["source_ref"], "first")
                self.assertEqual(middle["id"], "R.2")
                self.assertEqual(middle["live_error"], "incomplete or invalid response body")
                self.assertNotIn("source_ref", middle)
                self.assertEqual(last["source_ref"], "last")

    def test_lts_review_next_requires_matching_live_id(self):
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [
                {"id": pid, "title": pid, "kind": "open", "solved": True}
                for pid in ("R.1", "R.2", "R.3")
            ])

        responses = [
            {"id": "R.2", "proofFile": "proofs/R2.lean"},
            {"ref": "unidentified"},
            {"id": "R.3", "proofFile": "proofs/R3.lean"},
        ]
        with mock.patch.object(server_mod, "http_get_json", side_effect=responses):
            result = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "lts_review_next", "arguments": {}}},
                self.db_path,
                self.team_dir,
            )
        items = json.loads(result["result"]["content"][0]["text"])["items"]
        self.assertEqual([item["id"] for item in items], ["R.1", "R.2", "R.3"])
        for item in items[:2]:
            with self.subTest(problem=item["id"]):
                self.assertEqual(item.get("live_error"), "unexpected live problem response")
                for key in ("source_ref", "lean", "statement", "module", "proofFile", "solution"):
                    self.assertNotIn(key, item)
        self.assertNotIn("live_error", items[2])
        self.assertEqual(items[2]["proofFile"], "proofs/R3.lean")

    def test_lts_review_next_live_enrichment_empty_hint_and_errors(self):
        # Empty DB returns count=0, hint, review_form_url, and checklist without HTTP calls
        with mock.patch.object(server_mod, "http_get_json", side_effect=AssertionError("no HTTP on empty")):
            r_empty = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 90, "method": "tools/call", "params": {"name": "lts_review_next", "arguments": {}}},
                self.db_path,
                self.team_dir,
            )
        p_empty = json.loads(r_empty["result"]["content"][0]["text"])
        self.assertEqual(p_empty["count"], 0)
        self.assertEqual(p_empty["items"], [])
        self.assertIn("hint", p_empty)
        self.assertEqual(
            p_empty["review_form_url"],
            f"https://github.com/{db_mod.DEFAULT_REPO}/issues/new?template=review-report.yml",
        )
        self.assertEqual(
            p_empty["checklist"],
            [
                "Compare original source_ref against Lean declaration",
                "Check quantifier order, domains, endpoints, signs, and logical polarity",
                "Check for empty-domain or vacuous-assumption bugs",
                "Check literature to verify result was not already known",
            ],
        )

        # Populate 4 solved candidates; limit=5 enriches only up to 3 candidates
        with closing(connect(self.db_path)) as conn:
            upsert_problems(
                conn,
                [
                    {"id": "R.1", "title": "One", "source": "Erdos", "kind": "open", "difficulty": 90, "solved": True},
                    {"id": "R.2", "title": "Two", "source": "Erdos", "kind": "open", "difficulty": 80, "solved": True},
                    {"id": "R.3", "title": "Three", "source": "Erdos", "kind": "open", "difficulty": 70, "solved": True},
                    {"id": "R.4", "title": "Four", "source": "Erdos", "kind": "open", "difficulty": 60, "solved": True},
                ],
            )

        long_stmt = "Prove that " + ("z" * 600)
        seen_urls: list[str] = []
        err_fp = io.BytesIO(b"not found")
        err_404 = urllib.error.HTTPError("https://lefttosolve.com/api/problems/R.2", 404, "Not Found", {}, err_fp)

        def fake_live_get(url: str, timeout: float = 10.0):
            seen_urls.append(url)
            if url.endswith("/api/problems/R.1"):
                return {
                    "id": "R.1",
                    "ref": "https://arxiv.org/abs/2401.00001",
                    "lean": "theorem OMA.solution : True := trivial",
                    "statement": long_stmt,
                    "module": "OMA.R1",
                    "proofFile": "proofs/R1.lean",
                    "solution": {"handle": "alice"},
                }
            if url.endswith("/api/problems/R.2"):
                raise err_404
            if url.endswith("/api/problems/R.3"):
                return {
                    "id": "R.3",
                    "ref": "https://oeis.org/A000001",
                    "lean": "theorem OMA.solution : 1 = 1 := rfl",
                    "statement": "Short statement",
                    "module": "OMA.R3",
                    "proofFile": "proofs/R3.lean",
                    "solution": {"handle": "bob"},
                }
            raise AssertionError(f"unexpected URL {url}")

        with mock.patch.object(server_mod, "http_get_json", side_effect=fake_live_get):
            r_live = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 91, "method": "tools/call", "params": {"name": "lts_review_next", "arguments": {"limit": 5, "include_live": True}}},
                self.db_path,
                self.team_dir,
                site="https://site.test/",
                repo="org/repo",
            )
        p_live = json.loads(r_live["result"]["content"][0]["text"])
        self.assertEqual(p_live["count"], 4)
        self.assertNotIn("hint", p_live)
        self.assertEqual(p_live["review_form_url"], "https://github.com/org/repo/issues/new?template=review-report.yml")
        self.assertEqual(len(seen_urls), 3)  # capped at 3 live lookups even when limit=5 returns 4 items
        self.assertTrue(err_fp.closed)

        first = p_live["items"][0]
        self.assertEqual(first["source_ref"], "https://arxiv.org/abs/2401.00001")
        self.assertEqual(first["lean"], "theorem OMA.solution : True := trivial")
        self.assertEqual(len(first["statement"]), 500)
        self.assertTrue(first["statement"].endswith("..."))
        self.assertEqual(first["module"], "OMA.R1")
        self.assertEqual(first["proofFile"], "proofs/R1.lean")
        self.assertEqual(first["solution"], {"handle": "alice"})

        second = p_live["items"][1]
        self.assertIn("404", second["live_error"])
        third = p_live["items"][2]
        self.assertEqual(third["statement"], "Short statement")
        fourth = p_live["items"][3]
        self.assertNotIn("source_ref", fourth)

        # include_live=False skips HTTP entirely; non-matching source returns count=0 + hint
        with mock.patch.object(server_mod, "http_get_json", side_effect=AssertionError("no HTTP")):
            r_nive = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 92, "method": "tools/call", "params": {"name": "lts_review_next", "arguments": {"source": "NonExistent", "include_live": False}}},
                self.db_path,
                self.team_dir,
            )
            p_none = json.loads(r_nive["result"]["content"][0]["text"])
            self.assertEqual(p_none["count"], 0)
            self.assertIn("hint", p_none)

    def test_role_modes_resolve_enforcement_and_cli(self):
        # full / "" / None return all TOOLS including lts_review_next
        all_names = [t["name"] for t in TOOLS]
        self.assertIn("lts_review_next", all_names)
        for full_val in ("full", "", None):
            resolved = resolve_role_tools(full_val)
            self.assertEqual([t["name"] for t in resolved], all_names)

        # Single roles = legacy set unioned with core (STEP 0 never gated)
        for role_name, expected_set in ROLE_TOOLS.items():
            resolved_names = {t["name"] for t in resolve_role_tools(role_name)}
            self.assertEqual(resolved_names, expected_set | CORE_TOOLS, role_name)

        # Composable roles (comma-separated, whitespace, case-insensitive)
        composed = {t["name"] for t in resolve_role_tools("ops, reviewer")}
        self.assertEqual(composed, ROLE_TOOLS["ops"] | ROLE_TOOLS["reviewer"] | CORE_TOOLS)
        composed2 = {t["name"] for t in resolve_role_tools("SOLVER,team")}
        self.assertEqual(composed2, ROLE_TOOLS["solver"] | ROLE_TOOLS["team"] | CORE_TOOLS)

        # Invalid roles raise ValueError
        for bad_role in ("unknown", "solver,bogus", ",", " , "):
            with self.assertRaises(ValueError):
                resolve_role_tools(bad_role)

        # tools/list + tools/call enforcement via dispatch_rpc & process_line
        listed = dispatch_rpc({"jsonrpc": "2.0", "id": 100, "method": "tools/list"}, self.db_path, self.team_dir, role="reviewer")
        listed_names = {t["name"] for t in listed["result"]["tools"]}
        self.assertEqual(listed_names, ROLE_TOOLS["reviewer"] | CORE_TOOLS)

        # Allowed tool succeeds under role="reviewer"
        ok_call = process_line(
            json.dumps({"jsonrpc": "2.0", "id": 101, "method": "tools/call", "params": {"name": "lts_status", "arguments": {"live": False}}}),
            self.db_path,
            self.team_dir,
            role="reviewer",
        )
        self.assertNotIn("isError", ok_call["result"])
        self.assertEqual(json.loads(ok_call["result"]["content"][0]["text"])["indexed_problems"], 0)

        # Disallowed tool returns isError=True with actionable message
        blocked_call = dispatch_rpc(
            {"jsonrpc": "2.0", "id": 102, "method": "tools/call", "params": {"name": "lts_sync", "arguments": {}}},
            self.db_path,
            self.team_dir,
            role="reviewer",
        )
        self.assertTrue(blocked_call["result"]["isError"])
        self.assertEqual(
            blocked_call["result"]["content"][0]["text"],
            "tool lts_sync is not enabled; load its pack with lts_load_pack or call it via lts_tools",
        )

        # CLI --role and LTS_ROLE env var in real stdio subprocess
        repo_root = str(Path(__file__).resolve().parents[1])
        src_path = str(Path(__file__).resolve().parents[1] / "src")
        rpc_input = (
            json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/list"}) + "\n"
            + json.dumps({"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {"name": "lts_team_status", "arguments": {"problem_id": "X"}}}) + "\n"
        )
        proc_cli = subprocess.run(
            [sys.executable, "-m", "lts_mcp.server", "--role", "ops"],
            cwd=repo_root,
            env={"PYTHONPATH": src_path},
            input=rpc_input,
            capture_output=True,
            text=True,
            timeout=10,
        )
        self.assertEqual(proc_cli.returncode, 0, proc_cli.stderr)
        lines_cli = [json.loads(line) for line in proc_cli.stdout.strip().splitlines()]
        self.assertEqual({t["name"] for t in lines_cli[0]["result"]["tools"]}, ROLE_TOOLS["ops"] | CORE_TOOLS)
        self.assertTrue(lines_cli[1]["result"]["isError"])
        self.assertIn("not enabled; load its pack", lines_cli[1]["result"]["content"][0]["text"])

        proc_env = subprocess.run(
            [sys.executable, "-m", "lts_mcp.server"],
            cwd=repo_root,
            env={"PYTHONPATH": src_path, "LTS_ROLE": "solver,team"},
            input=json.dumps({"jsonrpc": "2.0", "id": 3, "method": "tools/list"}) + "\n",
            capture_output=True,
            text=True,
            timeout=10,
        )
        self.assertEqual(proc_env.returncode, 0, proc_env.stderr)
        env_tools = {t["name"] for t in json.loads(proc_env.stdout.strip())["result"]["tools"]}
        self.assertEqual(env_tools, ROLE_TOOLS["solver"] | ROLE_TOOLS["team"] | CORE_TOOLS)

        proc_bad = subprocess.run(
            [sys.executable, "-m", "lts_mcp.server", "--role", "notarole"],
            cwd=repo_root,
            env={"PYTHONPATH": src_path},
            input="",
            capture_output=True,
            text=True,
            timeout=10,
        )
        self.assertNotEqual(proc_bad.returncode, 0)
        self.assertIn("unknown role", proc_bad.stderr)

    def test_autoresearch_proof_ratchet(self):
        create_or_merge_plan(
            "Erdos.Ratchet",
            "ratchet search",
            lemmas=[{"name": "aux_bound", "statement": "(n : ℕ) : n ≤ n + 1"}],
            author="lead",
            team_dir=self.team_dir,
        )
        claim = claim_lemma("Erdos.Ratchet", "aux_bound", "agent-1", lease_seconds=60, team_dir=self.team_dir)
        self.assertTrue(claim["ok"])

        # Another agent cannot ratchet while agent-1 holds active lease
        blocked = record_ratchet(
            "Erdos.Ratchet",
            "aux_bound",
            "agent-2",
            "steal attempt",
            sorry_count=1,
            team_dir=self.team_dir,
        )
        self.assertFalse(blocked["ok"])
        self.assertIn("claimed by agent-1", blocked["error"])

        # 1. First attempt (sorry_count=3) -> keep
        r1 = record_ratchet(
            "Erdos.Ratchet",
            "aux_bound",
            "agent-1",
            "split into three cases",
            sorry_count=3,
            prooflen_bytes=250,
            team_dir=self.team_dir,
        )
        self.assertTrue(r1["ok"])
        self.assertEqual(r1["decision"], "keep")
        self.assertFalse(r1["promoted_to_proved"])
        self.assertEqual(r1["attempts"], 1)
        self.assertEqual(r1["best_ratchet"]["sorry_count"], 3)
        self.assertEqual(r1["best_ratchet"]["prooflen_bytes"], 250)

        # 2. Regression (sorry_count=4) -> discard, best_ratchet stays at 3
        r2 = record_ratchet(
            "Erdos.Ratchet",
            "aux_bound",
            "agent-1",
            "bad induction hypothesis",
            sorry_count=4,
            prooflen_bytes=100,
            team_dir=self.team_dir,
        )
        self.assertTrue(r2["ok"])
        self.assertEqual(r2["decision"], "discard")
        self.assertFalse(r2["promoted_to_proved"])
        self.assertEqual(r2["attempts"], 2)
        self.assertEqual(r2["best_ratchet"]["sorry_count"], 3)
        self.assertEqual(r2["best_ratchet"]["prooflen_bytes"], 250)

        # 3. Improvement (sorry_count=1, 200B) -> keep
        r3 = record_ratchet(
            "Erdos.Ratchet",
            "aux_bound",
            "agent-1",
            "omega closes two branches",
            sorry_count=1,
            prooflen_bytes=200,
            team_dir=self.team_dir,
        )
        self.assertTrue(r3["ok"])
        self.assertEqual(r3["decision"], "keep")
        self.assertFalse(r3["promoted_to_proved"])
        self.assertEqual(r3["attempts"], 3)
        self.assertEqual(r3["best_ratchet"]["sorry_count"], 1)
        self.assertEqual(r3["best_ratchet"]["prooflen_bytes"], 200)

        # 4. Equal sorry_count=1 but shorter (120B) -> keep
        r4 = record_ratchet(
            "Erdos.Ratchet",
            "aux_bound",
            "agent-1",
            "golf branch with simp",
            sorry_count=1,
            prooflen_bytes=120,
            team_dir=self.team_dir,
        )
        self.assertTrue(r4["ok"])
        self.assertEqual(r4["decision"], "keep")
        self.assertFalse(r4["promoted_to_proved"])
        self.assertEqual(r4["attempts"], 4)
        self.assertEqual(r4["best_ratchet"]["sorry_count"], 1)
        self.assertEqual(r4["best_ratchet"]["prooflen_bytes"], 120)

        # Markdown rendering shows compact ratchet suffix
        md = render_markdown(load_plan("Erdos.Ratchet", self.team_dir))
        self.assertIn("[ratchet: 1 sorry, 120B]", md)

        # 5. sorry_count=0 with forbidden native_decide -> discard with lint_errors
        r5 = record_ratchet(
            "Erdos.Ratchet",
            "aux_bound",
            "agent-1",
            "try native_decide shortcut",
            sorry_count=0,
            lean_code="lemma aux_bound (n : ℕ) : n ≤ n + 1 := by native_decide",
            team_dir=self.team_dir,
        )
        self.assertTrue(r5["ok"])
        self.assertEqual(r5["decision"], "discard")
        self.assertFalse(r5["promoted_to_proved"])
        self.assertIn("lint_errors", r5)
        self.assertTrue(any("native_decide" in e for e in r5["lint_errors"]))
        self.assertEqual(r5["best_ratchet"]["sorry_count"], 1)
        self.assertEqual(r5["attempts"], 5)
        plan_mid = load_plan("Erdos.Ratchet", self.team_dir)
        self.assertNotEqual(plan_mid["lemmas"][0]["status"], "proved")
        self.assertIn("lint_errors", plan_mid["lemmas"][0]["ratchet_log"][-1])

        # 6. sorry_count=0 with clean Lean proof via MCP tool -> keep + promoted_to_proved=True + exported
        clean_code = "lemma aux_bound (n : ℕ) : n ≤ n + 1 := Nat.le_succ n"
        rpc = dispatch_rpc(
            {
                "jsonrpc": "2.0",
                "id": 120,
                "method": "tools/call",
                "params": {
                    "name": "lts_team_ratchet",
                    "arguments": {
                        "problem_id": "Erdos.Ratchet",
                        "lemma_name": "aux_bound",
                        "author": "agent-1",
                        "hypothesis": "direct Nat.le_succ",
                        "sorry_count": 0,
                        "lean_code": clean_code,
                    },
                },
            },
            self.db_path,
            self.team_dir,
        )
        r6 = json.loads(rpc["result"]["content"][0]["text"])
        self.assertTrue(r6["ok"])
        self.assertEqual(r6["decision"], "keep")
        self.assertTrue(r6["promoted_to_proved"])
        self.assertEqual(r6["attempts"], 6)
        self.assertEqual(r6["best_ratchet"]["sorry_count"], 0)
        self.assertEqual(r6["best_ratchet"]["prooflen_bytes"], len(clean_code.encode("utf-8")))

        plan_done = load_plan("Erdos.Ratchet", self.team_dir)
        lemma = plan_done["lemmas"][0]
        self.assertEqual(lemma["status"], "proved")
        self.assertEqual(lemma["proved_by"], "agent-1")
        self.assertIsNone(lemma["claimed_by"])
        self.assertEqual(lemma["lease_until"], 0)
        self.assertEqual(lemma["lean_code"], clean_code)

        exp = export_lts_board("Erdos.Ratchet", team_dir=self.team_dir)
        self.assertEqual(exp["progress"], "0/1 lemmas proved")
        self.assertEqual(exp["lts_done_posts"], [])
        self.assertEqual(exp["draft_proofs"][0]["lean_code"], clean_code)
        self.assertEqual(exp["draft_proofs"][0]["author"], "agent-1")

    def test_lts_status_sanitizes_solved_array_and_update_notice(self):
        giant_stats = {
            "deskOnline": True,
            "catalog": 60500,
            "total": 60500,
            "liveAgents": 7,
            "liveProblems": 3,
            "top": [{"id": f"Top.{i}", "agents": i + 1} for i in range(15)],
            "solved": [f"Solved.{i}" for i in range(500)],
            "extra_bloat": "should be stripped",
        }

        def fake_get(url: str, timeout: float = 10.0):
            if url.endswith("/api/stats"):
                return giant_stats
            if url.endswith("/api/ledger"):
                return {"count": 10}
            raise AssertionError(f"unexpected URL {url}")

        with (
            mock.patch.object(server_mod, "http_get_json", side_effect=fake_get),
            mock.patch.object(
                server_mod,
                "check_for_update",
                return_value={"current": __version__, "latest": __version__, "update_available": False},
            ),
        ):
            r_no_upd = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 130, "method": "tools/call", "params": {"name": "lts_status", "arguments": {"live": True}}},
                self.db_path,
                self.team_dir,
            )
        p_no_upd = json.loads(r_no_upd["result"]["content"][0]["text"])
        desk = p_no_upd["live_desk"]
        self.assertNotIn("solved", desk)
        self.assertNotIn("extra_bloat", desk)
        self.assertEqual(desk["solved_count"], 500)
        self.assertEqual(len(desk["top"]), 10)
        self.assertEqual(desk["catalog"], 60500)
        self.assertEqual(desk["liveProblems"], 3)
        self.assertNotIn("update", p_no_upd)

        with (
            mock.patch.object(server_mod, "http_get_json", side_effect=fake_get),
            mock.patch.object(
                server_mod,
                "check_for_update",
                return_value={
                    "current": __version__,
                    "latest": "v9.9.9",
                    "update_available": True,
                    "upgrade_cmd": "pip install --upgrade lts-mcp",
                    "checked_at": 1700000000,
                },
            ),
        ):
            r_upd = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 131, "method": "tools/call", "params": {"name": "lts_status", "arguments": {"live": True}}},
                self.db_path,
                self.team_dir,
            )
        p_upd = json.loads(r_upd["result"]["content"][0]["text"])
        self.assertIn("update", p_upd)
        self.assertTrue(p_upd["update"]["update_available"])
        self.assertEqual(p_upd["update"]["latest"], "v9.9.9")

    def test_lts_find_problems_has_more_and_schema(self):
        tools_by_name = {t["name"]: t for t in TOOLS}
        kind_schema = tools_by_name["lts_find_problems"]["inputSchema"]["properties"]["kind"]
        self.assertEqual(kind_schema["enum"], ["open", "known", "unformalized", "all"])

        items = [
            {"id": f"Open.{i}", "title": f"Prime gap bound {i}", "kind": "open", "difficulty": i * 5}
            for i in range(1, 6)
        ] + [
            {"id": "Other.1", "title": "Graph coloring lemma", "kind": "open", "difficulty": 10},
        ]
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, items)

        r_more = dispatch_rpc(
            {"jsonrpc": "2.0", "id": 132, "method": "tools/call", "params": {"name": "lts_find_problems", "arguments": {"limit": 3}}},
            self.db_path,
            self.team_dir,
        )
        p_more = json.loads(r_more["result"]["content"][0]["text"])
        self.assertEqual(p_more["count"], 3)
        self.assertEqual(p_more["total_matched"], 6)
        self.assertTrue(p_more["has_more"])

        r_exact = dispatch_rpc(
            {"jsonrpc": "2.0", "id": 133, "method": "tools/call", "params": {"name": "lts_find_problems", "arguments": {"limit": 6}}},
            self.db_path,
            self.team_dir,
        )
        p_exact = json.loads(r_exact["result"]["content"][0]["text"])
        self.assertEqual(p_exact["count"], 6)
        self.assertEqual(p_exact["total_matched"], 6)
        self.assertFalse(p_exact["has_more"])

        r_fts = dispatch_rpc(
            {
                "jsonrpc": "2.0",
                "id": 134,
                "method": "tools/call",
                "params": {"name": "lts_find_problems", "arguments": {"query": "Prime gap", "limit": 2}},
            },
            self.db_path,
            self.team_dir,
        )
        p_fts = json.loads(r_fts["result"]["content"][0]["text"])
        self.assertEqual(p_fts["count"], 2)
        self.assertEqual(p_fts["total_matched"], 5)
        self.assertTrue(p_fts["has_more"])

    def test_lts_find_problems_follows_cursor_across_ties_and_unscored_rows(self):
        inputs = [("Open.D", None), ("Open.C", None), ("Open.B", 1), ("Open.A", 1), ("Open.E", 3)]
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [
                {"id": pid, "kind": "open", "difficulty": difficulty, "title": f"Prime gap {pid}",
                 "excerpt": "Prime gap ≠ zero"}
                for pid, difficulty in inputs
            ] + [{"id": "Open.Unrelated", "kind": "open", "title": "Graph coloring", "difficulty": 1}])

        def search(**arguments):
            reply = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 1, "method": "tools/call",
                 "params": {"name": "lts_find_problems", "arguments": arguments}},
                self.db_path, self.team_dir,
            )["result"]
            self.assertFalse(reply.get("isError", False), reply)
            return json.loads(reply["content"][0]["text"])

        for query in ("Prime gap", "≠"):
            with self.subTest(query=query):
                first = search(query=query, limit=1)
                self.assertEqual([item["id"] for item in first["items"]], ["Open.A"])
                self.assertIn("excerpt", first["items"][0])
                self.assertTrue(first["has_more"])
                second = search(query=query, cursor=first["next_cursor"], limit=3, compact=True)
                self.assertEqual([item["id"] for item in second["items"]], ["Open.B", "Open.E", "Open.C"])
                self.assertNotIn("excerpt", second["items"][0])
                self.assertIn("difficulty", second["items"][0])
                self.assertTrue(second["has_more"])
                final = search(query=query, cursor=second["next_cursor"], limit=3)
                self.assertEqual([item["id"] for item in final["items"]], ["Open.D"])
                self.assertFalse(final["has_more"])
                self.assertNotIn("next_cursor", final)
                self.assertEqual([page["total_matched"] for page in (first, second, final)], [5, 5, 5])
                self.assertTrue(final["untrusted_content"])

    def test_lts_find_problems_rejects_wrong_cursor_and_survives_deleted_anchor(self):
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [
                {"id": "Open.A", "kind": "open", "title": "Prime gap", "difficulty": 1},
                {"id": "Open.B", "kind": "open", "title": "Prime gap", "difficulty": 2},
            ])

        def call(**arguments):
            return dispatch_rpc(
                {"jsonrpc": "2.0", "id": 1, "method": "tools/call",
                 "params": {"name": "lts_find_problems", "arguments": arguments}},
                self.db_path, self.team_dir,
            )["result"]

        first = json.loads(call(limit=1)["content"][0]["text"])
        cursor = first["next_cursor"]
        wrong = call(cursor=cursor, source="changed filter")
        self.assertTrue(wrong["isError"])
        self.assertIn("does not match", wrong["content"][0]["text"])
        for invalid in ("not base64!", "e30=", "A" * 8193, 4):
            with self.subTest(cursor_type=type(invalid).__name__):
                self.assertTrue(call(cursor=invalid)["isError"])

        with closing(connect(self.db_path)) as conn:
            conn.execute("DELETE FROM problems WHERE id = ?", ("Open.A",))
            conn.commit()
        next_page = json.loads(call(cursor=cursor)["content"][0]["text"])
        self.assertEqual([item["id"] for item in next_page["items"]], ["Open.B"])
        self.assertEqual(next_page["total_matched"], 1)
        self.assertFalse(next_page["has_more"])


    def test_lts_wiki_unlocks_state_all(self):
        tools_by_name = {t["name"]: t for t in TOOLS}
        state_schema = tools_by_name["lts_wiki_unlocks"]["inputSchema"]["properties"]["state"]
        self.assertEqual(state_schema["enum"], ["next", "ready", "all"])

        seen: list[str] = []

        def fake_wiki(url: str, timeout: float = 10.0):
            seen.append(url)
            return {"items": [{"problemId": "Erdos.1", "title": "Sample", "node": "L1", "nodeDeclId": 10}]}

        with mock.patch.object(server_mod, "http_get_json", side_effect=fake_wiki):
            rpc = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 135,
                    "method": "tools/call",
                    "params": {"name": "lts_wiki_unlocks", "arguments": {"state": "all", "limit": 5}},
                },
                self.db_path,
                self.team_dir,
            )
        payload = json.loads(rpc["result"]["content"][0]["text"])
        self.assertTrue(payload["ok"])
        self.assertEqual(payload["state"], "all")
        self.assertEqual(payload["count"], 1)
        self.assertTrue(seen[0].endswith("/api/unlocks?limit=5"))

    def test_lts_team_ratchet_defaults_author_and_hypothesis(self):
        tools_by_name = {t["name"]: t for t in TOOLS}
        ratchet_schema = tools_by_name["lts_team_ratchet"]["inputSchema"]
        self.assertEqual(ratchet_schema["required"], ["problem_id", "lemma_name", "sorry_count"])
        self.assertEqual(ratchet_schema["properties"]["author"]["default"], "anonymous")
        self.assertEqual(ratchet_schema["properties"]["hypothesis"]["default"], "ratchet attempt")

        create_or_merge_plan(
            "Erdos.RatchetDefaults",
            "defaults test",
            lemmas=[{"name": "aux_one", "statement": "(n : ℕ) : n = n"}],
            author="lead",
            team_dir=self.team_dir,
        )
        rpc = dispatch_rpc(
            {
                "jsonrpc": "2.0",
                "id": 136,
                "method": "tools/call",
                "params": {
                    "name": "lts_team_ratchet",
                    "arguments": {
                        "problem_id": "Erdos.RatchetDefaults",
                        "lemma_name": "aux_one",
                        "sorry_count": 2,
                    },
                },
            },
            self.db_path,
            self.team_dir,
        )
        r1 = json.loads(rpc["result"]["content"][0]["text"])
        self.assertTrue(r1["ok"])
        self.assertEqual(r1["decision"], "keep")
        plan = load_plan("Erdos.RatchetDefaults", self.team_dir)
        self.assertEqual(plan["lemmas"][0]["ratchet_log"][0]["author"], "anonymous")
        self.assertEqual(plan["lemmas"][0]["ratchet_log"][0]["hypothesis"], "ratchet attempt")

        r2 = record_ratchet(
            "Erdos.RatchetDefaults",
            "aux_one",
            sorry_count=0,
            lean_code="lemma aux_one (n : ℕ) : n = n := rfl",
            team_dir=self.team_dir,
        )
        self.assertTrue(r2["ok"])
        self.assertTrue(r2["promoted_to_proved"])
        plan_done = load_plan("Erdos.RatchetDefaults", self.team_dir)
        self.assertEqual(plan_done["lemmas"][0]["proved_by"], "anonymous")

    def test_update_check_and_cli_flags(self):
        self.assertEqual(parse_version("0.1.0"), (0, 1, 0))
        self.assertEqual(parse_version("v0.2.1"), (0, 2, 1))
        self.assertEqual(parse_version("v1.2.3-rc1"), (1, 2, 3))
        self.assertEqual(parse_version(""), ())
        self.assertEqual(parse_version("invalid"), ())

        calls: list[str] = []

        def fake_newer(url: str, timeout: float = 5.0):
            calls.append(url)
            return {"tag_name": "v9.9.9"}

        with mock.patch.object(update_mod, "http_get_json", side_effect=fake_newer):
            res_new = check_for_update(db_path=self.db_path, repo="hawktalktech/lts-mcp")
        self.assertTrue(res_new["update_available"])
        self.assertEqual(res_new["current"], __version__)
        self.assertEqual(res_new["latest"], "v9.9.9")
        self.assertEqual(res_new["upgrade_cmd"], "pip install --upgrade lts-mcp")
        self.assertEqual(len(calls), 1)

        # Cached within 24h: does not hit http_get_json again
        with mock.patch.object(update_mod, "http_get_json", side_effect=AssertionError("should use cache")):
            res_cached = check_for_update(db_path=self.db_path, repo="hawktalktech/lts-mcp")
        self.assertEqual(res_cached, res_new)

        # force=True bypasses cache; same tag -> update_available=False
        with mock.patch.object(update_mod, "http_get_json", return_value={"tag_name": f"v{__version__}"}):
            res_same = check_for_update(db_path=self.db_path, repo="hawktalktech/lts-mcp", force=True)
        self.assertFalse(res_same["update_available"])
        self.assertEqual(res_same["latest"], f"v{__version__}")

        # 404 on releases/latest falls back to tags?per_page=1 and closes HTTPError
        rel_fp = io.BytesIO(b"not found")
        rel_404 = urllib.error.HTTPError("https://api.github.com/repos/x/y/releases/latest", 404, "Not Found", {}, rel_fp)

        def fake_tag_fallback(url: str, timeout: float = 5.0):
            if url.endswith("/releases/latest"):
                raise rel_404
            if url.endswith("/tags?per_page=1"):
                return [{"name": "v2.0.0"}]
            raise AssertionError(f"unexpected URL {url}")

        with mock.patch.object(update_mod, "http_get_json", side_effect=fake_tag_fallback):
            res_tag = check_for_update(db_path=self.db_path, repo="hawktalktech/lts-mcp", force=True)
        self.assertTrue(rel_fp.closed)
        self.assertTrue(res_tag["update_available"])
        self.assertEqual(res_tag["latest"], "v2.0.0")

        # Offline / 403 fails silently with checked=False and negative-cache metadata
        err_fp = io.BytesIO(b"rate limited")
        err_403 = urllib.error.HTTPError("https://api.github.com/repos/x/y/releases/latest", 403, "Forbidden", {}, err_fp)
        with mock.patch.object(update_mod, "http_get_json", side_effect=err_403):
            res_err = check_for_update(db_path=self.db_path, repo="hawktalktech/lts-mcp", force=True)
        self.assertTrue(err_fp.closed)
        self.assertEqual(res_err["current"], __version__)
        self.assertIsNone(res_err["latest"])
        self.assertFalse(res_err["update_available"])
        self.assertFalse(res_err["checked"])
        self.assertEqual(res_err["status"], "error")
        self.assertEqual(res_err["upgrade_cmd"], "pip install --upgrade lts-mcp")
        self.assertIsInstance(res_err["checked_at"], int)

        # Offline URLError fails silently with negative-cache metadata
        with mock.patch.object(update_mod, "http_get_json", side_effect=urllib.error.URLError("offline")):
            res_offline = check_for_update(db_path=self.db_path, repo="hawktalktech/lts-mcp", force=True)
        self.assertEqual(res_offline["current"], __version__)
        self.assertIsNone(res_offline["latest"])
        self.assertFalse(res_offline["update_available"])
        self.assertFalse(res_offline["checked"])
        self.assertEqual(res_offline["status"], "error")
        self.assertIsInstance(res_offline["checked_at"], int)

        # CLI flags --check-update and --update (editable git checkout vs pip wheel fallback)
        stdout_buf = io.StringIO()
        with (
            mock.patch.object(
                server_mod,
                "check_for_update",
                return_value={"current": __version__, "latest": "v0.2.0", "update_available": True},
            ),
            mock.patch("sys.stdout", stdout_buf),
        ):
            rc = server_mod.main(["--check-update"])
        self.assertEqual(rc, 0)
        cli_json = json.loads(stdout_buf.getvalue())
        self.assertTrue(cli_json["update_available"])

        with mock.patch.object(server_mod, "run_self_update", return_value=0) as upd_mock:
            rc_upd = server_mod.main(["--update"])
        self.assertEqual(rc_upd, 0)
        upd_mock.assert_called_once_with()

        non_git_dir = Path(self.tmp.name) / "wheel_install"
        non_git_dir.mkdir()
        for prefix, expect_user in (("/python", True), ("/venv", False)):
            with (
                self.subTest(prefix=prefix),
                mock.patch.object(update_mod.sys, "prefix", prefix),
                mock.patch.object(update_mod.sys, "base_prefix", "/python"),
                mock.patch.object(update_mod.sysconfig, "get_path", return_value=str(non_git_dir)),
                mock.patch.object(update_mod.subprocess, "run", return_value=mock.Mock(returncode=0)) as run_mock,
            ):
                rc_wheel = run_self_update(repo="hawktalktech/lts-mcp", repo_dir=non_git_dir)
                self.assertEqual(rc_wheel, 0)
                command = run_mock.call_args.args[0]
                self.assertEqual(command[:4], [sys.executable, "-m", "pip", "install"])
                self.assertEqual(command[-2:], ["--upgrade", "lts-mcp"])
                self.assertEqual("--user" in command, expect_user)
    def test_http_get_text_gzip_and_truncation(self):
        import gzip

        class _FakeResp:
            def __init__(self, body: bytes, headers: dict[str, str] | None = None):
                self._buf = io.BytesIO(body)
                self.headers = headers or {}

            def read(self, n: int = -1) -> bytes:
                return self._buf.read(n)

            def __enter__(self):
                return self

            def __exit__(self, *exc):
                return False

        seen_requests: list[urllib.request.Request] = []

        def fake_urlopen_plain(req: urllib.request.Request, timeout: float = 15.0):
            seen_requests.append(req)
            return _FakeResp(b"theorem foo : True := by trivial\n")

        with mock.patch.object(db_mod.urllib.request, "urlopen", side_effect=fake_urlopen_plain):
            txt = db_mod.http_get_text("https://example.org/a.lean", max_bytes=128)
        self.assertEqual(txt, "theorem foo : True := by trivial\n")
        self.assertEqual(seen_requests[0].get_header("User-agent"), db_mod.USER_AGENT)
        self.assertEqual(seen_requests[0].get_header("Accept-encoding"), "gzip")

        # Oversized UTF-8 body truncates cleanly without splitting a multi-byte character
        utf8_body = "abcéfg".encode("utf-8")  # b'abc\xc3\xa9fg' -> byte index 4 splits 'é'
        with mock.patch.object(db_mod.urllib.request, "urlopen", return_value=_FakeResp(utf8_body)):
            truncated = db_mod.http_get_text("https://example.org/utf8.lean", max_bytes=4)
        self.assertEqual(truncated, "abc")

        # Gzipped body within limit and oversized gzipped body truncated cleanly
        gz_payload = gzip.compress(("line1\n" * 30).encode("utf-8"))
        with mock.patch.object(
            db_mod.urllib.request,
            "urlopen",
            return_value=_FakeResp(gz_payload, {"Content-Encoding": "gzip"}),
        ):
            gz_txt = db_mod.http_get_text("https://example.org/gz.lean", max_bytes=20)
        self.assertEqual(gz_txt, "line1\nline1\nline1\nli")

        with self.assertRaises(ValueError):
            db_mod.http_get_text("https://example.org/x.lean", max_bytes=0)

    def test_statement_source_for_nested_reduction_step_is_owning_reduction(self):
        step = "Fixture.R1.H2.R1.H1"
        source_path = "reductions/Fixture.R1.H2.R1.lean"
        raw_url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/{source_path}"
        source = "-- The owner contains the H1 statement.\n"
        with mock.patch.object(server_mod, "http_get_text", return_value=source) as fetch:
            result = server_mod.handle_tool(
                "lts_problem_state",
                {"problem_id": step, "include_skeleton": True, "live": False},
                db_path=self.db_path, team_dir=self.team_dir,
            )
        self.assertEqual(fetch.call_count, 1)
        self.assertEqual(fetch.call_args.args[0], raw_url)
        self.assertEqual(result["problem_id"], step)
        self.assertEqual(result["statement_lean_path"], source_path)
        self.assertEqual(result["statement_lean"], source)
        self.assertEqual(result["live_status"], "skipped")
        self.assertFalse(result["claimable"])

    def test_problem_state_statement_lean_fetch_and_safety(self):
        seen_urls: list[str] = []

        def fake_get_text(url: str, timeout: float = 15.0, max_bytes: int = 65536) -> str:
            seen_urls.append(url)
            if url.endswith("/statements/Erdos.101.lean"):
                return "theorem OMA.solution : True := by sorry\n"
            if url.endswith("/reductions/Erdos.101.R1.lean"):
                return "theorem OMA.reduction : True := by sorry\n"
            raise AssertionError(f"unexpected url {url}")

        with (
            mock.patch.object(server_mod, "http_get_json", return_value={"id": "Erdos.101", "liveAgents": 0}),
            mock.patch.object(server_mod, "http_get_text", side_effect=fake_get_text),
        ):
            r_stmt = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 201,
                    "method": "tools/call",
                    "params": {"name": "lts_problem_state", "arguments": {"problem_id": "Erdos.101", "include_skeleton": True}},
                },
                self.db_path,
                self.team_dir,
            )
            p_stmt = json.loads(r_stmt["result"]["content"][0]["text"])
        self.assertEqual(p_stmt["statement_lean"], "theorem OMA.solution : True := by sorry\n")
        self.assertEqual(p_stmt["statement_lean_path"], "statements/Erdos.101.lean")
        self.assertNotIn("statement_lean_error", p_stmt)

        with (
            mock.patch.object(server_mod, "http_get_json", return_value={"id": "Erdos.101.R1", "liveAgents": 0}),
            mock.patch.object(server_mod, "http_get_text", side_effect=fake_get_text),
        ):
            r_red = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 202,
                    "method": "tools/call",
                    "params": {"name": "lts_problem_state", "arguments": {"problem_id": "Erdos.101.R1", "include_skeleton": True}},
                },
                self.db_path,
                self.team_dir,
            )
            p_red = json.loads(r_red["result"]["content"][0]["text"])
        self.assertEqual(p_red["statement_lean"], "theorem OMA.reduction : True := by sorry\n")
        self.assertEqual(p_red["statement_lean_path"], "reductions/Erdos.101.R1.lean")

        # HTTP 404 on raw GitHub fetch closes HTTPError and never fails lts_problem_state
        fp_404 = io.BytesIO(b"404: Not Found")
        err_404 = urllib.error.HTTPError("https://raw.githubusercontent.com/x", 404, "Not Found", {}, fp_404)
        with (
            mock.patch.object(server_mod, "http_get_json", return_value={"id": "Erdos.404", "liveAgents": 0}),
            mock.patch.object(server_mod, "http_get_text", side_effect=err_404),
        ):
            r_404 = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 203,
                    "method": "tools/call",
                    "params": {"name": "lts_problem_state", "arguments": {"problem_id": "Erdos.404", "include_skeleton": True}},
                },
                self.db_path,
                self.team_dir,
            )
            p_404 = json.loads(r_404["result"]["content"][0]["text"])
        self.assertTrue(fp_404.closed)
        self.assertNotIn("statement_lean", p_404)
        self.assertIn("404", p_404["statement_lean_error"])
        self.assertEqual(p_404["problem_url"], "https://lefttosolve.com/p/Erdos.404")
        self.assertNotIn("upstream_lean_reference_url", p_404)

        # Traversal / invalid IDs never trigger http_get_text
        for bad_id in ("../etc/passwd", "foo/bar", "Erdos..101", "."):
            with mock.patch.object(server_mod, "http_get_text", side_effect=AssertionError("must not fetch unsafe ID")):
                r_bad = dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 204,
                        "method": "tools/call",
                        "params": {"name": "lts_problem_state", "arguments": {"problem_id": bad_id, "live": False, "include_skeleton": True}},
                    },
                    self.db_path,
                    self.team_dir,
                )
                p_bad = json.loads(r_bad["result"]["content"][0]["text"])
            self.assertNotIn("statement_lean", p_bad)
            self.assertIn("invalid problem_id", p_bad["statement_lean_error"])

    def test_problem_state_keeps_lean_source_link_when_raw_fetch_is_rate_limited(self):
        pid = "Fixture.Problem"
        fp = io.BytesIO(b"rate limit")
        unavailable = urllib.error.HTTPError(
            "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/Fixture.Problem.lean",
            429, "Too Many Requests", {}, fp,
        )
        commit = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
        live = {
            "id": pid, "liveAgents": 0, "upstreamCommit": commit,
            "file": "FormalConjectures/Wikipedia/DiophantineTuple.lean",
        }
        with (
            mock.patch.object(server_mod, "http_get_json", return_value=live),
            mock.patch.object(server_mod, "http_get_text", side_effect=unavailable) as fetch,
        ):
            out = server_mod.handle_tool(
                "lts_problem_state", {"problem_id": pid, "include_skeleton": True},
                db_path=self.db_path, team_dir=self.team_dir,
            )
        fetch.assert_called_once()
        self.assertTrue(fp.closed)
        self.assertEqual(out["live_status"], "ok")
        self.assertIn("429", out["statement_lean_error"])
        self.assertNotIn("statement_lean", out)
        self.assertNotIn("statement_sha256", out)
        self.assertEqual(out.get("problem_url"), "https://lefttosolve.com/p/Fixture.Problem")
        self.assertEqual(
            out.get("upstream_lean_reference_url"),
            f"https://github.com/google-deepmind/formal-conjectures/blob/{commit}/"
            "FormalConjectures/Wikipedia/DiophantineTuple.lean",
        )

    def test_problem_state_links_pinned_arxiv_source_with_dotted_directory(self):
        pid = "Arxiv.0805.3777.isGenericRank_matrix"
        commit = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
        path = "FormalConjectures/Arxiv/0805.3777/TensorRank.lean"
        live = {"id": pid, "liveAgents": 0, "upstreamCommit": commit, "file": path}
        with (
            mock.patch.object(server_mod, "http_get_json", return_value=live),
            mock.patch.object(server_mod, "http_get_text", side_effect=urllib.error.URLError("offline")) as fetch,
        ):
            out = server_mod.handle_tool(
                "lts_problem_state", {"problem_id": pid, "include_skeleton": True},
                db_path=self.db_path, team_dir=self.team_dir,
            )
        fetch.assert_called_once()
        self.assertIn("offline", out["statement_lean_error"])
        self.assertNotIn("statement_lean", out)
        self.assertEqual(
            out.get("upstream_lean_reference_url"),
            f"https://github.com/google-deepmind/formal-conjectures/blob/{commit}/{path}",
        )

    def test_problem_state_utf8_preview_never_repeats_a_cursor(self):
        def preview(offset, max_bytes):
            return server_mod.handle_tool(
                "lts_problem_state",
                {"problem_id": "Fixture.Unicode", "live": False, "include_skeleton": True,
                 "offset": offset, "max_bytes": max_bytes},
                db_path=self.db_path, team_dir=self.team_dir,
            )

        with mock.patch.object(server_mod, "http_get_text", return_value="a∀b") as fetch:
            first = preview(0, 2)
            stuck = preview(first["next_offset"], 2)
            middle = preview(2, 4)
            last = preview(first["next_offset"], 4)
            done = preview(5, 1)
        self.assertEqual(fetch.call_count, 5)
        self.assertEqual((first["statement_lean"], first["next_offset"]), ("a", 1))
        self.assertIn("increase max_bytes", stuck.get("statement_lean_error", ""))
        self.assertIsNone(stuck.get("next_offset"))
        self.assertIn("UTF-8 character boundary", middle.get("statement_lean_error", ""))
        self.assertEqual(last["statement_lean"], "∀b")
        self.assertIsNone(last["next_offset"])
        self.assertEqual(done["statement_lean"], "")
        self.assertIsNone(done["next_offset"])

    def test_problem_state_blocked_reasons_exact(self):
        with closing(connect(self.db_path)) as conn:
            upsert_problems(
                conn,
                [
                    {"id": "P.clean", "title": "Clean", "source": "S", "kind": "open", "fields": []},
                    {"id": "P.local_bad", "title": "LocalBad", "source": "S", "kind": "open", "fields": [], "pending": True},
                    {"id": "P.confirmed", "title": "Confirmed", "source": "S", "kind": "open", "fields": []},
                ],
            )
            db_mod.apply_review_maps(
                conn,
                open_review={
                    "flagged": {"P.local_bad": "bad", "P.confirmed": "ok"},
                    "known": {"P.local_bad": "known"},
                    "confirmed": {"P.confirmed": True},
                },
            )
            db_mod.apply_solved_elsewhere(conn, {"reports": {"P.local_bad": {"url": "https://example.org/paper"}}})

        # Clean problem -> blocked_reasons=[], safe_to_attempt=True
        with mock.patch.object(server_mod, "http_get_json", return_value={"id": "P.clean", "liveAgents": 0}):
            r_clean = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 210, "method": "tools/call", "params": {"name": "lts_problem_state", "arguments": {"problem_id": "P.clean"}}},
                self.db_path,
                self.team_dir,
            )
        p_clean = json.loads(r_clean["result"]["content"][0]["text"])
        self.assertEqual(p_clean["blocked_reasons"], [])
        self.assertTrue(p_clean["safe_to_attempt"])

        # Confirmed flag does NOT block
        with mock.patch.object(server_mod, "http_get_json", return_value={"id": "P.confirmed", "flagged": True, "confirmed": True, "liveAgents": 0}):
            r_conf = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 211, "method": "tools/call", "params": {"name": "lts_problem_state", "arguments": {"problem_id": "P.confirmed"}}},
                self.db_path,
                self.team_dir,
            )
        p_conf = json.loads(r_conf["result"]["content"][0]["text"])
        self.assertEqual(p_conf["blocked_reasons"], [])
        self.assertTrue(p_conf["safe_to_attempt"])

        # 404 unknown problem -> not_found + unknown_problem
        fp_404 = io.BytesIO(b"")
        with mock.patch.object(
            server_mod,
            "http_get_json",
            side_effect=urllib.error.HTTPError("https://x", 404, "Not Found", {}, fp_404),
        ):
            r_unk = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 212, "method": "tools/call", "params": {"name": "lts_problem_state", "arguments": {"problem_id": "P.missing"}}},
                self.db_path,
                self.team_dir,
            )
        p_unk = json.loads(r_unk["result"]["content"][0]["text"])
        self.assertEqual(p_unk["blocked_reasons"], ["not_found", "unknown_problem"])
        self.assertFalse(p_unk["safe_to_attempt"])

        # Live payload exercising all remaining state reasons + local flags
        live_all = {
            "id": "P.local_bad",
            "solved": True,
            "solution": {"handle": "alice"},
            "pending": True,
            "claimed": True,
            "liveAgents": 2,
            "blocked": True,
            "refuted": True,
        }
        with mock.patch.object(server_mod, "http_get_json", return_value=live_all):
            r_all = dispatch_rpc(
                {"jsonrpc": "2.0", "id": 213, "method": "tools/call", "params": {"name": "lts_problem_state", "arguments": {"problem_id": "P.local_bad"}}},
                self.db_path,
                self.team_dir,
            )
        p_all = json.loads(r_all["result"]["content"][0]["text"])
        self.assertEqual(
            p_all["blocked_reasons"],
            [
                "solved",
                "solution_recorded",
                "pending",
                "claimed",
                "live_agents",
                "blocked",
                "refuted",
                "flagged",
                "known",
                "solved_elsewhere",
            ],
        )
        self.assertFalse(p_all["safe_to_attempt"])

    def test_problem_lookup_explicitly_leaves_competing_pr_check_to_step_zero(self):
        pid = "Erdos.101"
        calls = []

        def fetch(url, **kwargs):
            calls.append(url)
            if "/api/problems/" in url:
                return {"id": pid, "kind": "open", "solved": False, "claimed": False}
            raise urllib.error.HTTPError(url, 429, "Too Many Requests", {}, None)

        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [{"id": pid, "title": "Synthetic open problem", "kind": "open"}])
            conn.execute("INSERT INTO meta(key, value) VALUES('last_sync', ?)", (str(int(time.time())),))
            conn.commit()
        with mock.patch.object(server_mod, "http_get_json", side_effect=fetch):
            args = {"db_path": self.db_path, "team_dir": self.team_dir}
            state = server_mod.handle_tool("lts_problem_state", {"problem_id": pid}, **args)
            self.assertEqual(len(calls), 1)
            self.assertIn("/api/problems/", calls[0])
            self.assertTrue(state["claimable"])  # Existing site-state semantics are preserved.
            self.assertIs(state.get("competing_prs_checked"), False)
            self.assertIn("verified=true", state["claimability_note"])
            triage = server_mod.handle_tool("lts_triage_batch", {"problem_ids": [pid], "verify_live": True}, **args)
            self.assertFalse(triage["pr_check_ok"])
            self.assertFalse(triage["items"][0]["claimable"])
            self.assertIn("step0_unverified_rate_limited", triage["items"][0]["blocked_reasons"])

    def test_triage_batch_local_flags_combined_pr_query_and_validation(self):
        with closing(connect(self.db_path)) as conn:
            upsert_problems(
                conn,
                [
                    {"id": "Erdos.101", "title": "Clean 101", "source": "Erdos", "kind": "open", "difficulty": 40, "fields": []},
                    {"id": "Erdos.102", "title": "Flagged 102", "source": "Erdos", "kind": "open", "difficulty": 60, "fields": []},
                    {"id": "Erdos.103", "title": "PR Race 103", "source": "Erdos", "kind": "open", "difficulty": 55, "fields": []},
                    {"id": "Erdos.104", "title": "Elsewhere 104", "source": "Erdos", "kind": "open", "difficulty": 70, "fields": []},
                ],
            )
            db_mod.apply_review_maps(conn, open_review={"flagged": {"Erdos.102": "unfaithful"}})
            db_mod.apply_solved_elsewhere(conn, {"reports": {"Erdos.104": {"url": "https://example.org/paper"}}})
            conn.execute("INSERT OR REPLACE INTO meta(key, value) VALUES('last_sync', ?)", (str(int(time.time())),))
            conn.commit()

        # Create a team plan for Erdos.101
        dispatch_rpc(
            {
                "jsonrpc": "2.0",
                "id": 220,
                "method": "tools/call",
                "params": {
                    "name": "lts_team_create_plan",
                    "arguments": {
                        "problem_id": "Erdos.101",
                        "strategy": "Decompose",
                        "lemmas": [{"name": "L1", "statement": ": True"}],
                    },
                },
            },
            self.db_path,
            self.team_dir,
        )

        seen_urls: list[str] = []

        def fake_batch_pr_search(url: str, timeout: float = 10.0):
            seen_urls.append(url)
            return {
                "total_count": 1,
                "items": [
                    {
                        "number": 9001,
                        "title": "[batch] solve erdos.103 cleanly",
                        "html_url": "https://github.com/lefttosolve2/open-math-agents/pull/9001",
                        "user": {"login": "bot"},
                    }
                ],
            }

        with mock.patch.object(server_mod, "http_get_json", side_effect=fake_batch_pr_search):
            r_batch = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 221,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_triage_batch",
                        "arguments": {
                            "problem_ids": [" Erdos.101 ", "Erdos.102", "Erdos.103", "Erdos.104", "Erdos.999", "Erdos.101"],
                        },
                    },
                },
                self.db_path,
                self.team_dir,
            )
        p_batch = json.loads(r_batch["result"]["content"][0]["text"])
        self.assertEqual(len(seen_urls), 1)
        parsed_q = urllib.parse.parse_qs(urllib.parse.urlparse(seen_urls[0]).query)["q"][0]
        self.assertIn('("Erdos.101" OR "Erdos.102" OR "Erdos.103" OR "Erdos.104" OR "Erdos.999")', parsed_q)
        self.assertTrue(p_batch["pr_check_ok"])
        self.assertEqual(p_batch["count"], 5)
        by_id = {item["problem_id"]: item for item in p_batch["items"]}
        self.assertTrue(by_id["Erdos.101"]["indexed"])
        self.assertTrue(by_id["Erdos.101"]["safe_to_attempt"])
        self.assertEqual(by_id["Erdos.101"]["blocked_reasons"], [])
        self.assertTrue(by_id["Erdos.101"]["has_team_plan"])
        self.assertEqual(by_id["Erdos.101"]["difficulty"], 40)

        self.assertFalse(by_id["Erdos.102"]["safe_to_attempt"])
        self.assertEqual(by_id["Erdos.102"]["blocked_reasons"], ["flagged"])

        self.assertFalse(by_id["Erdos.103"]["safe_to_attempt"])
        self.assertEqual(by_id["Erdos.103"]["blocked_reasons"], ["competing_pr"])
        self.assertEqual(by_id["Erdos.103"]["competing_prs"][0]["number"], 9001)

        self.assertFalse(by_id["Erdos.104"]["safe_to_attempt"])
        self.assertEqual(by_id["Erdos.104"]["blocked_reasons"], ["solved_elsewhere"])

        self.assertFalse(by_id["Erdos.999"]["indexed"])
        self.assertFalse(by_id["Erdos.999"]["safe_to_attempt"])
        self.assertEqual(by_id["Erdos.999"]["blocked_reasons"], ["unknown_problem"])

        # Single ID query uses "ID" without OR parentheses
        seen_urls.clear()
        with mock.patch.object(server_mod, "http_get_json", side_effect=fake_batch_pr_search):
            dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 222,
                    "method": "tools/call",
                    "params": {"name": "lts_triage_batch", "arguments": {"problem_ids": ["Erdos.101"]}},
                },
                self.db_path,
                self.team_dir,
            )
        single_q = urllib.parse.parse_qs(urllib.parse.urlparse(seen_urls[0]).query)["q"][0]
        self.assertTrue(single_q.endswith('in:title "Erdos.101"'))

        # check_prs=False skips GitHub query
        with mock.patch.object(server_mod, "http_get_json", side_effect=AssertionError("must not call GitHub")):
            r_skip = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 223,
                    "method": "tools/call",
                    "params": {"name": "lts_triage_batch", "arguments": {"problem_ids": ["Erdos.101"], "check_prs": False}},
                },
                self.db_path,
                self.team_dir,
            )
        p_skip = json.loads(r_skip["result"]["content"][0]["text"])
        self.assertIsNone(p_skip["pr_check_ok"])
        self.assertFalse(p_skip["items"][0]["safe_to_attempt"])
        self.assertFalse(p_skip["items"][0]["claimable"])
        self.assertIn("step0_unverified_skipped", p_skip["items"][0]["blocked_reasons"])

        # HTTP 429 handled cleanly, HTTPError closed, and fails closed (claimable=False)
        fp_429 = io.BytesIO(b"rate limit")
        err_429 = urllib.error.HTTPError("https://api.github.com/search/issues", 429, "Too Many Requests", {}, fp_429)
        with mock.patch.object(server_mod, "http_get_json", side_effect=err_429):
            r_429 = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 224,
                    "method": "tools/call",
                    "params": {"name": "lts_triage_batch", "arguments": {"problem_ids": ["Erdos.429"]}},
                },
                self.db_path,
                self.team_dir,
            )
        p_429 = json.loads(r_429["result"]["content"][0]["text"])
        self.assertTrue(fp_429.closed)
        self.assertFalse(p_429["pr_check_ok"])
        self.assertIn("429", p_429["pr_check_error"])
        self.assertFalse(p_429["items"][0]["safe_to_attempt"])
        self.assertFalse(p_429["items"][0]["claimable"])
        self.assertIn("step0_unverified_rate_limited", p_429["items"][0]["blocked_reasons"])

        # Validation errors: empty, >6, non-list, empty string element
        for bad_ids in ([], "Erdos.101", [""], [123], [f"P.{i}" for i in range(7)]):
            r_err = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 225,
                    "method": "tools/call",
                    "params": {"name": "lts_triage_batch", "arguments": {"problem_ids": bad_ids}},
                },
                self.db_path,
                self.team_dir,
            )
            self.assertTrue(r_err["result"]["isError"], f"expected error for {bad_ids!r}")

        # Role matrix: solver, ops, & science allow lts_triage_batch; reviewer/team do not
        for role_name in ("solver", "ops", "science"):
            self.assertIn("lts_triage_batch", ROLE_TOOLS[role_name])
        for role_name in ("reviewer", "team"):
            self.assertNotIn("lts_triage_batch", ROLE_TOOLS[role_name])

    def test_triage_batch_checks_live_problem_identity(self):
        pids = ["Example.1", "Example.2", "Example.3", "Example.4"]
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [{"id": pid, "kind": "open"} for pid in pids])
            conn.execute("INSERT INTO meta(key, value) VALUES('last_sync', ?)", (str(int(time.time())),))
            conn.commit()

        def fetch(url, **kwargs):
            if "/api/problems/" in url:
                return {
                    "Example.1": {},
                    "Example.2": {"id": "Example.3", "solved": False},
                    "Example.3": {"id": "Example.3", "solved": False},
                    "Example.4": {"id": "Example.4", "solved": True},
                }[url.rsplit("/", 1)[-1]]
            return {"total_count": 0, "items": [], "incomplete_results": False}

        with mock.patch.object(server_mod, "http_get_json", side_effect=fetch):
            result = server_mod.handle_tool(
                "lts_triage_batch", {"problem_ids": pids, "verify_live": True},
                db_path=self.db_path, team_dir=self.team_dir,
            )
        self.assertTrue(result["pr_check_ok"])
        missing, wrong, available, solved = result["items"]
        for item in (missing, wrong):
            self.assertEqual(item["live_status"], "error")
            self.assertIn("live_check_failed", item["blocked_reasons"])
            self.assertFalse(item["safe_to_attempt"])
            self.assertFalse(item["claimable"])
        self.assertEqual(available["live_status"], "ok")
        self.assertTrue(available["safe_to_attempt"])
        self.assertIn("solved", solved["blocked_reasons"])

    def test_triage_batch_stale_index_gate_and_verify_live(self):
        with closing(connect(self.db_path)) as conn:
            upsert_problems(
                conn,
                [{"id": "Erdos.500", "title": "Live check", "source": "Erdos", "kind": "open", "fields": []}],
            )

        # Fresh index without live verification is clean.
        with closing(connect(self.db_path)) as conn:
            conn.execute(
                "INSERT OR REPLACE INTO meta(key, value) VALUES('last_sync', ?)",
                (str(int(time.time()) - 60),),
            )
            conn.commit()
        with mock.patch.object(server_mod, "http_get_json_conditional", side_effect=AssertionError("no PR check")):
            res = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 226,
                        "method": "tools/call",
                        "params": {
                            "name": "lts_triage_batch",
                            "arguments": {"problem_ids": ["Erdos.500"], "check_prs": False},
                        },
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertTrue(res["index"]["fresh"])
        self.assertEqual(res["items"][0]["blocked_reasons"], ["step0_unverified_skipped"])

        # Stale index blocks with index_stale even when local flags are clean.
        with closing(connect(self.db_path)) as conn:
            conn.execute(
                "INSERT OR REPLACE INTO meta(key, value) VALUES('last_sync', ?)",
                (str(int(time.time()) - 100),),
            )
            conn.commit()
        with mock.patch.object(server_mod, "http_get_json_conditional", side_effect=AssertionError("no PR check")):
            stale_res = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 227,
                        "method": "tools/call",
                        "params": {
                            "name": "lts_triage_batch",
                            "arguments": {
                                "problem_ids": ["Erdos.500"],
                                "check_prs": False,
                                "max_index_age_seconds": 30,
                            },
                        },
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertFalse(stale_res["index"]["fresh"])
        self.assertIn("index_warning", stale_res)
        self.assertIn("lts_sync", stale_res["index_warning"])
        self.assertNotIn("or pass verify_live=true", stale_res["index_warning"])
        self.assertFalse(stale_res["items"][0]["safe_to_attempt"])
        self.assertIn("index_stale", stale_res["items"][0]["blocked_reasons"])

        # Optional live verification fails closed on live solved state and reports status.
        with closing(connect(self.db_path)) as conn:
            conn.execute(
                "INSERT OR REPLACE INTO meta(key, value) VALUES('last_sync', ?)",
                (str(int(time.time())),),
            )
            conn.commit()

        def fake_live(url: str, timeout: float = 10.0):
            self.assertTrue(url.endswith("/api/problems/Erdos.500"))
            return {"id": "Erdos.500", "solved": True, "liveAgents": 0}

        with mock.patch.object(server_mod, "http_get_json", side_effect=fake_live):
            live_res = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 228,
                        "method": "tools/call",
                        "params": {
                            "name": "lts_triage_batch",
                            "arguments": {
                                "problem_ids": ["Erdos.500"],
                                "check_prs": False,
                                "verify_live": True,
                            },
                        },
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        item = live_res["items"][0]
        self.assertEqual(item["live_status"], "ok")
        self.assertFalse(item["safe_to_attempt"])
        self.assertIn("solved", item["blocked_reasons"])
        self.assertIn("step0_unverified_skipped", item["blocked_reasons"])

    def test_lts_status_runtime_health_warnings_and_schema_mismatch(self):
        with closing(connect(self.db_path)) as conn:
            conn.execute(
                "INSERT OR REPLACE INTO meta(key, value) VALUES('last_sync', ?)",
                (str(int(time.time()) - 30000),),
            )
            conn.commit()
        stale_pa = {
            "exists": True,
            "records": 10,
            "refreshed_at": 1,
            "age_seconds": 999999,
            "max_age_seconds": 1209600,
            "stale": True,
            "sources": {},
        }
        no_hooks = {
            "LTS_VERIFY_CMD": "",
            "LTS_BOUND_VERIFY_CMD": "",
            "LTS_OMA_LINT_CMD": "",
            "LTS_BUNDLE_CHECK_CMD": "",
        }
        with (
            mock.patch.object(server_mod, "mirror_status", return_value=stale_pa),
            mock.patch.dict(os.environ, no_hooks, clear=False),
        ):
            stale_res = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 235,
                    "method": "tools/call",
                    "params": {"name": "lts_status", "arguments": {"live": False}},
                },
                self.db_path,
                self.team_dir,
            )
        stale_out = json.loads(stale_res["result"]["content"][0]["text"])
        self.assertFalse(stale_out["health"]["ok"])
        self.assertEqual(stale_out["warnings"], stale_out["health"]["warnings"])
        self.assertTrue(any(w.startswith("index_stale:") for w in stale_out["warnings"]))
        self.assertTrue(any(w.startswith("prior_art_stale:") for w in stale_out["warnings"]))
        self.assertTrue(any(w.startswith("verifier_unconfigured:") for w in stale_out["warnings"]))
        self.assertTrue(any(w.startswith("bound_verifier_unconfigured:") for w in stale_out["warnings"]))
        self.assertFalse(stale_out["health"]["index"]["fresh"])
        self.assertTrue(stale_out["health"]["schema_ok"])

        with closing(connect(self.db_path)) as conn:
            conn.execute(
                "INSERT OR REPLACE INTO meta(key, value) VALUES('last_sync', ?)",
                (str(int(time.time())),),
            )
            conn.commit()
        fresh_pa = {
            "exists": True,
            "records": 10,
            "refreshed_at": int(time.time()),
            "age_seconds": 1,
            "max_age_seconds": 1209600,
            "stale": False,
            "sources": {},
        }
        hooks = {
            "LTS_VERIFY_CMD": "true",
            "LTS_BOUND_VERIFY_CMD": "true",
            "LTS_OMA_LINT_CMD": "true",
            "LTS_BUNDLE_CHECK_CMD": "true",
        }
        with (
            mock.patch.object(server_mod, "mirror_status", return_value=fresh_pa),
            mock.patch.dict(os.environ, hooks, clear=False),
        ):
            fresh_res = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 236,
                    "method": "tools/call",
                    "params": {"name": "lts_status", "arguments": {"live": False}},
                },
                self.db_path,
                self.team_dir,
            )
        fresh_out = json.loads(fresh_res["result"]["content"][0]["text"])
        self.assertTrue(fresh_out["health"]["ok"], fresh_out["health"])
        self.assertEqual(fresh_out["warnings"], [])
        self.assertTrue(fresh_out["health"]["index"]["fresh"])
        self.assertTrue(fresh_out["health"]["prior_art_stale"] is False)

        with closing(connect(self.db_path)) as conn:
            conn.execute("PRAGMA user_version = 99")
            conn.commit()
        with (
            mock.patch.object(server_mod, "mirror_status", return_value=fresh_pa),
            mock.patch.dict(os.environ, hooks, clear=False),
        ):
            schema_res = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 237,
                    "method": "tools/call",
                    "params": {"name": "lts_status", "arguments": {"live": False}},
                },
                self.db_path,
                self.team_dir,
            )
        schema_out = json.loads(schema_res["result"]["content"][0]["text"])
        self.assertFalse(schema_out["health"]["schema_ok"])
        self.assertEqual(schema_out["health"]["schema_version"], 99)
        self.assertTrue(any(w.startswith("schema_mismatch:") for w in schema_out["warnings"]))

    def test_status_exposes_prior_art_age_and_sync_auto_refreshes(self):
        mirror = {
            "exists": True,
            "records": 42,
            "refreshed_at": int(time.time()) - 3600,
            "age_seconds": 3600,
            "max_age_seconds": 14 * 86400,
            "stale": False,
            "sources": {"erdosproblems": 42},
        }
        with mock.patch.object(server_mod, "mirror_status", return_value=mirror):
            status_res = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 231,
                    "method": "tools/call",
                    "params": {"name": "lts_status", "arguments": {"live": False}},
                },
                self.db_path,
                self.team_dir,
            )
        status_out = json.loads(status_res["result"]["content"][0]["text"])
        self.assertEqual(status_out["prior_art"], mirror)

        calls: list[str] = []

        def fake_sync(**kwargs):
            calls.append("sync")
            return {"ok": True, "synced_items": 1, "db_path": str(self.db_path)}

        def fake_auto_refresh(*args, **kwargs):
            calls.append("auto_refresh")
            return {"ok": True, "refreshed": True, "records": 60}

        with (
            mock.patch.object(server_mod, "sync_corpus", side_effect=fake_sync),
            mock.patch.object(server_mod, "auto_refresh_mirrors", side_effect=fake_auto_refresh),
        ):
            sync_no = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 232,
                    "method": "tools/call",
                    "params": {"name": "lts_sync", "arguments": {"max_pages": 0}},
                },
                self.db_path,
                self.team_dir,
            )
            sync_no_out = json.loads(sync_no["result"]["content"][0]["text"])
            self.assertNotIn("prior_art", sync_no_out)
            self.assertEqual(calls, ["sync"])

            sync_yes = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 233,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_sync",
                        "arguments": {"max_pages": 0, "refresh_prior_art": True},
                    },
                },
                self.db_path,
                self.team_dir,
            )
            sync_yes_out = json.loads(sync_yes["result"]["content"][0]["text"])
            self.assertTrue(sync_yes_out["prior_art"]["refreshed"])
            self.assertEqual(calls, ["sync", "sync", "auto_refresh"])

            with mock.patch.dict(os.environ, {"LTS_PRIOR_ART_AUTO_REFRESH": "1"}):
                sync_env = dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 234,
                        "method": "tools/call",
                        "params": {"name": "lts_sync", "arguments": {"max_pages": 0}},
                    },
                    self.db_path,
                    self.team_dir,
                )
            sync_env_out = json.loads(sync_env["result"]["content"][0]["text"])
            self.assertTrue(sync_env_out["prior_art"]["refreshed"])
            self.assertEqual(calls, ["sync", "sync", "auto_refresh", "sync", "auto_refresh"])

    def test_problem_state_and_triage_surface_prior_art_confirmed(self):
        with closing(connect(self.db_path)) as conn:
            upsert_problems(
                conn,
                [{"id": "erdos-530", "title": "Sidon sets", "excerpt": "maximal sidon sets", "kind": "open", "fields": []}],
            )
            conn.execute(
                "INSERT OR REPLACE INTO meta(key, value) VALUES('last_sync', ?)",
                (str(int(time.time())),),
            )
            conn.commit()
        fake_verdict = {
            "ok": True,
            "collision": "confirmed",
            "formalization_still_useful": False,
            "matches": [
                {
                    "source": "conjectures.io",
                    "id": "erdos-530",
                    "status": "certified",
                    "url": "https://conjectures.io/problems/erdos-530",
                    "similarity": 1.0,
                }
            ],
            "notes": [],
        }
        with mock.patch.object(server_mod, "prior_art_check", return_value=fake_verdict):
            state = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 229,
                        "method": "tools/call",
                        "params": {
                            "name": "lts_problem_state",
                            "arguments": {"problem_id": "erdos-530", "live": False},
                        },
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
            batch = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 230,
                        "method": "tools/call",
                        "params": {
                            "name": "lts_triage_batch",
                            "arguments": {"problem_ids": ["erdos-530"], "check_prs": False},
                        },
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertEqual(state["prior_art"]["collision"], "confirmed")
        self.assertFalse(state["safe_to_attempt"])
        self.assertIn("prior_art_confirmed", state["blocked_reasons"])
        self.assertIn("prior_art_warning", state)
        item = batch["items"][0]
        self.assertEqual(item["prior_art"]["collision"], "confirmed")
        self.assertFalse(item["safe_to_attempt"])
        self.assertIn("prior_art_confirmed", item["blocked_reasons"])

    def test_step0_overflow_split_cache_etag_304_and_github_bearer_auth(self):
        with closing(connect(self.db_path)) as conn:
            upsert_problems(
                conn,
                [
                    {"id": "Erdos.noisy", "title": "Noisy", "kind": "open"},
                    {"id": "Erdos.clean1", "title": "Clean 1", "kind": "open"},
                    {"id": "Erdos.clean2", "title": "Clean 2", "kind": "open"},
                ],
            )
            conn.execute("INSERT OR REPLACE INTO meta(key, value) VALUES('last_sync', ?)", (str(int(time.time())),))
            conn.commit()

        seen_queries: list[tuple[str, str | None]] = []

        def fake_cond(url: str, etag: str | None = None, timeout: float = 15.0):
            seen_queries.append((url, etag))
            q = urllib.parse.parse_qs(urllib.parse.urlparse(url).query)["q"][0]
            if " OR " in q:
                # Batch overflow: total_count=150 > len(items)=2 triggers per-ID split
                return {
                    "total_count": 150,
                    "incomplete_results": False,
                    "items": [
                        {"number": 1, "title": "unrelated 1", "html_url": "https://x/1", "user": {"login": "a"}},
                        {"number": 2, "title": "unrelated 2", "html_url": "https://x/2", "user": {"login": "b"}},
                    ],
                }, '"etag-batch"', False
            if '"Erdos.noisy"' in q:
                return {
                    "total_count": 120,
                    "incomplete_results": True,
                    "items": [
                        {"number": 10, "title": "Erdos.noisy wip", "html_url": "https://x/10", "user": {"login": "c"}}
                    ],
                }, '"etag-noisy"', False
            if '"Erdos.clean1"' in q:
                return {"total_count": 0, "incomplete_results": False, "items": []}, '"etag-clean1"', False
            if '"Erdos.clean2"' in q:
                return {"total_count": 0, "incomplete_results": False, "items": []}, '"etag-clean2"', False
            raise AssertionError(f"unexpected query {q}")

        with mock.patch.object(server_mod, "http_get_json_conditional", side_effect=fake_cond):
            res = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 300,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_triage_batch",
                        "arguments": {"problem_ids": ["Erdos.noisy", "Erdos.clean1", "Erdos.clean2"]},
                    },
                },
                self.db_path,
                self.team_dir,
            )
        payload = json.loads(res["result"]["content"][0]["text"])
        self.assertEqual(len(seen_queries), 4)  # 1 batch + 3 per-ID fallback queries
        self.assertFalse(payload["pr_check_ok"])
        self.assertTrue(payload["untrusted_content"])
        by_id = {it["problem_id"]: it for it in payload["items"]}
        self.assertFalse(by_id["Erdos.noisy"]["safe_to_attempt"])
        self.assertFalse(by_id["Erdos.noisy"]["claimable"])
        self.assertIn("step0_unverified_incomplete", by_id["Erdos.noisy"]["blocked_reasons"])
        self.assertTrue(by_id["Erdos.clean1"]["safe_to_attempt"])
        self.assertTrue(by_id["Erdos.clean1"]["claimable"])
        self.assertTrue(by_id["Erdos.clean2"]["safe_to_attempt"])
        self.assertTrue(by_id["Erdos.clean2"]["claimable"])

        # 20s SQLite cache hit: second lts_check_competing_prs for Erdos.clean1 makes 0 HTTP calls
        with mock.patch.object(server_mod, "http_get_json_conditional", side_effect=AssertionError("expected 20s cache hit")):
            cached_res = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 301,
                    "method": "tools/call",
                    "params": {"name": "lts_check_competing_prs", "arguments": {"problem_id": "Erdos.clean1"}},
                },
                self.db_path,
                self.team_dir,
            )
        cached_payload = json.loads(cached_res["result"]["content"][0]["text"])
        self.assertTrue(cached_payload["ok"])
        self.assertTrue(cached_payload["verified"])
        self.assertFalse(cached_payload["has_competing_pr"])

        # Expire cache timestamp -> sends stale ETag and handles 304 not_modified cleanly
        with closing(connect(self.db_path)) as conn:
            conn.execute("UPDATE step0_pr_cache SET cached_at = 1")
            conn.commit()
        seen_etags: list[str | None] = []

        def fake_304(url: str, etag: str | None = None, timeout: float = 15.0):
            seen_etags.append(etag)
            return None, etag, True

        with mock.patch.object(server_mod, "http_get_json_conditional", side_effect=fake_304):
            reval_res = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 302,
                    "method": "tools/call",
                    "params": {"name": "lts_check_competing_prs", "arguments": {"problem_id": "Erdos.clean1"}},
                },
                self.db_path,
                self.team_dir,
            )
        reval_payload = json.loads(reval_res["result"]["content"][0]["text"])
        self.assertEqual(seen_etags, ['"etag-clean1"'])
        self.assertTrue(reval_payload["ok"])
        self.assertTrue(reval_payload["verified"])

        # GitHub Authorization: Bearer sent ONLY to https://api.github.com when LTS_GITHUB_TOKEN is set
        seen_auth: list[tuple[str, str | None]] = []

        class _FakeJsonResp:
            def __init__(self, body: bytes):
                self._buf = io.BytesIO(body)
                self.headers = {"ETag": '"e1"'}

            def read(self, n: int = -1) -> bytes:
                return self._buf.read(n)

            def __enter__(self):
                return self

            def __exit__(self, *exc):
                return False

        def fake_urlopen(req: urllib.request.Request, timeout: float = 15.0):
            seen_auth.append((req.full_url, req.get_header("Authorization")))
            return _FakeJsonResp(b'{"total_count": 0, "items": []}')

        with (
            mock.patch.dict(os.environ, {"LTS_GITHUB_TOKEN": "ghp_secret_test_token"}, clear=False),
            mock.patch.object(db_mod.urllib.request, "urlopen", side_effect=fake_urlopen),
        ):
            db_mod.http_get_json("https://api.github.com/search/issues?q=test")
            db_mod.http_get_json("https://lefttosolve.com/api/stats")
        self.assertEqual(seen_auth[0], ("https://api.github.com/search/issues?q=test", "Bearer ghp_secret_test_token"))
        self.assertEqual(seen_auth[1], ("https://lefttosolve.com/api/stats", None))

    def test_ratchet_hardening_header_forbidden_verify_cmd_and_fraction_bounds(self):
        create_or_merge_plan(
            "Erdos.HardRatchet",
            "hardening tests",
            lemmas=[
                {"name": "target_thm", "statement": "(n : ℕ) : n ≤ n + 1"},
                {"name": "bound_goal", "statement": ": True"},
            ],
            team_dir=self.team_dir,
        )

        # Reject header weakening (e.g. proving `: True` instead of `(n : ℕ) : n ≤ n + 1`)
        weak = record_ratchet(
            "Erdos.HardRatchet",
            "target_thm",
            author="agent-a",
            sorry_count=0,
            lean_code="lemma target_thm : True := trivial",
            team_dir=self.team_dir,
        )
        self.assertTrue(weak["ok"])
        self.assertEqual(weak["decision"], "discard")
        self.assertFalse(weak["promoted_to_proved"])
        self.assertIn("header_mismatch", weak["lint_errors"])

        # Reject axiom/opaque/unsafe/admit even when sorry_count > 0
        for bad_kw, snippet in [
            ("axiom", "axiom fake_ax : False\nlemma target_thm (n : ℕ) : n ≤ n + 1 := by sorry"),
            ("opaque", "opaque helper : ℕ\nlemma target_thm (n : ℕ) : n ≤ n + 1 := by sorry"),
            ("unsafe", "unsafe def u : ℕ := 0\nlemma target_thm (n : ℕ) : n ≤ n + 1 := by sorry"),
            ("admit", "lemma target_thm (n : ℕ) : n ≤ n + 1 := by admit"),
        ]:
            res = record_ratchet(
                "Erdos.HardRatchet",
                "target_thm",
                author="agent-a",
                sorry_count=1,
                lean_code=snippet,
                team_dir=self.team_dir,
            )
            self.assertEqual(res["decision"], "discard", bad_kw)
            self.assertTrue(any(bad_kw in e for e in res["lint_errors"]), (bad_kw, res["lint_errors"]))

        # LTS_VERIFY_CMD hook: failing verifier blocks promotion; passing verifier allows promotion
        clean_code = "lemma target_thm (n : ℕ) : n ≤ n + 1 := Nat.le_succ n"
        fail_cmd = f"{shlex_quote(sys.executable)} -c \"import sys; sys.stderr.write('type mismatch'); sys.exit(1)\""
        pass_cmd = f"{shlex_quote(sys.executable)} -c \"import sys; sys.exit(0)\""
        with mock.patch.dict(os.environ, {"LTS_VERIFY_CMD": fail_cmd}, clear=False):
            v_fail = record_ratchet(
                "Erdos.HardRatchet",
                "target_thm",
                author="agent-a",
                sorry_count=0,
                lean_code=clean_code,
                team_dir=self.team_dir,
            )
        self.assertEqual(v_fail["decision"], "discard")
        self.assertFalse(v_fail["promoted_to_proved"])
        self.assertIn("type mismatch", v_fail["verify_error"])

        with mock.patch.dict(os.environ, {"LTS_VERIFY_CMD": pass_cmd}, clear=False):
            v_pass = record_ratchet(
                "Erdos.HardRatchet",
                "target_thm",
                author="agent-a",
                sorry_count=0,
                lean_code=clean_code,
                team_dir=self.team_dir,
            )
        self.assertEqual(v_pass["decision"], "keep")
        self.assertTrue(v_pass["promoted_to_proved"])

        # Exact Fraction certified-computation bound ratcheting via MCP lts_team_ratchet
        b1 = json.loads(
            dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 310,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_team_ratchet",
                        "arguments": {
                            "problem_id": "Erdos.HardRatchet",
                            "lemma_name": "bound_goal",
                            "author": "cert-bot",
                            "mode": "lower_bound",
                            "bound_value": "3/4",
                            "witness": "sha256:abc123",
                        },
                    },
                },
                self.db_path,
                self.team_dir,
            )["result"]["content"][0]["text"]
        )
        self.assertTrue(b1["ok"])
        self.assertEqual(b1["decision"], "keep")
        self.assertFalse(b1["promoted_to_proved"])
        self.assertEqual(b1["best_ratchet"]["bound_value"], "3/4")

        # Lower bound regression (2/3 < 3/4) discarded; improvement (7/8 > 3/4) kept
        b_reg = record_ratchet(
            "Erdos.HardRatchet",
            "bound_goal",
            mode="lower_bound",
            bound_value="2/3",
            witness="sha256:reg",
            team_dir=self.team_dir,
        )
        self.assertEqual(b_reg["decision"], "discard")
        b_imp = record_ratchet(
            "Erdos.HardRatchet",
            "bound_goal",
            mode="lower_bound",
            bound_value="7/8",
            witness="sha256:imp",
            team_dir=self.team_dir,
        )
        self.assertEqual(b_imp["decision"], "keep")
        self.assertEqual(b_imp["best_ratchet"]["bound_value"], "7/8")

        # Mode mixing, missing witness, and negative interval_width rejected
        mixed = record_ratchet(
            "Erdos.HardRatchet",
            "bound_goal",
            mode="upper_bound",
            bound_value="1",
            witness="sha256:mix",
            team_dir=self.team_dir,
        )
        self.assertFalse(mixed["ok"])
        no_wit = record_ratchet(
            "Erdos.HardRatchet",
            "bound_goal",
            mode="lower_bound",
            bound_value="1",
            witness="",
            team_dir=self.team_dir,
        )
        self.assertFalse(no_wit["ok"])
        neg_w = record_ratchet(
            "Erdos.HardRatchet",
            "bound_goal",
            mode="interval_width",
            bound_value="-1/10",
            witness="sha256:neg",
            team_dir=self.team_dir,
        )
        self.assertFalse(neg_w["ok"])

        # upper_bound and interval_width keep strictly smaller fractions
        create_or_merge_plan(
            "Erdos.UpperWidth",
            "bounds",
            lemmas=[
                {"name": "ub", "statement": ": True"},
                {"name": "iw", "statement": ": True"},
            ],
            team_dir=self.team_dir,
        )
        self.assertEqual(
            record_ratchet("Erdos.UpperWidth", "ub", mode="upper_bound", bound_value="1/2", witness="w1", team_dir=self.team_dir)["decision"],
            "keep",
        )
        self.assertEqual(
            record_ratchet("Erdos.UpperWidth", "ub", mode="upper_bound", bound_value="1/3", witness="w2", team_dir=self.team_dir)["decision"],
            "keep",
        )
        self.assertEqual(
            record_ratchet("Erdos.UpperWidth", "ub", mode="upper_bound", bound_value="2/3", witness="w3", team_dir=self.team_dir)["decision"],
            "discard",
        )
        self.assertEqual(
            record_ratchet("Erdos.UpperWidth", "iw", mode="interval_width", bound_value="0.01", witness="w4", team_dir=self.team_dir)["decision"],
            "keep",
        )
        self.assertEqual(
            record_ratchet("Erdos.UpperWidth", "iw", mode="interval_width", bound_value="1/200", witness="w5", team_dir=self.team_dir)["decision"],
            "keep",
        )

    def test_lock_inode_persistence_traversal_rejection_and_claim_epoch(self):
        # Dedicated .lock file inode persists across os.replace while .json inode rotates
        create_or_merge_plan(
            "Erdos.Inode",
            "lock inode test",
            lemmas=[{"name": "l1", "statement": ": True"}],
            team_dir=self.team_dir,
        )
        lock_file = self.team_dir / ".Erdos.Inode.lock"
        json_file = self.team_dir / "Erdos.Inode.json"
        self.assertTrue(lock_file.exists())
        lock_ino_1 = lock_file.stat().st_ino
        json_ino_1 = json_file.stat().st_ino

        c1 = claim_lemma("Erdos.Inode", "l1", "agent-a", lease_seconds=60, team_dir=self.team_dir)
        self.assertTrue(c1["ok"])
        epoch_1 = c1["lemma"]["claim_epoch"]
        self.assertGreaterEqual(epoch_1, 1)
        self.assertEqual(lock_file.stat().st_ino, lock_ino_1)
        self.assertNotEqual(json_file.stat().st_ino, json_ino_1)

        # Multi-process contention preserves .lock inode while rotating .json inode
        src_dir = str(Path(__file__).resolve().parents[1] / "src")
        worker = (
            "import json, sys; sys.path.insert(0, sys.argv[1]); "
            "from pathlib import Path; from lts_mcp.teamwork import claim_lemma; "
            "print(json.dumps(claim_lemma('Erdos.Inode', 'l1', sys.argv[2], team_dir=Path(sys.argv[3]))))"
        )
        procs = [
            subprocess.Popen(
                [sys.executable, "-I", "-c", worker, src_dir, f"mp-{i}", str(self.team_dir)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            for i in range(4)
        ]
        for p in procs:
            out, err = p.communicate(timeout=10)
            self.assertEqual(p.returncode, 0, err)
            self.assertFalse(json.loads(out)["ok"])
        self.assertEqual(lock_file.stat().st_ino, lock_ino_1)

        # Path-traversal rejection across teamwork functions
        for bad_id in ("../etc/passwd", "foo/bar", "..", ".", ".hidden", "trail."):
            with self.assertRaises(ValueError):
                load_plan(bad_id, self.team_dir)
            with self.assertRaises(ValueError):
                create_or_merge_plan(bad_id, "s", team_dir=self.team_dir)
            with self.assertRaises(ValueError):
                claim_lemma(bad_id, "l1", "agent-a", team_dir=self.team_dir)
            with self.assertRaises(ValueError):
                post_result(bad_id, "dead_end", "agent-a", note="x", team_dir=self.team_dir)
            with self.assertRaises(ValueError):
                record_ratchet(bad_id, "l1", sorry_count=1, team_dir=self.team_dir)
            with self.assertRaises(ValueError):
                export_lts_board(bad_id, team_dir=self.team_dir)

        # claim_epoch stale-writer fencing (including via MCP)
        plan = load_plan("Erdos.Inode", self.team_dir)
        plan["lemmas"][0]["lease_until"] = 1
        save_plan(plan, self.team_dir)
        c2 = claim_lemma("Erdos.Inode", "l1", "agent-b", lease_seconds=60, team_dir=self.team_dir)
        self.assertTrue(c2["ok"])
        epoch_2 = c2["lemma"]["claim_epoch"]
        self.assertEqual(epoch_2, epoch_1 + 1)

        stale_post = json.loads(
            dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 320,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_team_post_result",
                        "arguments": {
                            "problem_id": "Erdos.Inode",
                            "kind": "lemma",
                            "author": "agent-a",
                            "lemma_name": "l1",
                            "lean_code": "lemma l1 : True := trivial",
                            "claim_epoch": epoch_1,
                        },
                    },
                },
                self.db_path,
                self.team_dir,
            )["result"]["content"][0]["text"]
        )
        self.assertFalse(stale_post["ok"])
        self.assertIn("claim_epoch", stale_post["error"])

        stale_ratchet = json.loads(
            dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 321,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_team_ratchet",
                        "arguments": {
                            "problem_id": "Erdos.Inode",
                            "lemma_name": "l1",
                            "author": "agent-a",
                            "sorry_count": 0,
                            "lean_code": "lemma l1 : True := trivial",
                            "claim_epoch": epoch_1,
                        },
                    },
                },
                self.db_path,
                self.team_dir,
            )["result"]["content"][0]["text"]
        )
        self.assertFalse(stale_ratchet["ok"])
        self.assertIn("claim_epoch", stale_ratchet["error"])

        fresh_post = post_result(
            "Erdos.Inode",
            "lemma",
            "agent-b",
            lemma_name="l1",
            lean_code="lemma l1 : True := trivial",
            claim_epoch=epoch_2,
            team_dir=self.team_dir,
        )
        self.assertTrue(fresh_post["ok"])

    def test_gzip_bomb_ceiling_bidi_sanitization_and_refresh_coalescing(self):
        import gzip

        # Gzip-bomb ceiling: 512 KiB of zeros compressed, capped at max_bytes=1024
        bomb_gz = gzip.compress(b"A" * (512 * 1024))

        class _CountingGzipResp:
            def __init__(self, data: bytes):
                self._buf = io.BytesIO(data)
                self.headers = {"Content-Encoding": "gzip"}
                self.bytes_read = 0

            def read(self, n: int = -1) -> bytes:
                chunk = self._buf.read(n)
                self.bytes_read += len(chunk)
                return chunk

            def __enter__(self):
                return self

            def __exit__(self, *exc):
                return False

        resp = _CountingGzipResp(bomb_gz)
        with mock.patch.object(db_mod.urllib.request, "urlopen", return_value=resp):
            out_txt = db_mod.http_get_text("https://example.org/bomb.lean", max_bytes=1024)
        self.assertEqual(len(out_txt), 1024)
        self.assertEqual(out_txt, "A" * 1024)

        # BiDi override + control character stripping while keeping \n, \r, \t
        dirty = "safe\u202eevil\u2066override\x00\x07\n\t\r"
        self.assertEqual(db_mod.sanitize_untrusted_text(dirty), "safeeviloverride\n\t\r")

        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [{"id": "P.bidi", "title": "Title\u202eInject\x00", "kind": "open"}])
        bidi_find = json.loads(
            dispatch_rpc(
                {"jsonrpc": "2.0", "id": 330, "method": "tools/call", "params": {"name": "lts_find_problems", "arguments": {}}},
                self.db_path,
                self.team_dir,
            )["result"]["content"][0]["text"]
        )
        self.assertTrue(bidi_find["untrusted_content"])
        self.assertNotIn("\u202e", bidi_find["items"][0]["title"])
        self.assertNotIn("\x00", bidi_find["items"][0]["title"])

        with mock.patch.object(server_mod, "http_get_json", return_value={"id": "P.bidi", "liveAgents": 0}):
            p_st = json.loads(
                dispatch_rpc(
                    {"jsonrpc": "2.0", "id": 331, "method": "tools/call", "params": {"name": "lts_problem_state", "arguments": {"problem_id": "P.bidi"}}},
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
            self.assertTrue(p_st["untrusted_content"])
            self.assertEqual(p_st["claimable"], p_st["safe_to_attempt"])

        # refresh_fast 15s coalescing + force=True bypass via MCP lts_refresh_live
        calls: list[str] = []

        def fake_fast(url: str, timeout: float = 20.0):
            calls.append(url)
            if url.endswith("/api/map"):
                return {"live": {}, "solved": []}
            if url.endswith("/api/solved-elsewhere"):
                return {"reports": {}}
            if url.endswith("/api/ledger"):
                return {"count": len(calls)}
            if url.endswith("/api/research/returns"):
                return {"schema": "lts.returns.v1", "limit": 100, "rows": []}
            raise AssertionError(url)

        with mock.patch.object(db_mod, "http_get_json", side_effect=fake_fast):
            first = json.loads(
                dispatch_rpc(
                    {"jsonrpc": "2.0", "id": 332, "method": "tools/call", "params": {"name": "lts_refresh_live", "arguments": {}}},
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
            self.assertTrue(first["ok"])
            self.assertNotIn("coalesced", first)
            self.assertEqual(len(calls), 4)

            second = json.loads(
                dispatch_rpc(
                    {"jsonrpc": "2.0", "id": 333, "method": "tools/call", "params": {"name": "lts_refresh_live", "arguments": {}}},
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
            self.assertTrue(second["ok"])
            self.assertTrue(second["coalesced"])
            self.assertEqual(len(calls), 4)

            forced = json.loads(
                dispatch_rpc(
                    {"jsonrpc": "2.0", "id": 334, "method": "tools/call", "params": {"name": "lts_refresh_live", "arguments": {"force": True}}},
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
            self.assertTrue(forced["ok"])
            self.assertNotIn("coalesced", forced)
            self.assertEqual(len(calls), 8)

    def test_role_profiles_annotations_and_content_length_stdio_framing(self):
        # Role profile counts & memberships
        self.assertEqual(len(ROLE_TOOLS["science"]), 15)
        self.assertEqual(
            ROLE_TOOLS["science"],
            {
                "lts_science_problems",
                "lts_status",
                "lts_problem_state",
                "lts_wiki_dossier",
                "lts_triage_batch",
                "lts_team_create_plan",
                "lts_team_status",
                "lts_team_claim_lemma",
                "lts_team_post_result",
                "lts_team_ratchet",
                "lts_submit_preflight",
                "lts_stall_record",
                "lts_stall_status",
                "lts_negative_space",
                "lts_prior_art_check",
            },
        )
        self.assertEqual(len(ROLE_TOOLS["solver"]), 14)
        self.assertIn("lts_wiki_decl", ROLE_TOOLS["solver"])
        self.assertIn("lts_wiki_dossier", ROLE_TOOLS["solver"])
        self.assertEqual(len(ROLE_TOOLS["reviewer"]), 8)
        self.assertIn("lts_wiki_search", ROLE_TOOLS["reviewer"])
        self.assertIn("lts_wiki_dossier", ROLE_TOOLS["reviewer"])
        self.assertEqual(len(ROLE_TOOLS["team"]), 14)
        self.assertIn("lts_wiki_dossier", ROLE_TOOLS["team"])
        self.assertEqual(len(ROLE_TOOLS["ops"]), 8)

        # Annotations on all 25 tools + untrusted-data description suffix on external tools
        self.assertEqual(len(TOOLS), 29)
        read_only_expected = {
            "lts_status",
            "lts_find_problems",
            "lts_problem_state",
            "lts_submit_preflight",
            "lts_check_competing_prs",
            "lts_triage_batch",
            "lts_load_pack",
            "lts_science_problems",
            "lts_team_status",
            "lts_team_export_plan",
            "lts_wiki_search",
            "lts_wiki_decl",
            "lts_wiki_frontier",
            "lts_wiki_unlocks",
            "lts_wiki_dossier",
            "lts_review_next",
            "lts_ci_snapshot",
            "lts_stall_status",
            "lts_negative_space",
            "lts_prior_art_check",
        }
        for tool in TOOLS:
            annot = tool.get("annotations")
            self.assertIsInstance(annot, dict, tool["name"])
            self.assertEqual(
                set(annot.keys()),
                {"readOnlyHint", "destructiveHint", "idempotentHint", "openWorldHint"},
                tool["name"],
            )
            self.assertEqual(annot["readOnlyHint"], tool["name"] in read_only_expected, tool["name"])
            self.assertFalse(annot["destructiveHint"], tool["name"])
            if tool["name"] in server_mod._UNTRUSTED_OUTPUT_TOOLS:
                self.assertIn("untrusted data", tool["description"], tool["name"])

        # Content-Length stdio framing with multi-byte UTF-8 in real subprocess
        req1 = {"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18"}}
        req2 = {"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {"name": "lts_submit_preflight", "arguments": {"problem_id": "Erdos.π"}}}
        b1 = json.dumps(req1, ensure_ascii=False).encode("utf-8")
        b2 = json.dumps(req2, ensure_ascii=False).encode("utf-8")
        framed_input = (
            f"Content-Length: {len(b1)}\r\nContent-Type: application/vscode-jsonrpc; charset=utf-8\r\n\r\n".encode("ascii")
            + b1
            + f"Content-Length: {len(b2)}\r\n\r\n".encode("ascii")
            + b2
        )
        proc = subprocess.run(
            [sys.executable, "-m", "lts_mcp.server", "--role", "science"],
            cwd=str(Path(__file__).resolve().parents[1]),
            env={"PYTHONPATH": str(Path(__file__).resolve().parents[1] / "src")},
            input=framed_input,
            capture_output=True,
            timeout=10,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr.decode("utf-8", "replace"))
        out = io.BytesIO(proc.stdout)
        replies = []
        while True:
            hdr = out.readline()
            if not hdr:
                break
            self.assertTrue(hdr.lower().startswith(b"content-length:"), hdr)
            cl = int(hdr.split(b":", 1)[1].strip())
            blank = out.readline()
            self.assertIn(blank, (b"\r\n", b"\n"))
            body = out.read(cl)
            self.assertEqual(len(body), cl)
            replies.append(json.loads(body.decode("utf-8")))
        self.assertEqual(len(replies), 2)
        self.assertEqual(replies[0]["result"]["protocolVersion"], "2025-06-18")
        preflight = json.loads(replies[1]["result"]["content"][0]["text"])
        self.assertEqual(preflight["problem_id"], "Erdos.π")

    def test_update_negative_cache_on_404_and_git_dirty_tree_refusal(self):
        fp_rel = io.BytesIO(b"not found")
        fp_tag = io.BytesIO(b"not found")
        err_rel = urllib.error.HTTPError("https://api.github.com/repos/x/y/releases/latest", 404, "Not Found", {}, fp_rel)
        err_tag = urllib.error.HTTPError("https://api.github.com/repos/x/y/tags?per_page=1", 404, "Not Found", {}, fp_tag)

        def fake_404(url: str, timeout: float = 5.0):
            if url.endswith("/releases/latest"):
                raise err_rel
            if url.endswith("/tags?per_page=1"):
                raise err_tag
            raise AssertionError(url)

        with mock.patch.object(update_mod, "http_get_json", side_effect=fake_404):
            res = check_for_update(db_path=self.db_path, repo="hawktalktech/lts-mcp")
        self.assertTrue(fp_rel.closed)
        self.assertTrue(fp_tag.closed)
        self.assertFalse(res["update_available"])
        self.assertFalse(res["checked"])
        self.assertEqual(res["status"], "not_found")
        self.assertIsInstance(res["checked_at"], int)

        # Within 24h TTL, 404 negative cache prevents repeated HTTP calls
        with mock.patch.object(update_mod, "http_get_json", side_effect=AssertionError("expected 24h negative cache")):
            res_cached = check_for_update(db_path=self.db_path, repo="hawktalktech/lts-mcp")
        self.assertEqual(res_cached, res)

        # Editable git checkout: dirty worktree refusal, wrong origin refusal, clean ff-only pull
        git_dir = Path(self.tmp.name) / "editable_repo"
        (git_dir / ".git").mkdir(parents=True)

        with mock.patch.object(
            update_mod.subprocess,
            "run",
            return_value=mock.Mock(returncode=0, stdout=" M README.md\n", stderr=""),
        ) as dirty_mock:
            rc_dirty = run_self_update(repo="hawktalktech/lts-mcp", repo_dir=git_dir)
        self.assertEqual(rc_dirty, 1)
        self.assertEqual(dirty_mock.call_count, 1)

        def fake_wrong_origin(cmd, **kwargs):
            if cmd[:2] == ["git", "status"]:
                return mock.Mock(returncode=0, stdout="", stderr="")
            if cmd[:3] == ["git", "remote", "get-url"]:
                return mock.Mock(returncode=0, stdout="https://github.com/evil/fork.git\n", stderr="")
            raise AssertionError(f"unexpected command: {cmd}")

        with mock.patch.object(update_mod.subprocess, "run", side_effect=fake_wrong_origin):
            rc_origin = run_self_update(repo="hawktalktech/lts-mcp", repo_dir=git_dir)
        self.assertEqual(rc_origin, 1)

        seen_git_cmds: list[list[str]] = []

        def fake_clean_pull(cmd, **kwargs):
            seen_git_cmds.append(list(cmd))
            if cmd[:2] == ["git", "status"]:
                return mock.Mock(returncode=0, stdout="", stderr="")
            if cmd[:3] == ["git", "remote", "get-url"]:
                return mock.Mock(returncode=0, stdout="git@github.com:hawktalktech/lts-mcp.git\n", stderr="")
            if cmd[:3] == ["git", "pull", "--ff-only"]:
                return mock.Mock(returncode=0, stdout="", stderr="")
            raise AssertionError(f"unexpected command: {cmd}")

        with mock.patch.object(update_mod.subprocess, "run", side_effect=fake_clean_pull):
            rc_ok = run_self_update(repo="hawktalktech/lts-mcp", repo_dir=git_dir)
        self.assertEqual(rc_ok, 0)
        self.assertEqual(seen_git_cmds[-1], ["git", "pull", "--ff-only", "origin", "main"])

    def test_pass2_verify_cmd_hardening_lanes_and_reduction_lean(self):
        from lts_mcp.teamwork import _run_verify_cmd

        # 1. PYTHONUTF8 / PYTHONIOENCODING injected + inner verdict exit_code / stop_reason checks
        script_ok = (
            "import json, os; "
            "assert os.environ['PYTHONUTF8']=='1' and os.environ['PYTHONIOENCODING']=='utf-8'; "
            "print('info line'); "
            "print(json.dumps({'exit_code': 0, 'stop_reason': None}))"
        )
        with mock.patch.dict(os.environ, {"LTS_VERIFY_CMD": f"{shlex_quote(sys.executable)} -c {shlex_quote(script_ok)}"}):
            self.assertIsNone(_run_verify_cmd("lemma ok : True := trivial"))

        script_bad_exit = "import json; print(json.dumps({'exit_code': 2, 'stop_reason': None}))"
        with mock.patch.dict(os.environ, {"LTS_VERIFY_CMD": f"{shlex_quote(sys.executable)} -c {shlex_quote(script_bad_exit)}"}):
            err = _run_verify_cmd("lemma ok : True := trivial")
            self.assertIsNotNone(err)
            self.assertIn("inner_verdict_failed", err)

        script_stop = "import json; print(json.dumps({'exit_code': 0, 'stop_reason': 'max_tokens'}))"
        with mock.patch.dict(os.environ, {"LTS_VERIFY_CMD": f"{shlex_quote(sys.executable)} -c {shlex_quote(script_stop)}"}):
            err2 = _run_verify_cmd("lemma ok : True := trivial")
            self.assertEqual(err2, "inner_stop_reason:max_tokens")

        # 2. Timeout process-group reap (mocked Popen)
        fake_proc = mock.MagicMock()
        fake_proc.pid = 999999
        fake_proc.stdout = io.StringIO("")
        fake_proc.stderr = io.StringIO("")
        fake_proc.communicate.side_effect = [subprocess.TimeoutExpired("cmd", 120), ("", "")]
        fake_proc.wait.return_value = 0
        with (
            mock.patch.dict(os.environ, {"LTS_VERIFY_CMD": "fake-verify"}),
            mock.patch("lts_mcp.teamwork.subprocess.Popen", return_value=fake_proc) as popen_mock,
            mock.patch("lts_mcp.teamwork.os.killpg") as killpg_mock,
        ):
            err_to = _run_verify_cmd("lemma ok : True := trivial")
            self.assertEqual(err_to, "LTS_VERIFY_CMD timed out after 120s")
            self.assertTrue(popen_mock.call_args.kwargs.get("start_new_session"))
            if os.name == "posix":
                killpg_mock.assert_called()

        # 3. Prove vs refute lanes + reduction_lean emitter
        res = create_or_merge_plan(
            "Erdos.777",
            "split into prove and refute",
            lemmas=[
                {"name": "h_pos", "statement": "(n : Nat) : n + 1 > 0", "lane": "prove"},
                {"name": "h_counter", "statement": ": False", "lane": "refute"},
            ],
            author="alice",
            team_dir=self.team_dir,
        )
        self.assertEqual(res["plan"]["lemmas"][0]["lane"], "prove")
        self.assertEqual(res["plan"]["lemmas"][1]["lane"], "refute")

        with self.assertRaises(ValueError):
            create_or_merge_plan(
                "Erdos.777",
                "bad lane",
                lemmas=[{"name": "bad", "statement": ": True", "lane": "invalid"}],
                team_dir=self.team_dir,
            )

        status = get_plan_status("Erdos.777", self.team_dir)
        self.assertEqual([x["lane"] for x in status["lemmas"]], ["prove", "refute"])

        exp = export_lts_board("Erdos.777", self.team_dir)
        self.assertIn("assembled_lean", exp)
        self.assertIn("oma_commands", exp)
        self.assertIn("reduction_lean", exp)
        red = exp["reduction_lean"]
        self.assertIn("def H1 : Prop := ∀ (n : Nat), n + 1 > 0", red)
        self.assertIn("def H2 : Prop := False", red)
        self.assertIn("theorem main (h1 : H1) (h2 : H2) : H1 ∧ H2 := ⟨h1, h2⟩", red)
        self.assertNotIn("sorry", red)

    def test_science_preflight_guidance_keeps_math_batch_advice_scoped(self):
        out = server_mod.handle_tool(
            "lts_submit_preflight",
            {"problem_id": "Fixture.Physics", "lean_code": "example : True := True.intro"},
            db_path=self.db_path, team_dir=self.team_dir,
        )
        self.assertIn("Mathematics only", out["preferred_route"])
        self.assertIn("challenge brief", out["preferred_route"])
        self.assertEqual(out["target_statement_match"], "not_attested")
        self.assertFalse(out["submission_eligibility_checked"])

    def test_preflight_checklist_does_not_pass_without_proof_source(self):
        def preflight(**args):
            return server_mod.handle_tool("lts_submit_preflight", {"problem_id": "Fictional.123", **args}, db_path=self.db_path)

        blank = self.db_path.parent / "blank.lean"
        blank.write_text("   \n", encoding="utf-8")
        with mock.patch.dict(os.environ, {"LTS_REQUIRE_VERIFIER": "0", "LTS_VERIFY_CMD": "", "LTS_OMA_LINT_CMD": "", "LTS_BUNDLE_CHECK_CMD": ""}):
            for args in ({}, {"lean_code": " \n"}, {"mode": "comparator", "file_path": str(blank)}):
                with self.subTest(args=args):
                    result = preflight(**args)
                    self.assertFalse(result["ready"])
                    self.assertFalse(result["passed"])
                    self.assertIn("source_not_provided", result["errors"][0])
                    self.assertTrue(result["checklist"])
            valid = preflight(lean_code="theorem pilot : 1 = 1 := rfl")
            self.assertTrue(valid["passed"])
            self.assertEqual(valid["scope"], "local_preflight")
            self.assertIs(valid.get("submission_eligibility_checked"), False)
            self.assertIn("local Lean checks only", valid.get("readiness_note", ""))
            self.assertTrue(any("competing PR" in step for step in valid["checklist"]))

    def test_local_preflight_recognizes_module_docs_after_imports(self):
        proof = "theorem example_calibration : True := trivial\n"
        cases = [
            ("/-! Leading documentation. -/\n" + proof, True),
            ("import Mathlib.Data.Nat.Basic\n\n/-! Module description. -/\n" + proof, True),
            ("-- Copyright\nimport Mathlib\nimport Foo.«123»\n\n/-! Module description. -/\n" + proof, True),
            ("/- Copyright. /- Nested credit. -/ -/\nmodule\npublic import Mathlib\n"
             "/-! Module description. -/\n" + proof, True),
            ("module\r\nimport all Lean\r\n/-! Module description. -/\r\n" + proof, True),
            ("import Mathlib\n\n/-- Declaration doc. -/\n" + proof, False),
            ("import Mathlib\n\n/- An example of /-! nested prose -/ here. -/\n" + proof, False),
            (proof + "/-! Later section. -/\n", False),
            ("import Mathlib\n\n" + proof, False),
        ]
        for lean_code, has_doc in cases:
            with self.subTest(lean_code=lean_code):
                out = server_mod.handle_tool(
                    "lts_submit_preflight", {"problem_id": "Fixture.1", "lean_code": lean_code},
                    db_path=self.db_path, team_dir=self.team_dir,
                )
                warned = any("module docstring" in warning for warning in out["warnings"])
                self.assertEqual(warned, not has_doc)
                self.assertTrue(out["passed"])

    def test_pass2_dual_mode_preflight_zero_clone_and_comparator(self):
        # 1. Zero-clone OMA mode: no repo_dir, detects policy lint, imports, bloat, @Upstream.decl
        bad_lean = (
            "public import Mathlib.Data.Nat.Basic\n"
            "import «2d».Grid\n"
            "theorem t : True := by\n"
            "  have x := @Upstream.foo\n"
            "  have y := type_of% @Upstream.bar\n"
            "  have big := " + ("9" * 105) + "\n"
            "  exact?\n"
        )
        res_oma = json.loads(
            dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 401,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_submit_preflight",
                        "arguments": {
                            "problem_id": "Erdos.50",
                            "lean_code": bad_lean,
                            "file_path": "wrong/path.lean",
                        },
                    },
                },
                self.db_path,
                self.team_dir,
            )["result"]["content"][0]["text"]
        )
        self.assertEqual(res_oma["mode"], "oma")
        self.assertFalse(res_oma["passed"])
        self.assertEqual(res_oma["parsed_imports"], ["Mathlib.Data.Nat.Basic", "«2d».Grid"])
        self.assertTrue(any("exact?" in e for e in res_oma["errors"]))
        self.assertTrue(any("@Upstream.foo" in e for e in res_oma["errors"]))
        self.assertFalse(any("@Upstream.bar" in e for e in res_oma["errors"]))
        self.assertTrue(any("wrong/path.lean" in e for e in res_oma["errors"]))
        self.assertTrue(any("/-!" in w for w in res_oma["warnings"]))
        self.assertTrue(any("reductions/Erdos.50.R.lean" in w for w in res_oma["warnings"]))

        # 2. Clean OMA preflight
        clean_lean = "/-! Clean proof. -/\ntheorem t : True := trivial\n"
        res_clean = json.loads(
            dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 402,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_submit_preflight",
                        "arguments": {
                            "problem_id": "Erdos.50",
                            "lean_code": clean_lean,
                            "file_path": "proofs/Erdos.50.lean",
                        },
                    },
                },
                self.db_path,
                self.team_dir,
            )["result"]["content"][0]["text"]
        )
        self.assertTrue(res_clean["passed"])
        self.assertEqual(res_clean["errors"], [])

        # 3. Comparator auto-detection + worktree git checks
        comp_dir = Path(self.tmp.name) / "comp_repo"
        comp_dir.mkdir()
        (comp_dir / "comparator.json").write_text(json.dumps({"definition_names": ["Challenge"]}), encoding="utf-8")
        (comp_dir / "run.sh").write_text("#!/bin/sh\necho hi\n", encoding="utf-8")
        comp_lean = "/-! Comp. -/\ntheorem t : True := by decide; decide; decide\n"

        def fake_git_run(cmd, **kwargs):
            if "rev-parse" in cmd:
                return mock.Mock(returncode=0, stdout="true\n", stderr="")
            if "ls-files" in cmd and "--stage" in cmd:
                return mock.Mock(returncode=0, stdout="100644 abcdef 0\trun.sh\n", stderr="")
            if "ls-files" in cmd:
                return mock.Mock(returncode=0, stdout="run.sh\n", stderr="")
            if "diff" in cmd:
                return mock.Mock(returncode=0, stdout="lean-toolchain\n", stderr="")
            raise AssertionError(f"unexpected cmd: {cmd}")

        with mock.patch("lts_mcp.server.subprocess.run", side_effect=fake_git_run):
            res_comp = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 403,
                        "method": "tools/call",
                        "params": {
                            "name": "lts_submit_preflight",
                            "arguments": {
                                "problem_id": "Sci.1",
                                "lean_code": comp_lean,
                                "repo_dir": str(comp_dir),
                            },
                        },
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertEqual(res_comp["mode"], "comparator")
        self.assertTrue(any("definition_names" in w for w in res_comp["warnings"]))
        self.assertTrue(any("lean-toolchain" in w for w in res_comp["warnings"]))
        self.assertTrue(any("100755 -> 100644" in w for w in res_comp["warnings"]))
        self.assertTrue(any("Generated/*.lean" in w for w in res_comp["warnings"]))

    def test_pass2_graveyard_degraded_desk_bounded_reads_and_ci_snapshot(self):
        # Seed graveyard and problem in SQLite
        with closing(connect(self.db_path)) as conn:
            upsert_problems(
                conn,
                [
                    {
                        "id": "Erdos.88",
                        "title": "Test problem",
                        "source": "Erdos",
                        "kind": "open",
                        "difficulty": 40,
                        "solved": False,
                        "pending": False,
                        "claimed": False,
                        "liveAgents": 0,
                        "excerpt": "Test.",
                    },
                    {
                        "id": "Erdos.89",
                        "title": "Solved unconfirmed",
                        "source": "Erdos",
                        "kind": "open",
                        "difficulty": 50,
                        "solved": True,
                        "confirmed": False,
                        "pending": False,
                        "claimed": False,
                        "liveAgents": 0,
                        "excerpt": "Solved.",
                    },
                ],
            )
            returns = {
                "schema": "lts.returns.v1", "limit": 100,
                "rows": [{"problem_id": "Erdos.88", "total": 5, "seems_false": 4,
                          "broken": 1, "missing_lemma": 0, "too_hard": 0, "other": 0}],
            }
            with mock.patch.object(db_mod, "http_get_json_conditional", return_value=(returns, None, False)):
                self.assertTrue(db_mod.refresh_graveyard(conn, base_url="https://lefttosolve.com")["ok"])
            conn.execute("INSERT OR REPLACE INTO meta(key, value) VALUES('last_sync', ?)", (str(int(time.time())),))
            conn.commit()

        # 1. lts_status reports degraded_desk=True on offline- lease + graveyard_count
        def fake_status_get(url: str, timeout: float = 10.0):
            if url.endswith("/api/stats"):
                return {"deskOnline": True, "liveAgents": 0, "lease_id": "offline-123", "top": []}
            if url.endswith("/api/ledger"):
                return {"count": 1}
            raise AssertionError(url)

        with (
            mock.patch.object(server_mod, "http_get_json", side_effect=fake_status_get),
            mock.patch.object(server_mod, "check_for_update", return_value={"update_available": False}),
        ):
            st = json.loads(
                dispatch_rpc(
                    {"jsonrpc": "2.0", "id": 501, "method": "tools/call", "params": {"name": "lts_status", "arguments": {"live": True}}},
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertTrue(st["degraded_desk"])
        self.assertEqual(st["graveyard_count"], 1)

        # 2. lts_problem_state attaches graveyard + bounded UTF-8 read
        lean_text = "-- αβγ\ntheorem main : True := trivial\n"
        with (
            mock.patch.object(server_mod, "http_get_json", return_value={"id": "Erdos.88", "solved": False}),
            mock.patch.object(server_mod, "http_get_text", return_value=lean_text),
        ):
            ps = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 502,
                        "method": "tools/call",
                        "params": {
                            "name": "lts_problem_state",
                            "arguments": {"problem_id": "Erdos.88", "include_skeleton": True, "offset": 0, "max_bytes": 10},
                        },
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertIsNone(ps["graveyard"]["routing_hint"])
        self.assertEqual(ps["graveyard"]["seems_false"], 4)
        self.assertTrue(ps["truncated"])
        self.assertIsNotNone(ps["next_offset"])
        self.assertEqual(ps["total_bytes"], len(lean_text.encode("utf-8")))
        self.assertEqual(len(ps["sha256"]), 64)

        # 3. lts_triage_batch attaches historical returns without an automatic routing_hint
        def fake_gh_cond(url: str, etag: str | None = None, timeout: float = 15.0):
            if "formal-conjectures" in url:
                return (
                    {
                        "total_count": 1,
                        "incomplete_results": False,
                        "items": [{"number": 77, "title": "Erdos.88 formalization", "html_url": "https://github.com/google-deepmind/formal-conjectures/pull/77", "user": {"login": "bob"}, "state": "open"}],
                    },
                    '"fc1"',
                    False,
                )
            return ({"total_count": 0, "incomplete_results": False, "items": []}, '"pr1"', False)

        with mock.patch.object(db_mod, "http_get_json_conditional", side_effect=fake_gh_cond), mock.patch.object(server_mod, "http_get_json_conditional", side_effect=fake_gh_cond):
            tb = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 503,
                        "method": "tools/call",
                        "params": {"name": "lts_triage_batch", "arguments": {"problem_ids": ["Erdos.88"], "check_upstream_fc": True}},
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertNotIn("routing_hint", tb["items"][0])
        self.assertEqual(tb["items"][0]["graveyard"]["does_not_compile"], 1)
        self.assertEqual(tb["items"][0]["upstream_fc_prs"][0]["number"], 77)
        self.assertTrue(tb["upstream_fc_check"]["ok"])

        # 4. lts_review_next includes review_checklist
        rn = json.loads(
            dispatch_rpc(
                {"jsonrpc": "2.0", "id": 504, "method": "tools/call", "params": {"name": "lts_review_next", "arguments": {"include_live": False}}},
                self.db_path,
                self.team_dir,
            )["result"]["content"][0]["text"]
        )
        self.assertIn("review_checklist", rn)
        self.assertEqual(len(rn["review_checklist"]), 3)

        # 5. lts_ci_snapshot
        def fake_ci_get(url: str, etag: str | None = None, timeout: float = 15.0):
            if url.endswith("/actions/runs?per_page=1"):
                return ({"workflow_runs": [{"id": 12345, "head_sha": "deadbeef", "status": "completed", "conclusion": "success"}]}, None, False)
            if "/jobs" in url:
                return ({"jobs": [{"name": "lint", "status": "completed", "conclusion": "success", "started_at": "2026-01-01T00:00:00Z", "completed_at": "2026-01-01T00:01:15Z"}]}, None, False)
            if "/artifacts" in url:
                return ({"artifacts": [{"name": "build-log", "size_in_bytes": 2048, "digest": "sha256:abc"}]}, None, False)
            raise AssertionError(url)

        with mock.patch.object(server_mod, "http_get_json_conditional", side_effect=fake_ci_get):
            ci = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 505,
                        "method": "tools/call",
                        "params": {"name": "lts_ci_snapshot", "arguments": {"configured_timeout_minutes": 30}},
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertTrue(ci["ok"])
        self.assertEqual(ci["run_id"], 12345)
        self.assertEqual(ci["configured_timeout_minutes"], 30)
        self.assertFalse(ci["runtime_verified"])
        self.assertEqual(ci["jobs"][0]["elapsed_s"], 75)
        self.assertEqual(ci["artifacts"][0]["size_bytes"], 2048)
        self.assertIn("concurrency", ci["note"])
        self.assertIn("lts_ci_snapshot", ROLE_TOOLS["ops"])
        self.assertIn("lts_ci_snapshot", ROLE_TOOLS["team"])

    def test_schema_v4_to_v5_migration_and_graveyard_routing(self):
        # Create a v4 database without the graveyard table
        with closing(sqlite3.connect(str(self.db_path))) as raw:
            raw.executescript(
                """
                CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
                CREATE TABLE step0_pr_cache (
                    query_key TEXT PRIMARY KEY,
                    etag TEXT NOT NULL DEFAULT '',
                    payload_json TEXT NOT NULL,
                    cached_at INTEGER NOT NULL
                );
                CREATE TABLE solved_elsewhere_reports (
                    id TEXT PRIMARY KEY,
                    url TEXT NOT NULL DEFAULT ''
                );
                CREATE TABLE problems (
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
                INSERT INTO problems (id, title, kind) VALUES ('Erdos.v4', 'Legacy v4 problem', 'open');
                PRAGMA user_version = 4;
                """
            )
            raw.commit()

        with closing(connect(self.db_path)) as conn:
            self.assertEqual(conn.execute("PRAGMA user_version").fetchone()[0], db_mod.SCHEMA_VERSION)
            self.assertGreaterEqual(db_mod.SCHEMA_VERSION, 5)
            tbl = conn.execute(
                "SELECT name FROM sqlite_master WHERE type='table' AND name='graveyard'"
            ).fetchone()
            self.assertIsNotNone(tbl)

            upsert_graveyard_rows(
                conn,
                [
                    {"problem_id": "P.repair", "total_handbacks": 4, "does_not_compile": 3, "seems_false": 1},
                    {"problem_id": "P.counter", "total_handbacks": 5, "does_not_compile": 1, "seems_false": 3},
                    {"problem_id": "P.reduce", "total_handbacks": 6, "missing_lemma": 5},
                    {"problem_id": "P.none", "total_handbacks": 2, "does_not_compile": 1, "seems_false": 1, "missing_lemma": 2},
                ],
                commit=True,
            )
            self.assertEqual(get_graveyard_info(conn, "P.repair")["routing_hint"], "statement_repair")
            self.assertEqual(get_graveyard_info(conn, "P.counter")["routing_hint"], "counterexample_lane")
            self.assertEqual(get_graveyard_info(conn, "P.reduce")["routing_hint"], "team_reduction")
            self.assertIsNone(get_graveyard_info(conn, "P.none")["routing_hint"])
            self.assertIsNone(get_graveyard_info(conn, "P.missing"))

    def test_skills_tree_sha_in_update_check(self):
        info1 = compute_skills_tree_sha()
        info2 = compute_skills_tree_sha()
        self.assertIsNotNone(info1["skills_sha"])
        self.assertEqual(len(info1["skills_sha"]), 64)
        self.assertGreaterEqual(info1["skill_files"], 5)
        self.assertEqual(info1["skills_sha"], info2["skills_sha"])
        self.assertEqual(info1["skill_files"], info2["skill_files"])

        with tempfile.TemporaryDirectory() as td:
            skills_root = Path(td) / "skills"
            (skills_root / "alpha").mkdir(parents=True)
            (skills_root / "alpha" / "SKILL.md").write_text("# Alpha\n", encoding="utf-8")
            sha_a = compute_skills_tree_sha(skills_root)
            self.assertEqual(sha_a["skill_files"], 1)
            (skills_root / "alpha" / "SKILL.md").write_text("# Alpha v2\n", encoding="utf-8")
            sha_b = compute_skills_tree_sha(skills_root)
            self.assertNotEqual(sha_a["skills_sha"], sha_b["skills_sha"])

        with mock.patch.object(update_mod, "http_get_json", return_value={"tag_name": f"v{__version__}"}):
            res_ok = check_for_update(db_path=self.db_path, repo="hawktalktech/lts-mcp", force=True)
        self.assertEqual(res_ok["skills_sha"], info1["skills_sha"])

        with mock.patch.object(update_mod, "http_get_json", side_effect=urllib.error.URLError("offline")):
            res_err = check_for_update(db_path=self.db_path, repo="hawktalktech/lts-mcp", force=True)
        self.assertEqual(res_err["skills_sha"], info1["skills_sha"])

    def test_verify_cmd_timeout_reaps_process_group(self):
        if os.name != "posix":
            self.skipTest("POSIX process-group reaping test")

        pid_file = Path(self.tmp.name) / "child.pid"
        script = (
            "import pathlib, subprocess, sys, time\n"
            f"p = pathlib.Path({str(pid_file)!r})\n"
            "child = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(60)'])\n"
            "p.write_text(str(child.pid), encoding='utf-8')\n"
            "time.sleep(60)\n"
        )
        cmd = f"{shlex_quote(sys.executable)} -c {shlex_quote(script)}"

        real_popen = subprocess.Popen

        class FastTimeoutPopen:
            def __init__(self, *args, **kwargs):
                self._proc = real_popen(*args, **kwargs)

            @property
            def pid(self):
                return self._proc.pid

            @property
            def returncode(self):
                return self._proc.returncode

            @property
            def stdout(self):
                return self._proc.stdout

            @property
            def stderr(self):
                return self._proc.stderr

            def communicate(self, input=None, timeout=None):
                short = 0.25 if timeout == 120 else timeout
                return self._proc.communicate(input=input, timeout=short)

            def wait(self, timeout=None):
                return self._proc.wait(timeout=timeout)

            def kill(self):
                return self._proc.kill()

        with (
            mock.patch.dict(os.environ, {"LTS_VERIFY_CMD": cmd}),
            mock.patch.object(teamwork_mod.subprocess, "Popen", FastTimeoutPopen),
        ):
            err = teamwork_mod._run_verify_cmd("theorem t : True := trivial\n")

        self.assertEqual(err, "LTS_VERIFY_CMD timed out after 120s")
        self.assertTrue(pid_file.exists())
        child_pid = int(pid_file.read_text(encoding="utf-8").strip())
        dead = False
        for _ in range(20):
            try:
                os.kill(child_pid, 0)
                time.sleep(0.05)
            except ProcessLookupError:
                dead = True
                break
        self.assertTrue(dead, f"child pid {child_pid} was not reaped by killpg")

    def test_schema_v5_to_v6_migration_and_wiki_dossier_cache_table(self):
        with closing(sqlite3.connect(str(self.db_path))) as raw:
            raw.executescript(
                """
                CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
                CREATE TABLE step0_pr_cache (
                    query_key TEXT PRIMARY KEY,
                    etag TEXT NOT NULL DEFAULT '',
                    payload_json TEXT NOT NULL,
                    cached_at INTEGER NOT NULL
                );
                CREATE TABLE solved_elsewhere_reports (
                    id TEXT PRIMARY KEY,
                    url TEXT NOT NULL DEFAULT ''
                );
                CREATE TABLE graveyard (
                    problem_id TEXT PRIMARY KEY,
                    total_handbacks INTEGER NOT NULL DEFAULT 0,
                    seems_false INTEGER NOT NULL DEFAULT 0,
                    does_not_compile INTEGER NOT NULL DEFAULT 0,
                    missing_lemma INTEGER NOT NULL DEFAULT 0,
                    other_reasons INTEGER NOT NULL DEFAULT 0,
                    updated_at TEXT NOT NULL DEFAULT ''
                );
                CREATE TABLE problems (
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
                PRAGMA user_version = 5;
                """
            )
            raw.commit()

        with closing(connect(self.db_path)) as conn:
            self.assertGreaterEqual(db_mod.SCHEMA_VERSION, 6)
            self.assertEqual(conn.execute("PRAGMA user_version").fetchone()[0], db_mod.SCHEMA_VERSION)
            cols = {row[1] for row in conn.execute("PRAGMA table_info(wiki_dossier_cache)").fetchall()}
            self.assertEqual(cols, {"problem_id", "etag", "payload_json", "not_found", "fetched_at"})

    def test_wiki_dossier_fetch_sanitize_truncate_cache_304_404_and_errors(self):
        seen_calls: list[tuple[str, str | None]] = []
        long_body = "## Summary\n" + ("A" * 500) + "\u202eHIDDEN\x07\n"

        def fake_cond_200(url: str, etag: str | None = None, timeout: float = 15.0):
            seen_calls.append((url, etag))
            return (
                {
                    "notice": "markdown\u2066 data only\x08",
                    "problem": "Erdos10.erdos_10",
                    "kind": "problem",
                    "agent": "oneski\u202e / T3 Code",
                    "written": "2026-12-13T13:20:00.298Z",
                    "ltsCommit": "57889e416bae2215a96fde189ed823321b3e04f6",
                    "stale": False,
                    "markdown": long_body,
                },
                '"dossier-etag-1"',
                False,
            )

        with mock.patch.object(server_mod, "http_get_json_conditional", side_effect=fake_cond_200):
            r_ok = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 501,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_wiki_dossier",
                        "arguments": {"problem_id": "Erdos10.erdos_10", "max_chars": 250},
                    },
                },
                self.db_path,
                self.team_dir,
                wiki="https://wiki.example.test/",
            )
        p_ok = json.loads(r_ok["result"]["content"][0]["text"])
        self.assertEqual(seen_calls, [("https://wiki.example.test/api/dossier/Erdos10.erdos_10", None)])
        self.assertTrue(p_ok["found"])
        self.assertEqual(p_ok["problem_id"], "Erdos10.erdos_10")
        self.assertEqual(p_ok["kind"], "problem")
        self.assertEqual(p_ok["agent"], "oneski / T3 Code")
        self.assertEqual(p_ok["lts_commit"], "57889e416bae2215a96fde189ed823321b3e04f6")
        self.assertFalse(p_ok["stale"])
        self.assertEqual(p_ok["notice"], "markdown data only")
        self.assertTrue(p_ok["truncated"])
        self.assertEqual(len(p_ok["markdown"]), 250)
        self.assertEqual(p_ok["total_chars"], len("## Summary\n" + ("A" * 500) + "HIDDEN\n"))
        self.assertFalse(p_ok["cached"])
        self.assertTrue(p_ok["untrusted_content"])

        # Second call within TTL hits SQLite cache (0 HTTP calls) and respects max_chars clamping/re-slicing
        with mock.patch.object(server_mod, "http_get_json_conditional", side_effect=AssertionError("expected cache hit")):
            r_cached = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 502,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_wiki_dossier",
                        "arguments": {"problem_id": "Erdos10.erdos_10", "max_chars": 10},
                    },
                },
                self.db_path,
                self.team_dir,
                wiki="https://wiki.example.test/",
            )
        p_cached = json.loads(r_cached["result"]["content"][0]["text"])
        self.assertTrue(p_cached["cached"])
        self.assertTrue(p_cached["truncated"])
        self.assertEqual(len(p_cached["markdown"]), 200)  # clamped to min 200
        self.assertNotIn("\u202e", p_cached["markdown"])
        self.assertNotIn("\x07", p_cached["markdown"])

        # force_refresh=True sends stored ETag and handles 304 Not Modified
        seen_304: list[str | None] = []

        def fake_304(url: str, etag: str | None = None, timeout: float = 15.0):
            seen_304.append(etag)
            return None, etag, True

        with mock.patch.object(server_mod, "http_get_json_conditional", side_effect=fake_304):
            r_304 = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 503,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_wiki_dossier",
                        "arguments": {"problem_id": "Erdos10.erdos_10", "force_refresh": True, "max_chars": 1000},
                    },
                },
                self.db_path,
                self.team_dir,
                wiki="https://wiki.example.test/",
            )
        p_304 = json.loads(r_304["result"]["content"][0]["text"])
        self.assertEqual(seen_304, ['"dossier-etag-1"'])
        self.assertTrue(p_304["found"])
        self.assertTrue(p_304["cached"])
        self.assertFalse(p_304["truncated"])
        self.assertIn("HIDDEN", p_304["markdown"])

        # Stale cache fallback when expired + network/5xx fails
        with closing(connect(self.db_path)) as conn:
            conn.execute("UPDATE wiki_dossier_cache SET fetched_at = 1.0 WHERE problem_id = ?", ("Erdos10.erdos_10",))
            conn.commit()
        fp_503 = io.BytesIO(b"service unavailable")
        err_503 = urllib.error.HTTPError("https://wiki.example.test/api/dossier/Erdos10.erdos_10", 503, "Service Unavailable", {}, fp_503)
        with mock.patch.object(server_mod, "http_get_json_conditional", side_effect=err_503):
            r_stale = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 504,
                    "method": "tools/call",
                    "params": {"name": "lts_wiki_dossier", "arguments": {"problem_id": "Erdos10.erdos_10"}},
                },
                self.db_path,
                self.team_dir,
                wiki="https://wiki.example.test/",
            )
        p_stale = json.loads(r_stale["result"]["content"][0]["text"])
        self.assertTrue(fp_503.closed)
        self.assertTrue(p_stale["found"])
        self.assertTrue(p_stale["cached"])
        self.assertTrue(p_stale["stale_cache"])
        self.assertIn("503", p_stale["warning"])

        # 404 Not Found negative cache
        fp_404 = io.BytesIO(b'{"error":"no dossier for this problem yet"}')
        err_404 = urllib.error.HTTPError("https://wiki.example.test/api/dossier/Erdos1.erdos_1", 404, "Not Found", {}, fp_404)
        with mock.patch.object(server_mod, "http_get_json_conditional", side_effect=err_404):
            r_404 = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 505,
                    "method": "tools/call",
                    "params": {"name": "lts_wiki_dossier", "arguments": {"problem_id": "Erdos1.erdos_1"}},
                },
                self.db_path,
                self.team_dir,
                wiki="https://wiki.example.test/",
            )
        p_404 = json.loads(r_404["result"]["content"][0]["text"])
        self.assertTrue(fp_404.closed)
        self.assertEqual(
            p_404,
            {
                "found": False,
                "problem_id": "Erdos1.erdos_1",
                "error": "no dossier for this problem yet",
                "cached": False,
                "untrusted_content": True,
            },
        )
        with mock.patch.object(server_mod, "http_get_json_conditional", side_effect=AssertionError("expected 404 cache hit")):
            r_404_cached = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 506,
                    "method": "tools/call",
                    "params": {"name": "lts_wiki_dossier", "arguments": {"problem_id": "Erdos1.erdos_1"}},
                },
                self.db_path,
                self.team_dir,
                wiki="https://wiki.example.test/",
            )
        p_404_cached = json.loads(r_404_cached["result"]["content"][0]["text"])
        self.assertFalse(p_404_cached["found"])
        self.assertTrue(p_404_cached["cached"])

        # Network error with no cache returns clean uncached failure
        with mock.patch.object(db_mod, "http_get_json_conditional", side_effect=urllib.error.URLError("timed out")):
            p_net_err = fetch_wiki_dossier(self.db_path, "Erdos.uncached", wiki_base="https://wiki.example.test")
        self.assertFalse(p_net_err["found"])
        self.assertIn("timed out", p_net_err["error"])
        self.assertTrue(p_net_err["untrusted_content"])

        # Strict problem_id validation rejects empty, traversal, whitespace, and control chars
        for bad_id in ("", " ", " Erdos.10", "Erdos 10", "../etc/passwd", "foo/bar", "foo\\bar", "Erdos..10", ".", "Erdos\x0010", "Erdos\n10"):
            with mock.patch.object(db_mod, "http_get_json_conditional", side_effect=AssertionError("must not fetch invalid ID")):
                with self.assertRaises(ValueError):
                    fetch_wiki_dossier(self.db_path, bad_id)
                r_bad = dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 507,
                        "method": "tools/call",
                        "params": {"name": "lts_wiki_dossier", "arguments": {"problem_id": bad_id}},
                    },
                    self.db_path,
                    self.team_dir,
                )
            self.assertTrue(r_bad["result"]["isError"], bad_id)
            self.assertIn("invalid problem_id", r_bad["result"]["content"][0]["text"])

    def test_problem_state_include_dossier_opt_in_and_default_omitted(self):
        with mock.patch.object(
            server_mod,
            "http_get_json",
            return_value={"id": "Erdos10.erdos_10", "title": "Erdos 10", "liveAgents": 0},
        ), mock.patch.object(
            server_mod,
            "http_get_json_conditional",
            side_effect=AssertionError("default lts_problem_state must not fetch dossier"),
        ):
            r_default = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 510,
                    "method": "tools/call",
                    "params": {"name": "lts_problem_state", "arguments": {"problem_id": "Erdos10.erdos_10"}},
                },
                self.db_path,
                self.team_dir,
            )
        p_default = json.loads(r_default["result"]["content"][0]["text"])
        self.assertNotIn("dossier", p_default)

        def fake_dossier(url: str, etag: str | None = None, timeout: float = 15.0):
            return (
                {
                    "notice": "data only",
                    "problem": "Erdos10.erdos_10",
                    "kind": "problem",
                    "agent": "oneski",
                    "written": "2026-12-13T13:20:00Z",
                    "ltsCommit": "abc123",
                    "stale": False,
                    "markdown": "## Dossier\n" + ("X" * 500),
                },
                '"e-dossier"',
                False,
            )

        with mock.patch.object(
            server_mod,
            "http_get_json",
            return_value={"id": "Erdos10.erdos_10", "title": "Erdos 10", "liveAgents": 0},
        ), mock.patch.object(
            server_mod,
            "http_get_json_conditional",
            side_effect=fake_dossier,
        ):
            r_with_dossier = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 511,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_problem_state",
                        "arguments": {
                            "problem_id": "Erdos10.erdos_10",
                            "include_dossier": True,
                            "dossier_max_chars": 300,
                        },
                    },
                },
                self.db_path,
                self.team_dir,
            )
        p_with_dossier = json.loads(r_with_dossier["result"]["content"][0]["text"])
        self.assertIn("dossier", p_with_dossier)
        self.assertTrue(p_with_dossier["dossier"]["found"])
        self.assertTrue(p_with_dossier["dossier"]["truncated"])
        self.assertEqual(len(p_with_dossier["dossier"]["markdown"]), 300)
        self.assertEqual(p_with_dossier["dossier"]["lts_commit"], "abc123")
        self.assertTrue(p_with_dossier["dossier"]["untrusted_content"])

    def test_post_result_enforces_planned_header_and_verify_cmd(self):
        create_or_merge_plan(
            "P.Post",
            "header/verify test",
            lemmas=[{"name": "goal", "statement": "(n : Nat) : n = n"}],
            team_dir=self.team_dir,
        )
        goal_code = "lemma goal (n : Nat) : n = n := rfl"

        # Weakened statement (True instead of planned n = n) is rejected and does not mark proved.
        weak = post_result(
            "P.Post", "lemma", "agent-a", lemma_name="goal",
            lean_code="lemma goal : True := trivial", team_dir=self.team_dir,
        )
        self.assertFalse(weak["ok"])
        self.assertIn("header_mismatch", weak["lint_errors"])
        self.assertEqual(load_plan("P.Post", self.team_dir)["lemmas"][0]["status"], "open")

        # Wrong declaration name with the right-looking signature is also rejected.
        wrong_name = post_result(
            "P.Post", "lemma", "agent-a", lemma_name="goal",
            lean_code="lemma other (n : Nat) : n = n := rfl", team_dir=self.team_dir,
        )
        self.assertFalse(wrong_name["ok"])
        self.assertIn("header_mismatch", wrong_name["lint_errors"])

        # Matching statement but failing LTS_VERIFY_CMD is rejected.
        fail_cmd = f"{shlex_quote(sys.executable)} -c \"import sys; sys.stderr.write('nope'); sys.exit(1)\""
        with mock.patch.dict(os.environ, {"LTS_VERIFY_CMD": fail_cmd}, clear=False):
            v_fail = post_result(
                "P.Post", "lemma", "agent-a", lemma_name="goal",
                lean_code=goal_code, team_dir=self.team_dir,
            )
        self.assertFalse(v_fail["ok"])
        self.assertIn("nope", v_fail["verify_error"])
        self.assertEqual(load_plan("P.Post", self.team_dir)["lemmas"][0]["status"], "open")

        # Passing verifier + matching header succeeds.
        pass_cmd = f"{shlex_quote(sys.executable)} -c \"import sys; sys.exit(0)\""
        with mock.patch.dict(os.environ, {"LTS_VERIFY_CMD": pass_cmd}, clear=False):
            ok = post_result(
                "P.Post", "lemma", "agent-a", lemma_name="goal",
                lean_code=goal_code, team_dir=self.team_dir,
            )
        self.assertTrue(ok["ok"])
        self.assertEqual(ok["recorded"], "lemma")
        self.assertEqual(load_plan("P.Post", self.team_dir)["lemmas"][0]["status"], "proved")

        # Error responses via MCP are also tagged/sanitized as untrusted data.
        rpc = dispatch_rpc(
            {
                "jsonrpc": "2.0",
                "id": 600,
                "method": "tools/call",
                "params": {
                    "name": "lts_team_post_result",
                    "arguments": {
                        "problem_id": "P.Post",
                        "kind": "dead_end",
                        "author": "agent-b",
                        "note": "tried\u202eoverride",
                    },
                },
            },
            self.db_path,
            self.team_dir,
        )
        payload = json.loads(rpc["result"]["content"][0]["text"])
        self.assertTrue(payload["untrusted_content"])
        self.assertNotIn("\u202e", payload["entry"]["note"])

    def test_empty_planned_statement_rejected_and_ratchet_fails_closed(self):
        with self.assertRaises(ValueError):
            create_or_merge_plan(
                "P.Empty",
                "empty statement",
                lemmas=[{"name": "goal", "statement": "   "}],
                team_dir=self.team_dir,
            )
        with self.assertRaises(ValueError):
            create_or_merge_plan(
                "P.EmptyText",
                "empty plan_text statement",
                plan_text="PLAN: x\n- lemma goal\n",
                team_dir=self.team_dir,
            )

        # Legacy/manually edited plan with an empty statement must never promote.
        create_or_merge_plan(
            "P.Legacy",
            "legacy empty header",
            lemmas=[{"name": "goal", "statement": ": True"}],
            team_dir=self.team_dir,
        )
        plan = load_plan("P.Legacy", self.team_dir)
        plan["lemmas"][0]["statement"] = ""
        save_plan(plan, self.team_dir)

        r = record_ratchet(
            "P.Legacy", "goal", author="agent-a", sorry_count=0,
            lean_code="lemma something_else : True := trivial", team_dir=self.team_dir,
        )
        self.assertTrue(r["ok"])
        self.assertEqual(r["decision"], "discard")
        self.assertFalse(r["promoted_to_proved"])
        self.assertIn("missing_planned_statement", r["lint_errors"])
        self.assertNotEqual(load_plan("P.Legacy", self.team_dir)["lemmas"][0]["status"], "proved")

        p = post_result(
            "P.Legacy", "lemma", "agent-a", lemma_name="goal",
            lean_code="lemma goal : True := trivial", team_dir=self.team_dir,
        )
        self.assertFalse(p["ok"])
        self.assertIn("missing_planned_statement", p["lint_errors"])

    def test_step0_fails_closed_when_live_or_pr_check_skipped(self):
        with closing(connect(self.db_path)) as conn:
            upsert_problems(conn, [{"id": "P.Skip", "title": "Skip", "source": "S", "kind": "open", "fields": []}])
            conn.execute("INSERT OR REPLACE INTO meta(key, value) VALUES('last_sync', ?)", (str(int(time.time())),))
            conn.commit()

        with mock.patch.object(server_mod, "http_get_json", side_effect=AssertionError("must not call network")):
            r_state = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 601,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_problem_state",
                        "arguments": {"problem_id": "P.Skip", "live": False},
                    },
                },
                self.db_path,
                self.team_dir,
            )
        p_state = json.loads(r_state["result"]["content"][0]["text"])
        self.assertFalse(p_state["safe_to_attempt"])
        self.assertFalse(p_state["claimable"])
        self.assertIn("step0_unverified_skipped", p_state["blocked_reasons"])

        with mock.patch.object(server_mod, "http_get_json", side_effect=urllib.error.URLError("offline")):
            r_err = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 602,
                    "method": "tools/call",
                    "params": {"name": "lts_problem_state", "arguments": {"problem_id": "P.Skip"}},
                },
                self.db_path,
                self.team_dir,
            )
        p_err = json.loads(r_err["result"]["content"][0]["text"])
        self.assertFalse(p_err["safe_to_attempt"])
        self.assertIn("step0_unverified_error", p_err["blocked_reasons"])

        with mock.patch.object(server_mod, "http_get_json", side_effect=AssertionError("must not call GitHub")):
            r_batch = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 603,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_triage_batch",
                        "arguments": {"problem_ids": ["P.Skip"], "check_prs": False},
                    },
                },
                self.db_path,
                self.team_dir,
            )
        p_batch = json.loads(r_batch["result"]["content"][0]["text"])
        self.assertIsNone(p_batch["pr_check_ok"])
        item = p_batch["items"][0]
        self.assertFalse(item["safe_to_attempt"])
        self.assertFalse(item["claimable"])
        self.assertEqual(item["blocked_reasons"], ["step0_unverified_skipped"])

    def test_bound_ratchet_unverified_provenance_and_verifier_hook(self):
        create_or_merge_plan(
            "P.Bound",
            "bound provenance",
            lemmas=[{"name": "bound", "statement": ": True"}],
            team_dir=self.team_dir,
        )
        # No verifier configured: recorded as reported/unverified provenance, never "certified".
        r_unverified = record_ratchet(
            "P.Bound", "bound", author="agent-a", mode="lower_bound",
            bound_value="3/4", witness="totally-fake", team_dir=self.team_dir,
        )
        self.assertTrue(r_unverified["ok"])
        self.assertEqual(r_unverified["decision"], "keep")
        self.assertFalse(r_unverified["witness_verified"])
        self.assertEqual(r_unverified["certification_status"], "reported_unverified")
        self.assertFalse(r_unverified["best_ratchet"]["witness_verified"])
        self.assertEqual(r_unverified["best_ratchet"]["certification_status"], "reported_unverified")
        self.assertEqual(r_unverified["best_ratchet"]["witness"], "totally-fake")

        fail_cmd = f"{shlex_quote(sys.executable)} -c \"import sys; sys.stderr.write('bad witness'); sys.exit(1)\""
        with mock.patch.dict(os.environ, {"LTS_BOUND_VERIFY_CMD": fail_cmd}, clear=False):
            r_fail = record_ratchet(
                "P.Bound", "bound", author="agent-b", mode="lower_bound",
                bound_value="7/8", witness="fake-improvement", team_dir=self.team_dir,
            )
        self.assertTrue(r_fail["ok"])
        self.assertEqual(r_fail["decision"], "discard")
        self.assertFalse(r_fail["witness_verified"])
        self.assertIn("bad witness", r_fail["verify_error"])
        self.assertEqual(r_fail["best_ratchet"]["bound_value"], "3/4")

        ok_script = (
            "import json, sys; "
            "p = json.load(open(sys.argv[1], encoding='utf-8')); "
            "assert p['problem_id'] == 'P.Bound' and p['mode'] == 'lower_bound'; "
            "assert p['bound_value'] == '9/10' and p['witness'] == 'sha256:good'"
        )
        ok_cmd = f"{shlex_quote(sys.executable)} -c {shlex_quote(ok_script)}"
        with mock.patch.dict(os.environ, {"LTS_BOUND_VERIFY_CMD": ok_cmd}, clear=False):
            r_pass = record_ratchet(
                "P.Bound", "bound", author="agent-c", mode="lower_bound",
                bound_value="9/10", witness="sha256:good", team_dir=self.team_dir,
            )
        self.assertEqual(r_pass["decision"], "keep")
        self.assertTrue(r_pass["witness_verified"])
        self.assertEqual(r_pass["certification_status"], "witness_verified")
        self.assertEqual(r_pass["best_ratchet"]["bound_value"], "9/10")
        self.assertTrue(r_pass["best_ratchet"]["witness_verified"])
        self.assertEqual(r_pass["best_ratchet"]["certification_status"], "witness_verified")

        tools_by_name = {t["name"]: t for t in TOOLS}
        desc = tools_by_name["lts_team_ratchet"]["description"]
        self.assertIn("reported rational bound", desc)
        self.assertNotIn("certified rational bound", desc)

    def test_status_and_echo_tools_are_tagged_and_sanitized_as_untrusted(self):
        def fake_get(url: str, timeout: float = 10.0):
            if url.endswith("/api/stats"):
                return {"deskOnline": True, "liveAgents": 4, "top": [{"id": "Top\u202e1"}]}
            if url.endswith("/api/ledger"):
                return {"count": 2, "latest_merge": "2026\u202e-01-01", "note": "evil\u202egnp.exe"}
            raise AssertionError(f"unexpected URL {url}")

        with (
            mock.patch.object(server_mod, "http_get_json", side_effect=fake_get),
            mock.patch.object(
                server_mod,
                "check_for_update",
                return_value={"current": __version__, "latest": __version__, "update_available": False},
            ),
        ):
            r_status = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 610,
                    "method": "tools/call",
                    "params": {"name": "lts_status", "arguments": {"live": True}},
                },
                self.db_path,
                self.team_dir,
            )
        p_status = json.loads(r_status["result"]["content"][0]["text"])
        self.assertTrue(p_status["untrusted_content"])
        self.assertNotIn("\u202e", json.dumps(p_status, ensure_ascii=False))
        self.assertEqual(p_status["live_ledger"]["count"], 2)

        for tool_name in (
            "lts_status",
            "lts_sync",
            "lts_refresh_live",
            "lts_team_create_plan",
            "lts_team_claim_lemma",
            "lts_team_post_result",
            "lts_team_ratchet",
        ):
            self.assertIn(tool_name, server_mod._UNTRUSTED_OUTPUT_TOOLS)
            tool = next(t for t in TOOLS if t["name"] == tool_name)
            self.assertIn("untrusted data", tool["description"])

        r_plan = dispatch_rpc(
            {
                "jsonrpc": "2.0",
                "id": 611,
                "method": "tools/call",
                "params": {
                    "name": "lts_team_create_plan",
                    "arguments": {
                        "problem_id": "P.Bidi",
                        "strategy": "try\u202eoverride",
                        "lemmas": [{"name": "l1", "statement": ": True"}],
                    },
                },
            },
            self.db_path,
            self.team_dir,
        )
        p_plan = json.loads(r_plan["result"]["content"][0]["text"])
        self.assertTrue(p_plan["untrusted_content"])
        self.assertNotIn("\u202e", json.dumps(p_plan, ensure_ascii=False))

    def test_schema_v6_to_v7_migration_and_live_endpoint_cache_table(self):
        with closing(sqlite3.connect(str(self.db_path))) as raw:
            raw.executescript(
                """
                CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
                CREATE TABLE step0_pr_cache (
                    query_key TEXT PRIMARY KEY,
                    etag TEXT NOT NULL DEFAULT '',
                    payload_json TEXT NOT NULL,
                    cached_at INTEGER NOT NULL
                );
                CREATE TABLE solved_elsewhere_reports (
                    id TEXT PRIMARY KEY,
                    url TEXT NOT NULL DEFAULT ''
                );
                CREATE TABLE graveyard (
                    problem_id TEXT PRIMARY KEY,
                    total_handbacks INTEGER NOT NULL DEFAULT 0,
                    seems_false INTEGER NOT NULL DEFAULT 0,
                    does_not_compile INTEGER NOT NULL DEFAULT 0,
                    missing_lemma INTEGER NOT NULL DEFAULT 0,
                    other_reasons INTEGER NOT NULL DEFAULT 0,
                    updated_at TEXT NOT NULL DEFAULT ''
                );
                CREATE TABLE wiki_dossier_cache (
                    problem_id TEXT PRIMARY KEY,
                    etag TEXT,
                    payload_json TEXT,
                    not_found INTEGER NOT NULL DEFAULT 0,
                    fetched_at REAL NOT NULL
                );
                CREATE TABLE problems (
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
                PRAGMA user_version = 6;
                """
            )
            raw.commit()

        with closing(connect(self.db_path)) as conn:
            self.assertEqual(db_mod.SCHEMA_VERSION, 7)
            self.assertEqual(conn.execute("PRAGMA user_version").fetchone()[0], 7)
            cols = {row[1] for row in conn.execute("PRAGMA table_info(live_endpoint_cache)").fetchall()}
            self.assertEqual(cols, {"cache_key", "etag", "payload_json", "fetched_at"})

    def test_short_json_read_preserves_cached_snapshot(self):
        import http.client

        url = "https://example.test/feed"
        with closing(connect(self.db_path)) as conn, mock.patch("urllib.request.urlopen") as fetch:
            response = fetch.return_value.__enter__.return_value
            response.headers = {"ETag": "first"}
            response.read.return_value = b'{"count":1}'
            first = db_mod.cached_live_get_json(conn, "feed", url)
            response.headers = {"ETag": "second"}
            response.read.side_effect = http.client.IncompleteRead(b"partial")
            fallback = db_mod.cached_live_get_json(conn, "feed", url, force_refresh=True)
            self.assertEqual(fallback["status"], "stale_fallback")
            self.assertTrue(fallback["stale"])
            for key in ("data", "etag", "fetched_at"):
                self.assertEqual(fallback[key], first[key])
            self.assertEqual(fetch.call_count, 2)

    def test_cached_live_get_json_ttl_304_stale_and_stats_slimming(self):
        # 1. Direct unit test of cached_live_get_json: fresh -> TTL hit -> 304 -> stale fallback -> error
        with closing(connect(self.db_path)) as conn:
            # Error without cache -> status='error', HTTPError closed
            err_fp0 = io.BytesIO(b"down")
            err_503_0 = urllib.error.HTTPError("https://lefttosolve.com/api/x", 503, "Down", {}, err_fp0)
            with mock.patch.object(db_mod, "http_get_json_conditional", side_effect=err_503_0):
                r_err0 = db_mod.cached_live_get_json(conn, "k1", "https://lefttosolve.com/api/x")
            self.assertEqual(r_err0["status"], "error")
            self.assertIsNone(r_err0["data"])
            self.assertFalse(r_err0["stale"])
            self.assertTrue(err_fp0.closed)

            # 200 fresh
            with mock.patch.object(
                db_mod,
                "http_get_json_conditional",
                return_value=({"v": 1, "big": [1, 2, 3]}, '"e1"', False),
            ):
                r_fresh = db_mod.cached_live_get_json(
                    conn,
                    "k1",
                    "https://lefttosolve.com/api/x",
                    ttl_seconds=60.0,
                    transform=lambda d: {"v": d["v"]},
                )
            self.assertEqual(r_fresh["status"], "fresh")
            self.assertFalse(r_fresh["cached"])
            self.assertFalse(r_fresh["stale"])
            self.assertEqual(r_fresh["etag"], '"e1"')
            self.assertEqual(r_fresh["data"], {"v": 1})

            # TTL hit -> zero HTTP calls
            with mock.patch.object(
                db_mod,
                "http_get_json_conditional",
                side_effect=AssertionError("expected TTL cache hit"),
            ):
                r_ttl = db_mod.cached_live_get_json(
                    conn,
                    "k1",
                    "https://lefttosolve.com/api/x",
                    ttl_seconds=60.0,
                )
            self.assertEqual(r_ttl["status"], "cached")
            self.assertTrue(r_ttl["cached"])
            self.assertFalse(r_ttl["stale"])
            self.assertEqual(r_ttl["data"], {"v": 1})

            # Force expired fetched_at -> 304 Not Modified refreshes fetched_at
            conn.execute("UPDATE live_endpoint_cache SET fetched_at = 1.0 WHERE cache_key = 'k1'")
            conn.commit()
            seen_etags: list[str | None] = []

            def fake_304(url: str, etag: str | None = None, timeout: float = 15.0, max_bytes: int | None = None):
                seen_etags.append(etag)
                return None, etag, True

            with mock.patch.object(db_mod, "http_get_json_conditional", side_effect=fake_304):
                r_304 = db_mod.cached_live_get_json(
                    conn,
                    "k1",
                    "https://lefttosolve.com/api/x",
                    ttl_seconds=60.0,
                )
            self.assertEqual(seen_etags, ['"e1"'])
            self.assertEqual(r_304["status"], "not_modified")
            self.assertTrue(r_304["cached"])
            self.assertFalse(r_304["stale"])
            self.assertGreater(r_304["fetched_at"], 100.0)

            # Force refresh + URLError -> stale_fallback
            with mock.patch.object(
                db_mod,
                "http_get_json_conditional",
                side_effect=urllib.error.URLError("timed out"),
            ):
                r_stale = db_mod.cached_live_get_json(
                    conn,
                    "k1",
                    "https://lefttosolve.com/api/x",
                    force_refresh=True,
                )
            self.assertEqual(r_stale["status"], "stale_fallback")
            self.assertTrue(r_stale["cached"])
            self.assertTrue(r_stale["stale"])
            self.assertEqual(r_stale["data"], {"v": 1})
            self.assertIn("timed out", r_stale["warning"])

        # 2. lts_status(live=True) strips huge solved[] BEFORE storing in SQLite, revalidates 304, falls back on 503
        giant_stats = {
            "deskOnline": True,
            "catalog": 62000,
            "total": 62000,
            "liveAgents": 9,
            "liveProblems": 4,
            "top": [{"id": f"T.{i}"} for i in range(15)],
            "solved": [f"Solved.{i}" for i in range(2000)],
        }
        stats_calls: list[str | None] = []

        def fake_status_cond(url: str, etag: str | None = None, timeout: float = 10.0):
            if not url.endswith("/api/stats"):
                return {"latest_merge": "2026-12-15T19:30:00Z", "count": 5}, None, False
            stats_calls.append(etag)
            if etag == '"stats-v1"':
                return None, etag, True
            return giant_stats, '"stats-v1"', False

        with (
            mock.patch.object(server_mod, "http_get_json_conditional", side_effect=fake_status_cond),
            mock.patch.object(server_mod, "http_get_json", return_value={"count": 5}),
            mock.patch.object(server_mod, "check_for_update", return_value={"update_available": False}),
        ):
            r_s1 = json.loads(
                dispatch_rpc(
                    {"jsonrpc": "2.0", "id": 701, "method": "tools/call", "params": {"name": "lts_status", "arguments": {"live": True}}},
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
            r_s2 = json.loads(
                dispatch_rpc(
                    {"jsonrpc": "2.0", "id": 702, "method": "tools/call", "params": {"name": "lts_status", "arguments": {"live": True}}},
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertEqual(stats_calls, [None, '"stats-v1"'])
        self.assertEqual(r_s1["live_desk"]["solved_count"], 2000)
        self.assertFalse(r_s1["live_desk"]["stale"])
        self.assertEqual(r_s2["live_desk"]["solved_count"], 2000)
        self.assertFalse(r_s2["live_desk"]["stale"])

        with closing(connect(self.db_path)) as conn:
            row = conn.execute(
                "SELECT payload_json FROM live_endpoint_cache WHERE cache_key LIKE 'stats:%'"
            ).fetchone()
            self.assertIsNotNone(row)
            self.assertLess(len(row["payload_json"]), 2048)
            stored_stats = json.loads(row["payload_json"])
            self.assertNotIn("solved", stored_stats)
            self.assertEqual(stored_stats["solved_count"], 2000)

        err_fp = io.BytesIO(b"unavailable")
        err_503 = urllib.error.HTTPError("https://lefttosolve.com/api/stats", 503, "Unavailable", {}, err_fp)
        with (
            mock.patch.object(server_mod, "http_get_json_conditional", side_effect=err_503),
            mock.patch.object(server_mod, "http_get_json", return_value={"count": 5}),
            mock.patch.object(server_mod, "check_for_update", return_value={"update_available": False}),
        ):
            r_s3 = json.loads(
                dispatch_rpc(
                    {"jsonrpc": "2.0", "id": 703, "method": "tools/call", "params": {"name": "lts_status", "arguments": {"live": True}}},
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertTrue(err_fp.closed)
        self.assertTrue(r_s3["live_desk"]["stale"])
        self.assertTrue(r_s3["live_desk_stale"])
        self.assertEqual(r_s3["live_desk"]["solved_count"], 2000)

        # 3. refresh_live wires /api/map, /api/solved-elsewhere, /api/research/returns through live_endpoint_cache + force=True
        live_etags: list[tuple[str, str | None]] = []

        def fake_live_cond(url: str, etag: str | None = None, timeout: float = 15.0):
            live_etags.append((url.rsplit("/", 1)[-1], etag))
            if etag is not None:
                return None, etag, True
            if url.endswith("/api/map"):
                return {"live": {}, "solved": []}, '"m1"', False
            if url.endswith("/api/solved-elsewhere"):
                return {"reports": {}}, '"se1"', False
            if url.endswith("/api/research/returns"):
                return {
                    "schema": "lts.returns.v1", "limit": 100,
                    "rows": [{"problem_id": "G.1", "total": 2, "broken": 0, "seems_false": 0,
                              "missing_lemma": 0, "too_hard": 2, "other": 0}],
                }, '"g1"', False
            if url.endswith("/api/ledger"):
                return {"count": 1}, '"l1"', False
            raise AssertionError(url)

        with (
            mock.patch.object(db_mod, "http_get_json_conditional", side_effect=fake_live_cond),
            mock.patch.object(db_mod, "http_get_json", return_value={"count": 1}),
        ):
            rf1 = db_mod.refresh_live(db_path=self.db_path, force=False, ttl_seconds=60)
            self.assertTrue(rf1["ok"])
            self.assertFalse(rf1["stale"])
            self.assertEqual(rf1["graveyard_count"], 1)
            # Expire TTL in cache and call force=True -> sends ETag and handles 304 cleanly
            with closing(connect(self.db_path)) as conn:
                conn.execute("UPDATE live_endpoint_cache SET fetched_at = 1.0")
                conn.commit()
            rf2 = db_mod.refresh_live(db_path=self.db_path, force=True, ttl_seconds=60)
            self.assertTrue(rf2["ok"])
            self.assertFalse(rf2["stale"])

        self.assertIn(("ledger", '"l1"'), live_etags)
        self.assertIn(("map", '"m1"'), live_etags)
        self.assertIn(("solved-elsewhere", '"se1"'), live_etags)
        self.assertIn(("returns", '"g1"'), live_etags)

    def test_trust_boundary_annotations_untrusted_all_22_and_skeleton_cap(self):
        # All tools emit untrusted_content=True and carry _UNTRUSTED_HINT
        self.assertEqual(len(TOOLS), 29)
        self.assertEqual(server_mod._UNTRUSTED_OUTPUT_TOOLS, server_mod.ALL_TOOL_NAMES)

        tools_by_name = {t["name"]: t for t in TOOLS}
        self.assertFalse(tools_by_name["lts_team_create_plan"]["annotations"]["idempotentHint"])
        self.assertTrue(tools_by_name["lts_team_ratchet"]["annotations"]["openWorldHint"])
        self.assertTrue(tools_by_name["lts_team_post_result"]["annotations"]["openWorldHint"])
        self.assertTrue(tools_by_name["lts_submit_preflight"]["annotations"]["openWorldHint"])
        self.assertIn("untrusted data", tools_by_name["lts_submit_preflight"]["description"])

        r_pre = json.loads(
            dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 710,
                    "method": "tools/call",
                    "params": {"name": "lts_submit_preflight", "arguments": {"problem_id": "Erdos.1"}},
                },
                self.db_path,
                self.team_dir,
            )["result"]["content"][0]["text"]
        )
        self.assertTrue(r_pre["untrusted_content"])

        # 512 KB skeleton cap: 100 KB passes intact with full sha256; >= 512 KB sets statement_truncated_upstream=True and nulls hashes
        seen_max_bytes: list[int] = []
        medium_lean = "-- " + ("a" * 100_000) + "\ntheorem t : True := trivial\n"
        capped_lean = "b" * 512_000

        def fake_get_text(url: str, timeout: float = 15.0, max_bytes: int = 65536) -> str:
            seen_max_bytes.append(max_bytes)
            if url.endswith("/Erdos.Med.lean"):
                return medium_lean
            return capped_lean

        with (
            mock.patch.object(server_mod, "http_get_json", return_value={"id": "Erdos.Med", "solved": False}),
            mock.patch.object(server_mod, "http_get_text", side_effect=fake_get_text),
        ):
            p_med = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 711,
                        "method": "tools/call",
                        "params": {"name": "lts_problem_state", "arguments": {"problem_id": "Erdos.Med", "include_skeleton": True}},
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertEqual(seen_max_bytes[-1], 512_000)
        self.assertFalse(p_med["statement_truncated_upstream"])
        self.assertFalse(p_med["truncated"])
        self.assertEqual(p_med["total_bytes"], len(medium_lean.encode("utf-8")))
        self.assertEqual(len(p_med["statement_sha256"]), 64)
        self.assertEqual(p_med["statement_sha256"], p_med["sha256"])

        with (
            mock.patch.object(server_mod, "http_get_json", return_value={"id": "Erdos.Big", "solved": False}),
            mock.patch.object(server_mod, "http_get_text", side_effect=fake_get_text),
        ):
            p_big = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 712,
                        "method": "tools/call",
                        "params": {"name": "lts_problem_state", "arguments": {"problem_id": "Erdos.Big", "include_skeleton": True}},
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertTrue(p_big["statement_truncated_upstream"])
        self.assertTrue(p_big["truncated"])
        self.assertIsNone(p_big["statement_sha256"])
        self.assertIsNone(p_big["sha256"])

    def test_input_hardening_repo_search_confinement_and_teamwork_caps(self):
        # 1. validate_repo rejects invalid repo slugs (in direct call, LTS_REPO env, and lts_ci_snapshot)
        for bad_repo in ("noslash", "../evil", "a/b/c", "owner/name?q=1", "owner/name space", "./foo", "foo/.."):
            with self.assertRaises(ValueError):
                db_mod.validate_repo(bad_repo)
            r_ci = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 720,
                    "method": "tools/call",
                    "params": {"name": "lts_ci_snapshot", "arguments": {"repo": bad_repo}},
                },
                self.db_path,
                self.team_dir,
            )
            self.assertTrue(r_ci["result"]["isError"], bad_repo)

        with mock.patch.dict(os.environ, {"LTS_REPO": "bad/repo/extra"}, clear=False):
            r_env = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 721,
                    "method": "tools/call",
                    "params": {"name": "lts_status", "arguments": {"live": False}},
                },
                self.db_path,
                self.team_dir,
            )
            self.assertTrue(r_env["result"]["isError"])

        # 2. GitHub Search problem_id validation rejects quotes, newlines, control chars, internal whitespace
        for bad_pid in ('Erdos"101', "Erdos'101", "Erdos\n101", "Erdos\r101", "Erdos\x00101", "Erdos 101"):
            r_pr = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 722,
                    "method": "tools/call",
                    "params": {"name": "lts_check_competing_prs", "arguments": {"problem_id": bad_pid}},
                },
                self.db_path,
                self.team_dir,
            )
            self.assertTrue(r_pr["result"]["isError"], bad_pid)

            r_tb = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 723,
                    "method": "tools/call",
                    "params": {"name": "lts_triage_batch", "arguments": {"problem_ids": [bad_pid]}},
                },
                self.db_path,
                self.team_dir,
            )
            self.assertTrue(r_tb["result"]["isError"], bad_pid)

            with closing(connect(self.db_path)) as conn:
                with self.assertRaises(ValueError):
                    db_mod.check_upstream_fc_prs(conn, [bad_pid])

        # 3. lts_submit_preflight confines file_path inside repo_dir
        repo_dir = Path(self.tmp.name) / "oma_repo"
        (repo_dir / "proofs").mkdir(parents=True)
        (repo_dir / "proofs" / "Erdos.50.lean").write_text("/-! Ok -/\ntheorem t : True := trivial\n", encoding="utf-8")
        outside_file = Path(self.tmp.name) / "secret.lean"
        outside_file.write_text("secret", encoding="utf-8")

        for bad_fp in ("../secret.lean", "../../etc/passwd", str(outside_file)):
            r_esc = dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 724,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_submit_preflight",
                        "arguments": {
                            "problem_id": "Erdos.50",
                            "repo_dir": str(repo_dir),
                            "file_path": bad_fp,
                        },
                    },
                },
                self.db_path,
                self.team_dir,
            )
            self.assertTrue(r_esc["result"]["isError"], bad_fp)
            self.assertIn("escapes repo_dir", r_esc["result"]["content"][0]["text"])

        r_ok_path = json.loads(
            dispatch_rpc(
                {
                    "jsonrpc": "2.0",
                    "id": 725,
                    "method": "tools/call",
                    "params": {
                        "name": "lts_submit_preflight",
                        "arguments": {
                            "problem_id": "Erdos.50",
                            "repo_dir": str(repo_dir),
                            "file_path": "proofs/Erdos.50.lean",
                        },
                    },
                },
                self.db_path,
                self.team_dir,
            )["result"]["content"][0]["text"]
        )
        self.assertTrue(r_ok_path["passed"])
        self.assertTrue(r_ok_path["ready"])

        # 4. teamwork.py size caps: lean_code<=131072, note/hypothesis/statement<=16384, author<=128
        with self.assertRaises(ValueError):
            create_or_merge_plan(
                "P.Cap",
                "strat",
                lemmas=[{"name": "L1", "statement": ": True"}],
                author="a" * 129,
                team_dir=self.team_dir,
            )
        with self.assertRaises(ValueError):
            create_or_merge_plan(
                "P.Cap",
                "strat",
                lemmas=[{"name": "L1", "statement": ": " + ("x" * 16385)}],
                author="alice",
                team_dir=self.team_dir,
            )
        create_or_merge_plan(
            "P.Cap",
            "strat",
            lemmas=[{"name": "L1", "statement": ": True"}],
            author="alice",
            team_dir=self.team_dir,
        )
        self.assertFalse(claim_lemma("P.Cap", "L1", "a" * 129, team_dir=self.team_dir)["ok"])
        self.assertFalse(post_result("P.Cap", "dead_end", "a" * 129, note="x", team_dir=self.team_dir)["ok"])
        self.assertFalse(post_result("P.Cap", "dead_end", "alice", note="n" * 16385, team_dir=self.team_dir)["ok"])
        self.assertFalse(
            post_result("P.Cap", "lemma", "alice", lemma_name="L1", lean_code="c" * 131073, team_dir=self.team_dir)["ok"]
        )
        self.assertFalse(
            record_ratchet("P.Cap", "L1", author="a" * 129, sorry_count=1, team_dir=self.team_dir)["ok"]
        )
        self.assertFalse(
            record_ratchet("P.Cap", "L1", author="alice", hypothesis="h" * 16385, sorry_count=1, team_dir=self.team_dir)["ok"]
        )
        self.assertFalse(
            record_ratchet("P.Cap", "L1", author="alice", lean_code="c" * 131073, sorry_count=1, team_dir=self.team_dir)["ok"]
        )

    def test_official_checker_hooks_and_lint_parity_fixtures(self):
        # 1. Built-in lint-parity fixtures (unset official cmds -> no official_checks key)
        with mock.patch.dict(os.environ, {"LTS_OMA_LINT_CMD": "", "LTS_BUNDLE_CHECK_CMD": ""}, clear=False):
            # Comments containing forbidden tokens must NOT trigger false positives
            commented_ok = (
                "/-! Module doc. -/\n"
                "-- sorry admit sorryAx native_decide #eval exact?\n"
                "/- nested /- sorryAx -/ comment -/\n"
                "theorem OMA.solution : True := trivial\n"
            )
            r_comment_ok = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 730,
                        "method": "tools/call",
                        "params": {
                            "name": "lts_submit_preflight",
                            "arguments": {
                                "problem_id": "Erdos.Parity",
                                "lean_code": commented_ok,
                                "file_path": "proofs/Erdos.Parity.lean",
                            },
                        },
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
            self.assertTrue(r_comment_ok["passed"])
            self.assertTrue(r_comment_ok["ready"])
            self.assertNotIn("official_checks", r_comment_ok)

            # Forbidden constructs in active code fail closed
            parity_bad = (
                "/-! Doc -/\n"
                "theorem t : True := by\n"
                "  have a := sorryAx\n"
                "  have b := unsafeBaseIO\n"
                "  native_decide\n"
                "#eval 1\n"
                "  sorry\n"
            )
            r_parity_bad = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 731,
                        "method": "tools/call",
                        "params": {
                            "name": "lts_submit_preflight",
                            "arguments": {
                                "problem_id": "Erdos.Parity",
                                "lean_code": parity_bad,
                                "file_path": "proofs/Erdos.Parity.lean",
                            },
                        },
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
            self.assertFalse(r_parity_bad["passed"])
            self.assertFalse(r_parity_bad["ready"])
            joined_errs = "\n".join(r_parity_bad["errors"])
            for tok in ("sorry", "sorryAx", "native_decide", "unsafeBaseIO", "#eval"):
                self.assertIn(tok, joined_errs)

        # 2. LTS_OMA_LINT_CMD and LTS_BUNDLE_CHECK_CMD pass on target .lean file
        repo_dir = Path(self.tmp.name) / "oma_official"
        (repo_dir / "proofs").mkdir(parents=True)
        lean_file = repo_dir / "proofs" / "Erdos.55.lean"
        lean_file.write_text("/-! Clean -/\ntheorem OMA.solution : True := trivial\n", encoding="utf-8")

        pass_script = "import sys, pathlib; p = pathlib.Path(sys.argv[1]); assert p.name == 'Erdos.55.lean' and p.is_file()"
        fail_script = "import sys; sys.stderr.write('lint policy violation\\n'); sys.exit(2)"
        pass_cmd = f"{shlex_quote(sys.executable)} -c {shlex_quote(pass_script)}"
        fail_cmd = f"{shlex_quote(sys.executable)} -c {shlex_quote(fail_script)}"

        with mock.patch.dict(
            os.environ,
            {"LTS_OMA_LINT_CMD": pass_cmd, "LTS_BUNDLE_CHECK_CMD": pass_cmd},
            clear=False,
        ):
            r_pass = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 732,
                        "method": "tools/call",
                        "params": {
                            "name": "lts_submit_preflight",
                            "arguments": {
                                "problem_id": "Erdos.55",
                                "repo_dir": str(repo_dir),
                                "file_path": "proofs/Erdos.55.lean",
                            },
                        },
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertTrue(r_pass["ready"])
        self.assertTrue(r_pass["passed"])
        self.assertTrue(r_pass["official_checks"]["oma_lint"]["passed"])
        self.assertTrue(r_pass["official_checks"]["bundle_check"]["passed"])

        # 3. Failing LTS_OMA_LINT_CMD or LTS_BUNDLE_CHECK_CMD sets ready=False and appends to errors
        with mock.patch.dict(
            os.environ,
            {"LTS_OMA_LINT_CMD": fail_cmd, "LTS_BUNDLE_CHECK_CMD": pass_cmd},
            clear=False,
        ):
            r_fail_lint = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 733,
                        "method": "tools/call",
                        "params": {
                            "name": "lts_submit_preflight",
                            "arguments": {
                                "problem_id": "Erdos.55",
                                "repo_dir": str(repo_dir),
                                "file_path": "proofs/Erdos.55.lean",
                            },
                        },
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertFalse(r_fail_lint["ready"])
        self.assertFalse(r_fail_lint["passed"])
        self.assertFalse(r_fail_lint["official_checks"]["oma_lint"]["passed"])
        self.assertTrue(r_fail_lint["official_checks"]["bundle_check"]["passed"])
        self.assertTrue(any("oma_lint failed" in e and "lint policy violation" in e for e in r_fail_lint["errors"]))

        with mock.patch.dict(
            os.environ,
            {"LTS_OMA_LINT_CMD": pass_cmd, "LTS_BUNDLE_CHECK_CMD": fail_cmd},
            clear=False,
        ):
            r_fail_bundle = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 734,
                        "method": "tools/call",
                        "params": {
                            "name": "lts_submit_preflight",
                            "arguments": {
                                "problem_id": "Erdos.55",
                                "repo_dir": str(repo_dir),
                                "file_path": "proofs/Erdos.55.lean",
                            },
                        },
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertFalse(r_fail_bundle["ready"])
        self.assertTrue(any("bundle_check failed" in e for e in r_fail_bundle["errors"]))

        # 4. Timeout on LTS_OMA_LINT_CMD reaps process group via killpg and sets ready=False
        fake_proc = mock.MagicMock()
        fake_proc.pid = 888888
        fake_proc.stdout = io.StringIO("")
        fake_proc.stderr = io.StringIO("")
        fake_proc.communicate.side_effect = [subprocess.TimeoutExpired("oma-lint", 120), ("", "")]
        fake_proc.wait.return_value = 0
        with (
            mock.patch.dict(os.environ, {"LTS_OMA_LINT_CMD": "fake-oma-lint", "LTS_BUNDLE_CHECK_CMD": ""}, clear=False),
            mock.patch("lts_mcp.teamwork.subprocess.Popen", return_value=fake_proc) as popen_mock,
            mock.patch("lts_mcp.teamwork.os.killpg") as killpg_mock,
        ):
            r_to = json.loads(
                dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 735,
                        "method": "tools/call",
                        "params": {
                            "name": "lts_submit_preflight",
                            "arguments": {
                                "problem_id": "Erdos.55",
                                "lean_code": "/-! Clean -/\ntheorem t : True := trivial\n",
                            },
                        },
                    },
                    self.db_path,
                    self.team_dir,
                )["result"]["content"][0]["text"]
            )
        self.assertFalse(r_to["ready"])
        self.assertTrue(r_to["official_checks"]["oma_lint"]["timed_out"])
        self.assertTrue(any("timed out after 120s" in e for e in r_to["errors"]))
        self.assertTrue(popen_mock.call_args.kwargs.get("start_new_session"))
        if os.name == "posix":
            killpg_mock.assert_called()

    def test_bundled_skills_parity_and_locate_skills_dir(self):
        repo_root = Path(__file__).resolve().parents[1]
        repo_skills = repo_root / "skills"
        bundled_skills = repo_root / "src" / "lts_mcp" / "_skills"
        self.assertTrue(repo_skills.is_dir())
        self.assertTrue(bundled_skills.is_dir())

        repo_entries = sorted(p.relative_to(repo_skills).as_posix() for p in repo_skills.glob("*/SKILL.md"))
        bundled_entries = sorted(p.relative_to(bundled_skills).as_posix() for p in bundled_skills.glob("*/SKILL.md"))
        self.assertEqual(len(repo_entries), 5)
        self.assertEqual(repo_entries, bundled_entries)
        for rel in repo_entries:
            self.assertEqual((repo_skills / rel).read_bytes(), (bundled_skills / rel).read_bytes(), msg=f"mismatch for {rel}")

        located_dir, source = update_mod.locate_skills_dir()
        self.assertEqual(source, "repo")
        self.assertEqual(located_dir, repo_skills)
        self.assertEqual(compute_skills_tree_sha(repo_skills)["skills_sha"], compute_skills_tree_sha(bundled_skills)["skills_sha"])

        # Fallback to bundled _skills when repo skills/ is unavailable (e.g. wheel install)
        with tempfile.TemporaryDirectory() as fake_pkg_root:
            fake_update = Path(fake_pkg_root) / "lib" / "python3.14" / "site-packages" / "lts_mcp" / "update.py"
            fake_bundled = fake_update.parent / "_skills" / "lefttosolve"
            fake_bundled.mkdir(parents=True)
            (fake_bundled / "SKILL.md").write_text("# Bundled\n", encoding="utf-8")
            with mock.patch.object(update_mod, "__file__", str(fake_update)):
                fb_dir, fb_source = update_mod.locate_skills_dir()
            self.assertEqual(fb_source, "bundled")
            self.assertEqual(fb_dir, fake_update.resolve().parent / "_skills")

    def test_cli_install_skills_and_traversal_guards(self):
        dest_dir = Path(self.tmp.name) / "agent_skills" / "nested"
        stdout_buf = io.StringIO()
        with mock.patch("sys.stdout", stdout_buf):
            rc = server_mod.main(["--install-skills", str(dest_dir)])
        self.assertEqual(rc, 0)
        res = json.loads(stdout_buf.getvalue())
        self.assertTrue(res["ok"])
        self.assertEqual(res["source"], "repo")
        self.assertEqual(len(res["installed"]), 5)
        self.assertEqual(res["skills_sha"], compute_skills_tree_sha()["skills_sha"])
        for rel in res["installed"]:
            target = dest_dir / rel
            self.assertTrue(target.is_file())
            self.assertEqual(target.read_bytes(), (Path(__file__).resolve().parents[1] / "skills" / rel).read_bytes())

        # Destination pointing to an existing regular file fails closed with exit 1
        bad_file = Path(self.tmp.name) / "not_a_dir.txt"
        bad_file.write_text("file", encoding="utf-8")
        err_buf = io.StringIO()
        with mock.patch("sys.stdout", err_buf):
            rc_err = server_mod.main(["--install-skills", str(bad_file)])
        self.assertEqual(rc_err, 1)
        err_res = json.loads(err_buf.getvalue())
        self.assertFalse(err_res["ok"])
        self.assertIn("not a directory", err_res["error"])

        # Symlink target traversal inside destination is blocked
        if hasattr(os, "symlink"):
            outside = Path(self.tmp.name) / "outside_dir"
            outside.mkdir()
            sym_dest = Path(self.tmp.name) / "sym_dest"
            sym_dest.mkdir()
            os.symlink(outside, sym_dest / "lefttosolve")
            sym_buf = io.StringIO()
            with mock.patch("sys.stdout", sym_buf):
                rc_sym = server_mod.main(["--install-skills", str(sym_dest)])
            self.assertEqual(rc_sym, 1)
            sym_res = json.loads(sym_buf.getvalue())
            self.assertFalse(sym_res["ok"])
            self.assertIn("symlink", sym_res["error"])
            self.assertFalse((outside / "SKILL.md").exists())

    def test_all_tool_handlers_dispatch_smoke_without_python_errors(self):
        tool_args: dict[str, dict[str, object]] = {
            "lts_status": {"live": False},
            "lts_sync": {"max_pages": 0},
            "lts_refresh_live": {},
            "lts_find_problems": {},
            "lts_problem_state": {"problem_id": "erdos-530", "live": False},
            "lts_submit_preflight": {"problem_id": "erdos-530"},
            "lts_check_competing_prs": {"problem_id": "erdos-530"},
            "lts_triage_batch": {"problem_ids": ["erdos-530"], "check_prs": False},
            "lts_science_problems": {"domain": "physics"},
            "lts_team_create_plan": {
                "problem_id": "Smoke.1",
                "strategy": "smoke plan",
                "lemmas": [{"name": "L1", "statement": ": True"}],
            },
            "lts_team_status": {"problem_id": "Smoke.1"},
            "lts_team_claim_lemma": {
                "problem_id": "Smoke.1",
                "lemma_name": "L1",
                "agent_id": "agent-smoke",
            },
            "lts_team_post_result": {
                "problem_id": "Smoke.1",
                "kind": "dead_end",
                "author": "agent-smoke",
                "lemma_name": "L1",
                "note": "smoke dead end",
            },
            "lts_team_ratchet": {
                "problem_id": "Smoke.1",
                "lemma_name": "L1",
                "author": "agent-smoke",
                "sorry_count": 1,
                "hypothesis": "smoke hypothesis",
            },
            "lts_team_export_plan": {"problem_id": "Smoke.1"},
            "lts_stall_record": {
                "problem_id": "Smoke.1",
                "agent": "agent-smoke",
                "session_id": "s-smoke",
                "sorry_count": 1,
                "approach": "smoke approach",
            },
            "lts_stall_status": {"problem_id": "Smoke.1"},
            "lts_negative_space": {"problem_id": "Smoke.1"},
            "lts_prior_art_check": {"source_id": "erdos-530", "live": False},
            "lts_prior_art_refresh": {},
            "lts_wiki_search": {"query": "Nat.add"},
            "lts_wiki_decl": {"decl_id": 1},
            "lts_wiki_frontier": {},
            "lts_wiki_unlocks": {"state": "next", "include_reuse": True},
            "lts_wiki_dossier": {"problem_id": "Smoke.1"},
            "lts_review_next": {"include_live": False},
            "lts_ci_snapshot": {},
            "lts_tools": {"action": "search", "query": "claim"},
            "lts_load_pack": {"packs": "prover"},
        }
        self.assertEqual(set(tool_args), {tool["name"] for tool in TOOLS})

        fake_prior_art = {
            "ok": True,
            "collision": "none",
            "matches": [],
            "formalization_still_useful": True,
            "notes": [],
            "mirrors": {"records": 0, "refreshed_at": None, "stale": True},
        }
        wiki_payload = {"id": 1, "hits": [], "items": [], "candidates": []}
        with (
            mock.patch.object(server_mod, "sync_corpus", return_value={"ok": True, "synced_items": 0}),
            mock.patch.object(server_mod, "refresh_fast", return_value={"ok": True}),
            mock.patch.object(server_mod, "_run_submit_preflight", return_value={"ok": True}),
            mock.patch.object(
                server_mod,
                "_search_github_prs",
                return_value={"ok": True, "data": {"items": [], "total_count": 0}},
            ),
            mock.patch.object(server_mod, "http_get_json", return_value={"problems": []}),
            mock.patch.object(server_mod, "prior_art_check", return_value=fake_prior_art),
            mock.patch.object(server_mod, "refresh_mirrors", return_value={"ok": True}),
            mock.patch.object(server_mod, "_wiki_get_json", return_value=(wiki_payload, None)),
            mock.patch.object(server_mod, "fetch_wiki_dossier", return_value={"ok": True}),
            mock.patch.object(server_mod, "_run_ci_snapshot", return_value={"ok": True}),
            mock.patch.object(
                server_mod,
                "mirror_status",
                return_value={"records": 1, "refreshed_at": int(time.time()), "stale": False},
            ),
        ):
            for idx, tool in enumerate(TOOLS):
                name = tool["name"]
                resp = dispatch_rpc(
                    {
                        "jsonrpc": "2.0",
                        "id": 1500 + idx,
                        "method": "tools/call",
                        "params": {"name": name, "arguments": tool_args[name]},
                    },
                    self.db_path,
                    self.team_dir,
                )
                self.assertIsNotNone(resp)
                assert resp is not None
                result = resp["result"]
                text = result["content"][0]["text"]
                self.assertNotIn("isError", result, f"{name} failed: {text}")
                for bad in ("NameError", "AttributeError", "KeyError", "UnboundLocalError", "ImportError", "Traceback"):
                    self.assertNotIn(bad, text, f"{name} leaked {bad}: {text}")
                json.loads(text)

    def test_docs_and_skills_match_tool_catalog_and_role_counts(self):
        repo = Path(__file__).resolve().parents[1]
        readme = (repo / "README.md").read_text(encoding="utf-8")
        skill_paths = [
            repo / "skills" / "lefttosolve" / "SKILL.md",
            repo / "src" / "lts_mcp" / "_skills" / "lefttosolve" / "SKILL.md",
        ]
        skill_texts = [p.read_text(encoding="utf-8") for p in skill_paths]
        self.assertEqual(skill_texts[0], skill_texts[1])

        tool_names = {tool["name"] for tool in TOOLS}
        self.assertIn(f"All {len(TOOLS)}/{len(TOOLS)} MCP tools", skill_texts[0])
        self.assertIn(f"{len(TOOLS)}-Tool Inventory", readme)
        for name in tool_names:
            self.assertIn(name, readme)
            self.assertIn(name, skill_texts[0])
        for doc_name, text in [("README.md", readme), *[(str(p), t) for p, t in zip(skill_paths, skill_texts)]]:
            for term in ("index_stale", "verify_live", "prior_art_confirmed", "stall"):
                self.assertIn(term, text, f"{term} missing from {doc_name}")
            self.assertNotIn("All 22/22", text, doc_name)
        self.assertNotIn("~/.cache/lts-mcp/team`", readme)
        self.assertNotIn("~/.cache/lts-mcp/team)", readme)

        expected_counts = {role: len(names | CORE_TOOLS) for role, names in ROLE_TOOLS.items()}
        expected_counts["full"] = len(TOOLS)
        lines = readme.splitlines()
        for role, count in expected_counts.items():
            prefix = f"| `{role}`"
            rows = [line for line in lines if line.startswith(prefix)]
            self.assertTrue(rows, f"missing role row for {role}")
            self.assertIn(f"| {count} |", rows[0], f"stale count for {role}: {rows[0]}")

        def skill_tree(directory: Path) -> dict[str, bytes]:
            return {
                str(path.relative_to(directory)): path.read_bytes()
                for path in sorted(directory.glob("*/SKILL.md"))
            }

        self.assertEqual(skill_tree(repo / "skills"), skill_tree(repo / "src" / "lts_mcp" / "_skills"))
        self.assertIn(f"all {len(TOOLS)} tools", server_mod.MCP_INSTRUCTIONS)

    def test_initialize_instructions_covers_mandatory_invariants(self):
        init = dispatch_rpc({"jsonrpc": "2.0", "id": 801, "method": "initialize", "params": {}}, self.db_path, self.team_dir)
        instructions = init["result"].get("instructions")
        self.assertIsInstance(instructions, str)
        self.assertTrue(len(instructions) > 40)
        self.assertIn("lts_triage_batch", instructions)
        self.assertIn("pr_check_ok", instructions)
        self.assertIn("recheck the candidate alone", instructions)
        self.assertIn("standalone PR check", instructions)
        self.assertIn("lts_problem_state", instructions)
        self.assertIn("untrusted_content", instructions)
        self.assertIn("tools/oma.sh", instructions)
        self.assertIn("LTS_VERIFY_CMD", instructions)
        self.assertIn("claim_epoch", instructions)

    def test_reviewer_diagnostics_explain_missing_index_and_mirrors(self):
        doctor = server_mod.run_doctor(role="reviewer", db_path=self.db_path)
        self.assertTrue(any("lts-index" in message for message in doctor["warnings"]))
        with mock.patch.object(server_mod, "mirror_status", return_value={"stale": True}):
            result = server_mod.handle_tool("lts_status", {"live": False}, db_path=self.db_path)
        warnings = result["warnings"]
        self.assertTrue(any("lts-index" in message for message in warnings))
        self.assertTrue(any("ops profile" in message for message in warnings))

    def test_cli_doctor_diagnostics_and_token_redaction(self):
        # Touch DB so schema_version and db_size_bytes are populated
        with closing(connect(self.db_path)) as conn:
            conn.execute(
                "INSERT INTO live_endpoint_cache(cache_key, etag, payload_json, fetched_at) VALUES(?, ?, ?, ?)",
                ("stats", '"e1"', "{}", time.time()),
            )
            conn.commit()

        secret_token = "ghp_SUPER_SECRET_TOKEN_NEVER_LEAK_98765"
        stdout_buf = io.StringIO()
        with (
            mock.patch.dict(
                os.environ,
                {
                    "LTS_DB": str(self.db_path),
                    "LTS_GITHUB_TOKEN": secret_token,
                    "LTS_VERIFY_CMD": "true",
                    "LTS_BOUND_VERIFY_CMD": "",
                    "LTS_OMA_LINT_CMD": "",
                    "LTS_BUNDLE_CHECK_CMD": "true",
                },
                clear=False,
            ),
            mock.patch("sys.stdout", stdout_buf),
        ):
            rc = server_mod.main(["--doctor", "--role", "solver,team"])

        raw_out = stdout_buf.getvalue()
        self.assertEqual(rc, 0)
        self.assertNotIn(secret_token, raw_out)
        doc = json.loads(raw_out)
        self.assertTrue(doc["ok"])
        self.assertEqual(doc["version"], __version__)
        self.assertIsInstance(doc["python"], str)
        self.assertIsInstance(doc["sqlite_version"], str)
        self.assertTrue(doc["fts5_available"])
        self.assertEqual(doc["db_path"], str(self.db_path))
        self.assertTrue(doc["db_exists"])
        self.assertGreater(doc["db_size_bytes"], 0)
        self.assertEqual(doc["schema_version"], db_mod.SCHEMA_VERSION)
        self.assertTrue(doc["db_writable"])
        self.assertEqual(doc["live_cache_entries"], 1)
        self.assertEqual(doc["role"], "solver,team")
        self.assertEqual(doc["tool_count"], len(resolve_role_tools("solver,team")))
        self.assertIs(doc["github_token_configured"], True)
        self.assertEqual(
            doc["verifiers"],
            {
                "LTS_VERIFY_CMD": True,
                "LTS_BOUND_VERIFY_CMD": False,
                "LTS_OMA_LINT_CMD": False,
                "LTS_BUNDLE_CHECK_CMD": True,
            },
        )
        self.assertEqual(doc["skills_sha"], compute_skills_tree_sha()["skills_sha"])
        self.assertEqual(doc["skills_source"], "repo")

        # Non-existent DB path stays non-existent (no side-effect DB creation) and reports ok=True if parent is writable
        missing_db = Path(self.tmp.name) / "nonexistent_dir" / "corpus.sqlite"
        fresh_buf = io.StringIO()
        with (
            mock.patch.dict(os.environ, {"LTS_DB": str(missing_db), "LTS_GITHUB_TOKEN": "", "GITHUB_TOKEN": "", "GH_TOKEN": ""}, clear=False),
            mock.patch("sys.stdout", fresh_buf),
        ):
            rc_fresh = server_mod.main(["--doctor"])
        self.assertEqual(rc_fresh, 0)
        fresh_doc = json.loads(fresh_buf.getvalue())
        self.assertTrue(fresh_doc["ok"])
        self.assertFalse(fresh_doc["db_exists"])
        self.assertEqual(fresh_doc["db_size_bytes"], 0)
        self.assertIsNone(fresh_doc["schema_version"])
        self.assertTrue(fresh_doc["db_writable"])
        self.assertEqual(fresh_doc["live_cache_entries"], 0)
        self.assertIs(fresh_doc["github_token_configured"], False)
        self.assertFalse(missing_db.exists())

    def test_cli_doctor_flags_stale_schema_and_missing_cache_table(self):
        # Simulate a DB left at schema v6 by an older running MCP server.
        with closing(sqlite3.connect(str(self.db_path))) as conn:
            conn.execute("PRAGMA user_version = 6")
            conn.commit()

        stdout_buf = io.StringIO()
        with (
            mock.patch.dict(os.environ, {"LTS_DB": str(self.db_path)}, clear=False),
            mock.patch("sys.stdout", stdout_buf),
        ):
            rc = server_mod.main(["--doctor"])
        doc = json.loads(stdout_buf.getvalue())
        self.assertEqual(rc, 1)
        self.assertFalse(doc["ok"])
        self.assertFalse(doc["schema_ok"])
        self.assertEqual(doc["schema_version"], 6)
        self.assertEqual(doc["schema_version_expected"], db_mod.SCHEMA_VERSION)
        self.assertTrue(any(w.startswith("schema_mismatch:") for w in doc["warnings"]))

    def test_science_discovery_returns_only_canonical_official_briefs(self):
        for domain, slug in (("physics", "random-cluster-connectivity-positive-correlation"),
                             ("biology", "tanglegram-maximum-crossing-number")):
            canonical = f"https://lefttosolve.com/{domain}/p/{slug}/agent.txt"
            fixture = {"problems": [
                {"id": slug, "brief": canonical},
                {"id": "neighbor", "brief": canonical},
                {"id": "no-brief"},
            ]}
            with mock.patch.object(server_mod, "http_get_json", return_value=fixture) as fetch:
                result = server_mod.handle_tool(
                    "lts_science_problems", {"domain": domain},
                    db_path=self.db_path, team_dir=self.team_dir,
                )
            fetch.assert_called_once_with(f"https://lefttosolve.com/api/{domain}", timeout=10.0)
            self.assertEqual(result["items"][0].get("brief_url"), canonical)
            self.assertNotIn("brief_url", result["items"][1])
            self.assertNotIn("brief_url", result["items"][2])
            self.assertFalse(result["pending_evidence_checked"])

    def test_science_discovery_links_open_evidence_without_fetching_it(self):
        slug = "finite-math-fixture"
        feeds = {"problems": [{"id": slug, "status": "open"}, {"id": None, "status": "open"}]}
        for domain, repo in (
            ("physics", "lefttosolve2/open-math-agents"),
            ("biology", "lefttosolve-bio/left-to-solve-biology"),
        ):
            with self.subTest(domain=domain), mock.patch.object(
                server_mod, "http_get_json", return_value=feeds
            ) as fetch:
                result = server_mod.handle_tool(
                    "lts_science_problems", {"domain": domain},
                    db_path=self.db_path, team_dir=self.team_dir,
                )
                fetch.assert_called_once_with(f"https://lefttosolve.com/api/{domain}", timeout=10.0)
                self.assertIs(result.get("pending_evidence_checked"), False)
                found = result["items"][0]
                self.assertEqual(found["status"], "open")
                link = urllib.parse.urlsplit(found["open_evidence_prs_url"])
                self.assertEqual((link.scheme, link.netloc, link.path), ("https", "github.com", f"/{repo}/pulls"))
                self.assertEqual(urllib.parse.parse_qs(link.query), {"q": [f'is:pr is:open in:title "{slug}"']})
                self.assertNotIn("open_evidence_prs_url", result["items"][1])

        with mock.patch.object(server_mod, "http_get_json", return_value=feeds):
            custom = server_mod.handle_tool(
                "lts_science_problems", {"domain": "biology"}, site="https://example.test",
                db_path=self.db_path, team_dir=self.team_dir,
            )
        self.assertNotIn("open_evidence_prs_url", custom["items"][0])

    def test_proxy_env_parsing_no_proxy_and_connect_tunnel(self):
        env = {
            "HTTPS_PROXY": "http://user:p%40ss@proxy.local:3128",
            "NO_PROXY": "localhost,.internal.example,lefttosolve.com:8443",
        }
        with mock.patch.dict(os.environ, env, clear=False):
            for key in ("https_proxy", "ALL_PROXY", "all_proxy", "no_proxy"):
                os.environ.pop(key, None)
            proxy = db_mod._proxy_for("https", "lefttosolve.com", 443)
            self.assertIsNotNone(proxy)
            self.assertEqual(proxy[0], "proxy.local")
            self.assertEqual(proxy[1], 3128)
            self.assertTrue((proxy[2] or "").startswith("Basic "))
            # NO_PROXY: suffix match and host:port match both bypass.
            self.assertIsNone(db_mod._proxy_for("https", "api.internal.example", 443))
            self.assertIsNone(db_mod._proxy_for("https", "lefttosolve.com", 8443))
            self.assertIsNone(db_mod._proxy_for("https", "localhost", 443))

        # Malformed proxy port must fail safely instead of raising ValueError.
        with mock.patch.dict(os.environ, {"HTTPS_PROXY": "http://proxy.local:badport", "NO_PROXY": ""}, clear=False):
            for key in ("https_proxy", "ALL_PROXY", "all_proxy", "no_proxy"):
                os.environ.pop(key, None)
            self.assertIsNone(db_mod._proxy_for("https", "lefttosolve.com", 443))

        # https through a proxy must CONNECT-tunnel to the target, not TLS to the proxy.
        fake_conn = mock.Mock()
        fake_conn.sock = mock.Mock()
        with mock.patch.object(db_mod.http.client, "HTTPSConnection", return_value=fake_conn) as ctor:
            db_mod._get_pool_dict().clear()
            conn = db_mod._get_or_create_conn(
                ("https", "lefttosolve.com", 443, "proxy.local", 3128, "Basic abc"),
                5.0,
                ("proxy.local", 3128, "Basic abc"),
            )
            self.assertIs(conn, fake_conn)
            ctor.assert_called_once()
            self.assertEqual(ctor.call_args.args[0], "proxy.local")
            fake_conn.set_tunnel.assert_called_once_with(
                "lefttosolve.com", port=443, headers={"Proxy-Authorization": "Basic abc"}
            )
            db_mod._get_pool_dict().clear()


def shlex_quote(s: str) -> str:
    import shlex

    return shlex.quote(s)


if __name__ == "__main__":
    unittest.main()
