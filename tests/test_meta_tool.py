import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from lts_mcp.server import dispatch_rpc, handle_tool


class TestMetaTool(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.db = Path(self.tmp.name) / "x.db"
        self.team = Path(self.tmp.name) / "team"
    def tearDown(self): self.tmp.cleanup()
    def meta(self, args): return handle_tool("lts_tools", args, db_path=self.db, team_dir=self.team)
    def test_search_synonyms(self):
        for q, want in [("claim","lts_team_claim_lemma"),("stuck","lts_stall_status"),("solved-elsewhere","lts_prior_art_check")]:
            cands = self.meta({"action":"search","query":q})["candidates"]
            self.assertIn(want, [c["name"] for c in cands], q)
            self.assertTrue(all(c["pack"] for c in cands))
    def test_describe_and_unknown(self):
        d = self.meta({"action":"describe","name":"lts_problem_state"})
        self.assertTrue(d["ok"])
        self.assertIn("problem_id", d["tool"]["signature"])
        u = self.meta({"action":"call","name":"lts_bogus_tool","args":{}})
        self.assertFalse(u["ok"])
        self.assertIn("candidates", u)
    def test_call_unloaded_same_untrusted(self):
        # core-only session: direct wiki tool blocked, meta call succeeds via dispatch
        resp = dispatch_rpc({"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"lts_tools","arguments":{"action":"call","name":"lts_status","args":{"live":False}}}},
                            db_path=self.db, team_dir=self.team, role="core")
        self.assertNotIn("isError", resp["result"])
        r = self.meta({"action":"call","name":"lts_status","args":{"live":False}})
        self.assertTrue(r["ok"])
        self.assertTrue(r["result"]["untrusted_content"])
        self.assertTrue(r["untrusted_content"])
    def test_bad_args_self_healing_schema(self):
        r = self.meta({"action":"call","name":"lts_problem_state","args":{}})
        self.assertFalse(r["ok"])
        self.assertIn("problem_id", r["schema"]["signature"])
        r2 = self.meta({"action":"call","name":"lts_problem_state","args":{"problem_id":123}})
        self.assertFalse(r2["ok"])
        self.assertIn("inputSchema", r2["schema"])
    def test_no_recursion(self):
        self.assertFalse(self.meta({"action":"call","name":"lts_tools","args":{"action":"search","query":"x"}})["ok"])
if __name__ == "__main__":
    unittest.main()
