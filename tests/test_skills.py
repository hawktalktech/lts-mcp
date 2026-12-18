import sys
import tempfile
import time
import unittest
from contextlib import closing
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from lts_mcp.db import connect
from lts_mcp.server import dispatch_rpc, handle_tool
from lts_mcp.skills import get_skill, index_skills, parse_skill_text, search_skills


def synth(i):
    status = "verified" if i % 10 == 0 else "experimental"
    return parse_skill_text(
        f"---\nid: skill-{i}\ntitle: Skill {i}\nkind: tactic\npack: prover\nstatus: {status}\n"
        f"summary: omega arithmetic tactic {i}\ntriggers:\n  tags: [omega, arithmetic]\n"
        f"  imports: [Mathlib]\n  errors: [unsolved goals]\n---\n# Skill {i}\n" + ("omega body " * 50),
        f"skill-{i}",
    )


class TestSkills(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.db = Path(self.tmp.name) / "x.db"
        self.team = Path(self.tmp.name) / "team"

    def tearDown(self):
        self.tmp.cleanup()

    def test_500_skills_prompts_constant_and_fts_fast(self):
        with closing(connect(self.db)) as conn:
            index_skills(conn, [synth(i) for i in range(500)])
            start = time.perf_counter()
            hits = search_skills(conn, "omega arithmetic", 5)
            elapsed = time.perf_counter() - start
        self.assertLess(elapsed, 0.02)
        self.assertEqual(hits[0]["status"], "verified")
        resp = dispatch_rpc(
            {"jsonrpc": "2.0", "id": 1, "method": "prompts/list"},
            db_path=self.db, team_dir=self.team,
        )
        self.assertEqual(len(resp["result"]["prompts"]), 6)

    def test_get_skill_token_cap_outline(self):
        big = synth(1)
        big["body"] = "# Head\n" + ("x" * 20000)
        big["max_tokens"] = 200
        with closing(connect(self.db)) as conn:
            index_skills(conn, [big])
            got = get_skill(conn, "skill-1")
        self.assertTrue(got["truncated"])
        self.assertIn("# Head", got["outline"])
        self.assertLessEqual(len(got["body"]), 800)

    def test_meta_search_get_and_push_hints(self):
        found = handle_tool(
            "lts_tools", {"action": "search_skills", "query": "lean tactic omega"},
            db_path=self.db, team_dir=self.team,
        )
        self.assertTrue(found["ok"])
        self.assertTrue(found["skills"])
        got = handle_tool(
            "lts_tools", {"action": "get_skill", "name": "lts-lean-proof-hygiene"},
            db_path=self.db, team_dir=self.team,
        )
        self.assertTrue(got["ok"])
        state = handle_tool(
            "lts_problem_state", {"problem_id": "Nope.nope", "live": False},
            db_path=self.db, team_dir=self.team,
        )
        self.assertIn("hints", state)
        self.assertLessEqual(len(state["hints"]["recommended_skills"]), 4)
        self.assertTrue(state["hints"]["recommended_packs"])

    def test_frontmatter_validation_defaults(self):
        skill = parse_skill_text("---\nid: x\nkind: bogus\nstatus: bogus\n---\nbody", "x")
        self.assertEqual(skill["kind"], "domain")
        self.assertEqual(skill["status"], "experimental")


if __name__ == "__main__":
    unittest.main()
