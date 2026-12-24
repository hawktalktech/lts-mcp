"""Prior-art collision checker tests: Tier-1 mirrors, BM25, Tier-2 mock HTTP."""

from __future__ import annotations

import json
import sys
import tempfile
import time
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from lts_mcp.prior_art import (
    auto_refresh_mirrors,
    bm25_scores,
    mirror_status,
    normalize_id,
    parse_erdos_yaml,
    parse_formal_conjectures_dir,
    parse_open_review,
    parse_registry_json,
    parse_solved_elsewhere,
    prior_art_check,
    refresh_mirrors,
)
from lts_mcp.server import TOOLS, resolve_role_tools

ERDOS_YAML = """\
- number: "530"
  prize: "no"
  informal_status:
    state: "open"
    last_update: "2025-08-31"
  formal_status:
    state: "unformalized"
  formalized:
    state: "yes"
    last_update: "2026-12-03"
  tags: ["number theory", "sidon sets"]

- number: "42"
  informal_status:
    state: "solved"
    last_update: "2024-01-01"
  formal_status:
    state: "unformalized"
  tags: ["graph theory", "ramsey"]
"""


def fake_fetch_factory(mirror_dir: Path):
    """Mock HTTP: routes by URL substring, no network."""

    def fetch(url: str) -> str:
        if "problems.yaml" in url:
            return ERDOS_YAML
        if "solved-elsewhere" in url:
            return json.dumps(
                {"reports": {"mo-452140": {"url": "https://doi.org/10.1/x", "at": "2026-11-28"}}}
            )
        if "open_review" in url:
            return json.dumps({"known": {"erdos-999": "solved by Smith 2020"}, "confirmed": {"erdos-7": {}}})
        if "api.stackexchange.com" in url and "/comments" in url:
            return json.dumps(
                {"items": [{"comment_id": 5, "body": "This is proved in the paper by Jones, see reference."}]}
            )
        if "api.stackexchange.com" in url:
            return json.dumps(
                {
                    "items": [
                        {
                            "question_id": 123,
                            "is_answered": True,
                            "accepted_answer_id": 9,
                            "title": "Sidon sets and sum-free bases",
                            "body": "<p>sidon sets maximal size</p>",
                            "link": "https://mathoverflow.net/q/123",
                        }
                    ]
                }
            )
        if "export.arxiv.org" in url:
            return (
                "<feed><entry><id>http://arxiv.org/abs/2612.00001v1</id>"
                "<title>Sidon sets revisited</title>"
                "<summary>We determine maximal Sidon sets.</summary></entry></feed>"
            )
        if "api.openalex.org" in url:
            return json.dumps(
                {"results": [{"id": "https://openalex.org/W1", "title": "Sidon sets", "doi": "https://doi.org/10.2/y"}]}
            )
        raise AssertionError(f"unexpected URL {url}")

    return fetch


class PriorArtTests(unittest.TestCase):
    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.mirror_dir = Path(self._tmp.name)
        # Conjectures.io drop-in: the erdos-530 template case (certified 2026-12-04).
        (self.mirror_dir / "conjectures_io.json").write_text(
            json.dumps(
                [
                    {
                        "id": "erdos-530",
                        "status": "certified",
                        "url": "https://conjectures.io/problems/erdos-530",
                        "title": "Erdos problem 530 sidon sets",
                        "certified_at": "2026-12-04",
                    }
                ]
            )
        )
        self.fetch = fake_fetch_factory(self.mirror_dir)
        result = refresh_mirrors(mirror_dir=self.mirror_dir, fetch=self.fetch)
        assert result["ok"], result

    def tearDown(self):
        self._tmp.cleanup()

    def check(self, **kw):
        kw.setdefault("mirror_dir", self.mirror_dir)
        kw.setdefault("fetch", self.fetch)
        return prior_art_check(**kw)

    def test_erdos530_template_case_confirmed(self):
        out = self.check(source_id="erdos-530")
        self.assertEqual(out["collision"], "confirmed")
        self.assertFalse(out["formalization_still_useful"])
        sources = {(m["source"], m["status"]) for m in out["matches"]}
        self.assertIn(("conjectures.io", "certified"), sources)
        self.assertIn(("erdosproblems", "open"), sources)

    def test_id_normalization_variants(self):
        for raw in ("erdos_530", "Erdos530", "530", "erdos-530"):
            self.assertEqual(normalize_id(raw), "erdos530")
            self.assertEqual(self.check(source_id=raw)["collision"], "confirmed")

    def test_informal_solved_keeps_formalization_useful(self):
        out = self.check(source_id="erdos-42")
        self.assertEqual(out["collision"], "confirmed")
        self.assertTrue(out["formalization_still_useful"])

    def test_open_id_no_collision(self):
        out = self.check(source_id="erdos-7")
        self.assertEqual(out["collision"], "none")
        self.assertTrue(out["formalization_still_useful"])

    def test_solved_elsewhere_and_open_review_known(self):
        self.assertEqual(self.check(source_id="mo-452140")["collision"], "confirmed")
        self.assertEqual(self.check(source_id="erdos-999")["collision"], "confirmed")

    def test_bm25_statement_match(self):
        out = self.check(statement_text="maximal size of sidon sets in number theory")
        self.assertIn(out["collision"], ("possible", "confirmed"))
        self.assertTrue(any("sidon" in str(m).lower() or m["id"] == "erdos-530" for m in out["matches"]))

    def test_empty_offline_mirrors_report_unknown(self):
        out = prior_art_check(source_id="erdos-530", mirror_dir=self.mirror_dir / "empty")
        self.assertEqual(out["collision"], "unknown")
        self.assertIsNone(out["formalization_still_useful"])
        self.assertEqual(out["matches"], [])

    def test_no_match(self):
        out = self.check(statement_text="quantum chromodynamics lattice gauge frobnicate xyzzy")
        self.assertEqual(out["collision"], "none")
        self.assertEqual(out["matches"], [])

    def test_live_tier2_mock(self):
        out = self.check(statement_text="sidon sets maximal size", live=True)
        sources = {m["source"] for m in out["matches"]}
        self.assertTrue(any(s.startswith("stackexchange:") for s in sources), sources)
        self.assertIn("arxiv", sources)
        self.assertIn("openalex", sources)
        # Second call hits disk cache (fetch would still work, but cache dir exists).
        self.assertTrue((self.mirror_dir / "live-cache").is_dir())

    def test_refresh_failure_keeps_stale(self):
        def boom(url):
            raise OSError("network down")

        path = self.mirror_dir / "mirrors.json"
        data = json.loads(path.read_text())
        data["refreshed_at"] = 100
        path.write_text(json.dumps(data))
        result = refresh_mirrors(mirror_dir=self.mirror_dir, fetch=boom)
        self.assertFalse(result["ok"])
        self.assertGreater(result["records"], 0)  # stale + drop-in preserved
        self.assertEqual(self.check(source_id="erdos-530")["collision"], "confirmed")
        self.assertEqual(result["refreshed_at"], 100)
        self.assertTrue(mirror_status(self.mirror_dir)["stale"])
        retry = auto_refresh_mirrors(self.mirror_dir, fetch=self.fetch)
        self.assertTrue(retry["refreshed"])
        self.assertFalse(retry["status"]["stale"])

    def test_mirror_distinguishes_wrong_shape_from_empty_feeds(self):
        def fetch(url):
            if "open_review" in url or "solved-elsewhere" in url:
                return json.dumps(doc)
            return self.fetch(url)

        for doc in ({"notice": 1}, {"known": [], "reports": []}):
            with self.subTest(doc=doc):
                result = refresh_mirrors(self.mirror_dir, fetch=fetch)
                self.assertEqual(set(result["errors"]), {"lts-open-review", "lts-solved-elsewhere"})
                self.assertEqual(result["sources"]["lts-open-review"], 2)
                self.assertEqual(result["sources"]["lts-solved-elsewhere"], 1)

        doc = {"known": {}, "reports": {}}
        result = refresh_mirrors(self.mirror_dir, fetch=fetch)
        self.assertTrue(result["ok"])
        self.assertEqual(result["sources"]["lts-open-review"], 0)
        self.assertEqual(result["sources"]["lts-solved-elsewhere"], 0)

    def test_parsers(self):
        recs = parse_erdos_yaml(ERDOS_YAML)
        self.assertEqual({r["id"]: r["status"] for r in recs}, {"erdos-530": "open", "erdos-42": "solved"})
        self.assertEqual(parse_solved_elsewhere({"reports": {"x": "https://e"}})[0]["status"], "known")
        self.assertEqual(parse_open_review({"known": {"y": "why"}})[0]["text"], "why")
        reg = parse_registry_json({"problems": [{"id": "p1", "status": "verified"}]}, "palomar")
        self.assertEqual(reg[0]["status"], "certified")

    def test_formal_conjectures_scan(self):
        fc = self.mirror_dir / "fc" / "FormalConjectures" / "ErdosProblems"
        fc.mkdir(parents=True)
        (fc / "530.lean").write_text(
            "@[category research solved, AMS 11]\ntheorem erdos_530 : True := trivial\n"
            "@[category research open, AMS 11]\ntheorem erdos_531 : True := trivial\n"
        )
        recs = parse_formal_conjectures_dir(self.mirror_dir / "fc")
        self.assertEqual([r["id"] for r in recs], ["erdos_530"])
        self.assertEqual(recs[0]["status"], "formalized")

    def test_bm25_ranking(self):
        scores = bm25_scores("sidon sets", ["sidon sets maximal", "graph ramsey numbers", "sidon"])
        self.assertGreater(scores[0], scores[1])
        self.assertTrue(all(0.0 <= s <= 1.0 for s in scores))

    def test_validation(self):
        with self.assertRaises(ValueError):
            prior_art_check(mirror_dir=self.mirror_dir)

    def test_mirror_status_and_auto_refresh_cadence(self):
        fresh = mirror_status(self.mirror_dir)
        self.assertFalse(fresh["stale"])
        self.assertGreater(fresh["records"], 0)
        self.assertIsNotNone(fresh["age_seconds"])

        skipped = auto_refresh_mirrors(
            mirror_dir=self.mirror_dir,
            fetch=lambda url: (_ for _ in ()).throw(AssertionError(f"unexpected fetch {url}")),
        )
        self.assertFalse(skipped["refreshed"])
        self.assertEqual(skipped["reason"], "fresh")
        self.assertTrue(skipped["ok"])

        path = self.mirror_dir / "mirrors.json"
        data = json.loads(path.read_text(encoding="utf-8"))
        data["refreshed_at"] = int(time.time()) - 20 * 86400
        path.write_text(json.dumps(data), encoding="utf-8")
        stale = mirror_status(self.mirror_dir)
        self.assertTrue(stale["stale"])
        self.assertGreater(stale["age_seconds"], 14 * 86400)
        check = self.check(source_id="erdos-530")
        self.assertTrue(any("days old" in note for note in check["notes"]), check["notes"])
        self.assertTrue(check["mirrors"]["stale"])

        refreshed = auto_refresh_mirrors(mirror_dir=self.mirror_dir, fetch=self.fetch)
        self.assertTrue(refreshed["refreshed"])
        self.assertTrue(refreshed["ok"])
        self.assertFalse(refreshed["status"]["stale"])

        missing = Path(self._tmp.name) / "missing-mirrors"
        missing_status = mirror_status(missing)
        self.assertTrue(missing_status["stale"])
        self.assertFalse(missing_status["exists"])
        self.assertEqual(missing_status["records"], 0)

    def test_tools_registered_in_roles(self):
        names = {t["name"] for t in TOOLS}
        self.assertIn("lts_prior_art_check", names)
        self.assertIn("lts_prior_art_refresh", names)
        for role in ("solver", "reviewer", "science", "ops"):
            self.assertIn("lts_prior_art_check", {t["name"] for t in resolve_role_tools(role)})
        self.assertIn("lts_prior_art_refresh", {t["name"] for t in resolve_role_tools("ops")})


if __name__ == "__main__":
    unittest.main()
