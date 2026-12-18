import json
import subprocess
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from lts_mcp.server import (
    ALL_TOOL_NAMES,
    CORE_TOOLS,
    PACK_TOOLS,
    TOOL_PACKS,
    TOOLS,
    resolve_pack_tools,
    resolve_role_tools,
)


def names(tools): return {t["name"] for t in tools}

class TestPacks(unittest.TestCase):
    def test_exact_packs_core_unioned(self):
        for pack, expected in PACK_TOOLS.items():
            self.assertEqual(names(resolve_pack_tools(pack)), expected | CORE_TOOLS, pack)
        self.assertEqual(names(resolve_pack_tools("core")), CORE_TOOLS)
        self.assertEqual(names(resolve_pack_tools("prover,team")),
                         PACK_TOOLS["prover"] | PACK_TOOLS["team"] | CORE_TOOLS)

    def test_core_irremovable_and_aliases(self):
        for spec in ("prover", "review", "team", "science", "ops", "desk", "solver", "reviewer"):
            self.assertTrue(CORE_TOOLS <= names(resolve_pack_tools(spec)), spec)
        self.assertEqual(names(resolve_pack_tools("solver")), names(resolve_pack_tools("prover")))
        self.assertEqual(names(resolve_pack_tools("reviewer")), names(resolve_pack_tools("review")))
        self.assertEqual(names(resolve_role_tools("solver")), names(resolve_pack_tools("prover")))

    def test_full_default_and_invalid(self):
        for spec in (None, "", "full"):
            self.assertEqual(names(resolve_pack_tools(spec)), {t["name"] for t in TOOLS})
        for bad in ("bogus", "core,bogus", ","):
            with self.assertRaises(ValueError):
                resolve_pack_tools(bad)

    def test_core_only_no_write_tools(self):
        for tool in resolve_pack_tools("core"):
            if tool["name"] == "lts_tools":
                continue  # meta-tool dispatch is the documented exception
            self.assertTrue(tool["annotations"]["readOnlyHint"], tool["name"])

    def test_registry_side_table_complete_no_leak(self):
        self.assertEqual(set(TOOL_PACKS), ALL_TOOL_NAMES)
        for name, meta in TOOL_PACKS.items():
            self.assertIn(meta["pack"], PACK_TOOLS, name)
            self.assertTrue(meta["synonyms"], name)
        for tool in TOOLS:
            self.assertNotIn("pack", tool)
            self.assertNotIn("synonyms", tool)

    def test_cli_packs_and_env(self):
        root = str(Path(__file__).resolve().parents[1])
        src = str(Path(root) / "src")
        rpc = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/list"}) + "\n"
        for argv, env in ((["--packs", "core"], {}), ([], {"LTS_PACKS": "core,ops"})):
            proc = subprocess.run([sys.executable, "-m", "lts_mcp.server", *argv], cwd=root,
                                  env={"PYTHONPATH": src, **env}, input=rpc,
                                  capture_output=True, text=True, timeout=10)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            got = {t["name"] for t in json.loads(proc.stdout)["result"]["tools"]}
            expected = CORE_TOOLS if argv else CORE_TOOLS | PACK_TOOLS["ops"]
            self.assertEqual(got, expected)

if __name__ == "__main__":
    unittest.main()
