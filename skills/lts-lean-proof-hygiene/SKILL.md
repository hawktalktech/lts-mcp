---
id: lts-lean-proof-hygiene
kind: tactic
pack: prover
status: verified
max_tokens: 3000
triggers:
  tags: [lean, tactic, omega, grind, vacuity, sorry]
  imports: [Mathlib, Mathlib.Tactic]
  errors: [sorry, unsolved goals, type mismatch]
name: lts-lean-proof-hygiene
description: Mode-aware Lean 4 proving discipline for Left to Solve (oma single-file/reductions vs comparator leaf-splitting), grind/omega/aesop tactics, Prove vs Refute lanes, mandatory vacuity probes, and continuation gates.
---

# LTS Lean 4 Proof Hygiene

Use this skill whenever writing, refactoring, or reviewing Lean 4 proofs for Left to Solve (`mode="oma"` or `mode="comparator"`).

## Mode-Aware Contract (Check First)

Auto-detect mode before writing code: `mode="oma"` when `proofs/`, `.oma/`, or zero-clone applies; `mode="comparator"` when `comparator.json` or a standalone MathDB/awards workspace is present.

| Rule | `mode="oma"` | `mode="comparator"` |
|---|---|---|
| **File layout** | Exactly 1 new file: `proofs/{id}.lean` or `reductions/{id}.R.lean`. | Split heavy `decide` / `fastPowMod` data leaves into `Generated/*.lean` + `rfl` consumers. |
| **Imports & dependencies** | Preserve exact line-1 import (including `public`/`meta` and `«...»` guillemets). | Ban `lake update` — never mutate `lake-manifest.json` without explicit request. |
| **Upstream references** | **NEVER** reference `@Upstream.decl` in value position — only `type_of% @Upstream.decl` (prevents `sorryAx` gate failure). | Prove explicit `*_eq` bridge lemmas across copied `Challenge` namespaces. |
| **Budget & bloat** | `< 30m` elaboration, `~7 GB` RAM ceiling. Emit `reductions/{id}.R.lean` (`2–4` `def Hk : Prop` hypotheses + kernel-checked `theorem main`) when too big. | Flag giant numeric literals (`>100` digits) or monolithic `decide` blocks into leaf modules. |

**Both modes:** Strip all discovery tactics (`exact?`, `apply?`, `rw?`, `simp?`, `admit`, `sorryAx`) and ensure a module docstring is present before build/PR.

## Proving Workflow

1. **Top-Down Statement Design, Bottom-Up Proving:**
   - Design the exact target signature and `2–4` clean helper/hypothesis boundaries top-down.
   - Prove independent helper lemmas bottom-up, checking off each against the exact target type.
   - **Continuation Gate:** Never stop, declare victory, or hand off while the target theorem remains conditional, `sorry`-bearing, or disconnected from its helpers.

2. **Modern Tactics + Parallel Prove vs. Refute Lanes:**
   - Try Lean 4's SMT-style **`grind`** alongside `omega` and `aesop` on arithmetic, congruence, and case-split goals (do not fall back to manual `rw` chains before testing `grind`).
   - For hard or ambiguous targets (especially those with `seems_false` graveyard hand-backs), split into two parallel lanes:
     - **Prove lane:** `grind` / `omega` / `aesop` / structural induction / `lts_wiki_search` reuse.
     - **Refute / Counterexample lane:** `decide` / `native_decide` / `#eval` / Python witness search on small `N` to falsify before sinking compute.

3. **Mandatory Vacuity & Trivial-Model Probe (Before Submitting Fast Open-Problem Proofs):**
   - Any fast proof of an open or high-difficulty problem is suspect until it passes a vacuity probe:
     1. Attempt `exfalso; ...` — try to prove `False` directly from the theorem's hypotheses.
     2. Instantiate degenerate cases (`N = 0, 1`, empty sets/lists, boundary endpoints) to catch `Nat` subtraction truncating at `0`, missing `Nat.Prime` / positivity guards, or flipped quantifiers.
   - If hypotheses entail `False` or the statement holds trivially for unfaithful reasons, **do not submit** — flag the formalization.

## Rationalizations to Reject

- *"The helper lemmas all compile, so the main theorem is basically done."* → **Rejected.** Unconnected helpers are zero progress; pass the continuation gate.
- *"It compiled with `type_of%` isn't needed here, `@Upstream.decl` worked locally."* → **Rejected.** In `oma` mode, value-position `@Upstream.decl` triggers `sorryAx` gate failure.
- *"`grind` wasn't in older Mathlib examples, so I'll write 40 lines of `rw`/`simp`."* → **Rejected.** Test `grind`, `omega`, and `aesop` first.
- *"The open conjecture proved in 3 lines — I'm a genius, ship it!"* → **Rejected.** Run the Mandatory Vacuity & Trivial-Model Probe first; 3-line open-problem proofs are almost always vacuous hypotheses or `Nat` truncation.
- *"I'll just run `lake update` to fix the comparator build."* → **Rejected.** `lake update` mutates `lake-manifest.json` and invalidates reproducible verification.
- *"I'll leave `simp?` / `exact?` in the file, it compiles."* → **Rejected.** Discovery tactics fail source-policy lint.
