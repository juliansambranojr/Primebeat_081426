---
id: 0698
date: 2026-12-01
type: formalization
title: "BandEnds.lean: the truncation at the two ends of its band, block T13"
refs: [lean_stage3/Stage3/BandEnds.lean::roundTerm_bandLo, lean_stage3/Stage3/BandEnds.lean::roundTerm_bandHi, lean_stage3/Stage3/BandEnds.lean::zTrunc_bandLo_eq]
supersedes: []
follows: 0697
context: Julian proposed the rule of the extrema plus the two ends of the band, after the extrema alone fell short of a full run by one point or two; unit 0699 counts that rule and checks its signs; this unit holds the Lean steps at the two ends, with M free
sealed: false
---

**Question.** Block `T13` of `table_to_proof.md` (`design` table_to_proof.md#t13). At the two ends of band `M`, with `M` free, what is `zTrunc M`?

**What was proved.** `module_lines` 117 lines, `theorems_proved` 8 theorems, `defs` 0 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`roundP_bandLo` and `roundP_bandHi` say the rounding `√(t/2π) − M` is exactly `0` at the bottom of band `M` and exactly `1` at the top. This is where the integer `M` is used: the ends are `2π·M²` and `2π·(M+1)²`, and `√(M²) = M`. `c0_zero` and `c0_one` say `c0` is `cos(π/8)` at both. `roundTerm_bandLo` gives the rounding term at the bottom as `(−1)^(M+1)·M^(−1/2)·cos(π/8)`, and `roundTerm_bandHi` gives it at the top with `M + 1` in place of `M` under the power. `zTrunc_bandLo_eq` and `zTrunc_bandHi_eq` write `zTrunc M` at each end as the main sum there plus that number.

**The goal that did not close.** `open_goals` 1 goal: `0 < |zTrunc M (bandLo M)|`, and the same at the top. The steps changed it: the rounding term is now a fixed number, and the goal holds only the main sum at the one height `2π·M²`, of `M` terms with weight `n^(−1/2)` and phase `phaseTheta (2π·M²) − 2π·M²·log n`. It is not a theorem of the module. At the extrema the goal is unit 0691's `hgoal`.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 1 compile. In the scratch file before that: `scratch_passes` 2 passes, `scratch_fails` 2 of them with an error or an open goal. `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8904 jobs, package at `jobs_package` 9062. `steps_skipped` 0 steps. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: the size of the main sum at `2π·M²`, with its signs, for every `M`.
