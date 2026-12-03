---
id: 0705
date: 2026-12-03
type: formalization
title: "RowsHalfPlane.lean: a zero-free half-plane gives the rows from below, block T19"
refs: [lean_stage3/Stage3/RowsHalfPlane.lean::rowsLower_of_zeroFree, lean_stage3/Stage3/RowsHalfPlane.lean::rowsLower_of_sevenEighths]
supersedes: []
follows: 0704
context: Julian asked whether the 7/8 lemma of the session was proved in Lean; it was, in a scratch file, with OpenAI's 7/8 statement as a hypothesis; he said yes to pinning it; moved into the tree; the rebuild of OpenAI's proof on this machine failed in a dependency and was dropped; no prereg, no verdict
sealed: false
---

**Question.** Block `T19` of `table_to_proof.md` (`design` table_to_proof.md#t19). The goal is the hypothesis of `TableLandauClose.rh_of_table`: `TableLower.StmtRowsLower θ` for every θ in (1/2, 1). What does a zero-free half-plane give toward it?

**What was proved.** `module_lines` 115 lines, `theorems_proved` 4 theorems, `defs` 0 definitions, `pins` 2 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`rowsLower_of_zeroFree` says a zero-free half-plane right of B, with B in [1/2, 1), gives `StmtRowsLower θ'` for every θ' above B. It composes `ThetaPi.schoenfeldWeakTheta_of_zeroFree` with two new steps. `pi_bound_no_log` spends the `log²` of that π bound as a small power of x. `rowsLower_of_piTheta` turns the π bound into the rows from below, through `TableLower.cellResid_zero`.

`rowsLower_of_sevenEighths` takes as a hypothesis the statement of OpenAI's `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`. With it, the goal holds for every θ above 7/8. OpenAI's proof is not in this tree. A rebuild of it on this machine failed in its rellich-kondrachov dependency.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 2 compiles. In the scratch file: `scratch_passes` 1 pass, `scratch_fails` 1 fail. `open_goals` 1 goal, `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8782 jobs, package at `jobs_package` 9068. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: the goal for θ in (1/2, 7/8]. Liu's half-plane at `liu_bound` 0.874957 was not opened.
