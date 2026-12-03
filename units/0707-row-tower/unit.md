---
id: 0707
date: 2026-12-03
type: formalization
title: "RowTower.lean: one step for all the old terms of the sieve, and the tower the steps make, block T20"
refs: [lean_stage3/Stage3/RowTower.lean::pattern_and_slack, lean_stage3/Stage3/RowTower.lean::step_dvd_rows, lean_stage3/Stage3/RowTower.lean::slack_split, lean_stage3/Stage3/RowTower.lean::mid_repeat, lean_stage3/Stage3/RowTower.lean::tower_step]
supersedes: []
follows: 0706
context: today's chain of inheritances ran T16, T17, T18, then pattern_and_slack in scratch; Julian asked what gets inherited after pattern_and_slack; the answer was that the slack inherits the pattern, as a tower of nested steps; he said yes to writing it in Lean; proved in a scratch file, then moved into the tree with pattern_and_slack; no prereg, no verdict
sealed: false
---

**Question.** Block `T20` of `table_to_proof.md` (`design` table_to_proof.md#t20). After `pattern_and_slack`, what does the slack inherit down the rows of the table?

**What was proved.** `module_lines` 227 lines, `theorems_proved` 14 theorems, `defs` 3 definitions and one abbreviation, `pins` 5 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

The step of a set of primes is the order of two mod the product of its odd primes. `pattern_step` says: at row `n + k·D`, with `D` the step of the primes of row `n`, the rounding sum is the rounding sum of row `n` plus the slack, the terms whose set holds a newer prime. `pattern_and_slack` is the same with the step named as a number at least one; it was proved in scratch earlier the same day and comes into the tree here.

`step_dvd_rows` says the steps nest: the step of row `n` divides the step of every later row. `slack_split` says the slack over the primes of row `n` is the middle terms plus the slack over the primes of a later row `n'`. `mid_repeat` says the middle terms repeat with the step of row `n'`. `tower_step` joins them: at a row that both steps reach, the rounding sum is the sum at row `n`, plus the middle terms read at row `n'`, plus the slack over row `n'`.

These are identities. The top slack carries almost all of the sum, and less the smooth part it is the wobble less a constant, so a bound on it is the goal again.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 1 compile. In the scratch file: `scratch_passes` 2 passes, `scratch_fails` 1 fail. `open_goals` 1 goal, `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8840 jobs, package at `jobs_package` 9069. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: `TableLower.StmtRowsLower θ` for θ between one half and seven eighths.
