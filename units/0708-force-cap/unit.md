---
id: 0708
date: 2026-12-03
type: formalization
title: "ForceCap.lean: the goal of the table route is a cap on the restoring force, block T21"
refs: [lean_stage3/Stage3/ForceCap.lean::cap_iff_right, lean_stage3/Stage3/ForceCap.lean::rowsLower_of_cap, lean_stage3/Stage3/ForceCap.lean::cap_of_rowsLower, lean_stage3/Stage3/ForceCap.lean::cap_half_iff_rh, lean_stage3/Stage3/ForceCap.lean::cap_sevenEighths]
supersedes: []
follows: 0707
context: Julian asked whether the restoring force of his closed loop had been checked against the day's goal; read closedloop.md and joints.md T4, S1; the goal at θ reads as a cap of (2θ − 1)·log b on the force at every zero; he said check and write; proved in a scratch file, then moved into the tree; no prereg, no verdict
sealed: false
---

**Question.** Block `T21` of `table_to_proof.md` (`design` table_to_proof.md#t21). How does the restoring force of the closed loop stand to the goal of the table route, `TableLower.StmtRowsLower θ` for θ between one half and one?

**What was proved.** `module_lines` 132 lines, `theorems_proved` 7 theorems, `defs` 1 definition, `pins` 5 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`StmtForceCap b θ` says every nontrivial zero has restoring force at most `(2θ − 1)·log b` at base `b`. `cap_iff_right` says the cap holds exactly when no nontrivial zero lies right of `θ`; the side left of the line comes free, since the mirror of a zero is a zero. `cap_of_rowsLower` says the goal at `θ` gives the cap at `θ`, through π from below and the Landau criterion. `rowsLower_of_cap` says the cap at `θ` gives the goal at every `θ'` above `θ`, through block T19. So the goal of the table route is the cap on the force, graded by `θ`.

`cap_half_iff_rh` says the cap at one half, a force of nothing at every zero, is the Riemann hypothesis; `ClosedLoopJoin.rh_iff_force_zero` had this at the closed loop's own scale. `cap_sevenEighths` says OpenAI's seven-eighths statement, as a hypothesis, gives the cap at seven eighths: a force of at most three quarters of `log b`.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 1 compile. In the scratch file: `scratch_passes` 1 pass, `scratch_fails` 0 fails. `open_goals` 1 goal, `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8852 jobs, package at `jobs_package` 9070. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: a cap below three quarters of `log b`, which is the goal between one half and seven eighths. The closed loop's reason for the force, that the integers force the offset one half at every doubling, is not a Lean argument that reaches the zeros.
