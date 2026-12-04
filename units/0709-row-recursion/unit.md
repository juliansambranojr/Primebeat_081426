---
id: 0709
date: 2026-12-03
type: formalization
title: "RowRecursion.lean: the one-row recursion is the open leaf of the table route, block T22"
refs: [lean_stage3/Stage3/RowRecursion.lean::rowsLower_of_recursion, lean_stage3/Stage3/RowRecursion.lean::rh_of_recursion, lean_stage3/Stage3/RowRecursion.lean::recursion_of_rh, lean_stage3/Stage3/RowRecursion.lean::rh_iff_recursion, lean_stage3/Stage3/RowRecursion.lean::recursion_sevenEighths]
supersedes: []
follows: 0708
context: Julian asked what the table route has to bound and said each row is bounded by what came before; the reply wrote that as a one-row recursion on the depth-one cells; he asked whether it is the price that closes the proof, and said yes to writing the block; proved in a scratch file, then moved into the tree; no prereg, no verdict
sealed: false
---

**Question.** Block `T22` of `table_to_proof.md` (`design` table_to_proof.md#t22). Does Julian's "bounded by what came before", written as a recursion from each row's depth-zero cell to the next, close the table route, and what does it cost?

**What was proved.** `module_lines` 204 lines, `theorems_proved` 7 theorems, `defs` 1 definition, `pins` 5 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`StmtRowRecursion θ` says every ladder from one to two has its depth-one cell at least the floor of the row before times `2^θ − 1`, from some row on. `cell_one_eq` says the depth-one cell is the depth-zero cell less the depth-zero cell of the row before. `rowsLower_of_recursion` says the recursion gives the goal at `θ`: each row's floor is the floor of the row before times `2^θ`, and the first rung is bounded by `CellResidual.base_bound`. `rh_of_recursion` says the recursion at every `θ` between one half and one gives the Riemann hypothesis, through `TableLandauClose.rh_of_table`.

`recursion_of_zeroFree` says a zero-free half-plane gives the recursion right of it, from the two-sided bound on the residual of block T19. `recursion_of_rh` says the Riemann hypothesis gives the recursion at every `θ` above one half, and `rh_iff_recursion` joins the two directions. So the recursion is the Riemann hypothesis in the table's own terms: it closes the proof, and it costs exactly that. `recursion_sevenEighths` says OpenAI's seven-eighths statement, as a hypothesis, gives the recursion above seven eighths.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 1 compile. In the scratch file: `scratch_passes` 1 pass, `scratch_fails` 1 fail. `open_goals` 1 goal, `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8853 jobs, package at `jobs_package` 9071. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: a proof of `StmtRowRecursion θ` for `θ` between one half and seven eighths, the depth-one cell bounded below by the row before. It is the open leaf of the table route.
