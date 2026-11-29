---
id: 0630
date: 2026-11-28
type: formalization
title: "TableLandauPi.lean: the π-form Landau criterion as a statement, and RH from π and the rows from below, block B7.2.1"
refs: [lean_stage3/Stage3/TableLandauPi.lean::zeroFree_half_of_piLower, lean_stage3/Stage3/TableLandauPi.lean::rh_of_piLower, lean_stage3/Stage3/TableLandauPi.lean::rh_of_rowsLower]
supersedes: []
follows: 0629
context: the design `lean_stage3/design/table_side.md` starts the proof from the table's cells; block B7.1 turned the rows' lower bound into π's, and this block states the π-form Landau criterion and reduces RH to it
sealed: false
---

**Question.** Block `B7.2.1` of `table_side.md` (`design` table_side.md#b721). Stated as a named leaf, does the π-form Landau criterion, with π from below at every `θ` in `(1/2, 1)`, give `RiemannHypothesis`? And does the table's rows from below give it too?

**What was proved.** `module_lines` 88 lines, `theorems_proved` 3 theorems, `defs` 1 definition, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`StmtLandauPi` says: for every `θ` with `1/2 ≤ θ < 1`, if `StmtPiLower θ` holds then `ζ(s) ≠ 0` for every `s ≠ 1` with real part above `θ`. It is the criterion as a statement. Nothing here proves it.

`zeroFree_half_of_piLower` takes `StmtLandauPi` and `StmtPiLower θ` at every `θ` in `(1/2, 1)`. It gives `ζ(s) ≠ 0` for every `s` with real part above `1/2`. For real part at least `1` Mathlib's `riemannZeta_ne_zero_of_one_le_re` answers. Below that, `θ = (1/2 + s.re)/2` sits strictly between `1/2` and `s.re`, and `s ≠ 1` because `s.re < 1`. The criterion at that `θ` answers. The case split is the one in `LandauWindow.zeroFree_half_of_window`.

`rh_of_piLower` takes the same two hypotheses and gives `RiemannHypothesis`, through `LandauWindow.rh_of_zeroFree_half`. `rh_of_rowsLower` takes `StmtLandauPi` and `StmtRowsLower θ` at every `θ` in `(1/2, 1)`. It gives `RiemannHypothesis`, through `TableLower.piLower_of_rowsLower` at each `θ`.

**What is and is not here.** This is a reduction with no sizes. The criterion `StmtLandauPi` is a hypothesis of all three theorems. The rows' bound `StmtRowsLower θ` is a hypothesis of `rh_of_rowsLower`.

**Where the block and the module differ.** They do not differ. `hyps_dropped` 0 hypotheses were dropped, and `extra_theorems` 0 theorems were added. The one ASSUMED line in `PINS.md`, `assumed_pins` 1 pin, is the go for this slice, written before the build.

**The build.** `errors_first` 0 error lines on the first build, so `roots` 0 root causes. `builds` 1 compile of the module. The names and casts pass had `scratch_examples` 5 examples, all clean, in a file in the session scratchpad. `traps_added` 0 rows. Module at `jobs_module` 8782 jobs, package at `jobs_package` 9040. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 24. The retrospective made `loop_edits` 0 edits. The first build had no error, so no class needs a row. No step was skipped or reordered, so no line of `LOOP.md` needs editing.

What the next slice needs: block `B7.2.2`, the Mellin form of the table, toward a proof of `StmtLandauPi`. Block `B7.3`, the rows' bound itself, is open.
