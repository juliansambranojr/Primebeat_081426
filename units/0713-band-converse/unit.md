---
id: 0713
date: 2026-12-03
type: formalization
title: "BandConverse.lean: RH with simple zeros gives the band margin, block T26"
refs: [lean_stage3/Stage3/BandConverse.lean::flip, lean_stage3/Stage3/BandConverse.lean::run_of, lean_stage3/Stage3/BandConverse.lean::bandMargin_of_rh_simple, lean_stage3/Stage3/BandConverse.lean::bandMargin_iff]
supersedes: []
follows: 0712
context: The reply found that the band margin leaves the approximant free and offered the converse, RH with simple zeros gives the margin, in Lean; Julian said go; proved in a scratch file, then moved into the tree on his ask to move the files out of scratch; no prereg, no verdict
sealed: false
---

**Question.** Block `T26` of `table_to_proof.md` (`design` table_to_proof.md#t26). With the approximant free, does the Riemann hypothesis with every zero simple give the band margin, so that the band margin is exactly the goal?

**What was proved.** `module_lines` 370 lines, `theorems_proved` 14 theorems, `defs` 2 definitions, `pins` 4 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

Take the approximant to be the line function itself; the margin then says the line function is nonzero at the run's points. `flip` says a simple zero on the line flips the sign of the line function: near the zero, zeta is the distance to the zero times a function that does not vanish there, the completed function is real on the line, so the line function is the distance in height times a factor of fixed sign.

`run_of` builds a run as long as the zero count at every height where the line function is nonzero, by induction on the count: drop the highest zero, take the run to just below it, add the height. `bandMargin_of_rh_simple` picks a height that is no zero's ordinate and reads the margin off the run. `bandMargin_iff` joins it with `ChainHalfZeros.bandMargin_simple`: the band margin is the Riemann hypothesis with every zero simple.

**The build.** In the tree: `errors_first` 0 error lines, `builds` 2 compiles; the second added the block header the pre-commit asked for. Module at `jobs_module` 8903 jobs, package at `jobs_package` 9075. Loop version `loop_version` 30, `loop_edits` 0 edits. In the scratch file: `scratch_passes` 1 pass, `scratch_fails` 1 fail.

What remains: nothing in the block. With the approximant free the band margin is the goal itself; the band route has content only with the truncation `bandF M`, through `StmtRSBound` and `StmtBandRun` of block `T24`.
