---
id: 0710
date: 2026-12-03
type: formalization
title: "ChainHalfZeros.lean: the band margin gives RH, simple zeros and WobbleSqrt, block T23"
refs: [lean_stage3/Stage3/ChainHalfZeros.lean::wobble_eq, lean_stage3/Stage3/ChainHalfZeros.lean::psi_half_step, lean_stage3/Stage3/ChainHalfZeros.lean::signChanges_set, lean_stage3/Stage3/ChainHalfZeros.lean::bandMargin_counts, lean_stage3/Stage3/ChainHalfZeros.lean::bandMargin_simple, lean_stage3/Stage3/ChainHalfZeros.lean::chain]
supersedes: []
follows: 0709
context: Julian asked for the whole chain laid out in the reply before, in Lean; proved in a scratch file, then moved into the tree on his ask to move the files out of scratch; no prereg, no verdict
sealed: false
---

**Question.** Block `T23` of `table_to_proof.md` (`design` table_to_proof.md#t23). Does the band margin of block `T6` give the Riemann hypothesis, every zero simple, and `WobbleSqrt`, in Lean?

**What was proved.** `module_lines` 209 lines, `theorems_proved` 7 theorems, `defs` 1 definitions, `pins` 6 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`wobble_eq` says the wobble is the residual's change from the square root of `N` to `N`. `psi_half_step` says the change of `ψ(y) − y` from the square root of `x` to `x` is the zeros' partial sum at `x` less the same sum at the square root, within the explicit formula's error at both ends. `signChanges_set` says strict sign changes of the line function give as many distinct zeros up to the height.

`bandMargin_counts` says the band margin makes the line count the whole count past every height. `bandMargin_simple` says the band margin makes every nontrivial zero simple: the sign changes are distinct zeros, the whole count weighted by order is at most their number, so each order is one; below the axis by the conjugate. `chain` joins them: the band margin gives the Riemann hypothesis, every zero simple, and `WobbleSqrt`.

**The build.** In the tree: `errors_first` 0 error lines, `builds` 2 compiles; the second added the block header the pre-commit asked for. Module at `jobs_module` 8902 jobs, package at `jobs_package` 9075. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: `StmtBandMargin` itself. Block `T26` (unit `0713`) shows it is the Riemann hypothesis with every zero simple.
