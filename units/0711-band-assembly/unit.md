---
id: 0711
date: 2026-12-03
type: formalization
title: "BandAssembly.lean: the margin band by band, and the Riemann–Siegel bound with a run per band, block T24"
refs: [lean_stage3/Stage3/BandAssembly.lean::marginAt_of_run, lean_stage3/Stage3/BandAssembly.lean::chain_floor, lean_stage3/Stage3/BandAssembly.lean::band_good, lean_stage3/Stage3/BandAssembly.lean::all_good, lean_stage3/Stage3/BandAssembly.lean::rh_of_bands, lean_stage3/Stage3/BandAssembly.lean::chain_bands]
supersedes: []
follows: 0710
context: Julian asked for the work that closes the band margin with simple zeros, then said to write the Lean; the floor statements followed his go on the floor closing the chain; proved in a scratch file, then moved into the tree on his ask to move the files out of scratch; no prereg, no verdict
sealed: false
---

**Question.** Block `T24` of `table_to_proof.md` (`design` table_to_proof.md#t24). Does the margin of each band alone, with the named truncation `bandF M`, close the chain, and what does it take from the Riemann–Siegel bound?

**What was proved.** `module_lines` 277 lines, `theorems_proved` 11 theorems, `defs` 2 definitions, `pins` 6 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`band_good` says the margin of one band puts every zero of that band's slab on the line and makes it simple: the run's sign changes are distinct zeros of the slab, and the slab's count is at most their number. `all_good` covers every nontrivial zero, since the bands cover the positive heights and the conjugate covers the rest. `rh_of_bands` and `chain_bands` say the margin at every band gives the Riemann hypothesis, every zero simple, and `WobbleSqrt`.

`StmtRSBound E` says the line function is within `E` of the truncation on every band. `StmtBandRun E M` says band `M` has a run where the truncation changes sign, stays above `E` in size at each point, and has at least as many sign changes as the band has zeros. `marginAt_of_run` says the two give the margin of the band, and `chain_floor` says the bound with a run at every band gives the chain.

**The build.** In the tree: `errors_first` 0 error lines, `builds` 2 compiles; the second added the block header the pre-commit asked for. Module at `jobs_module` 8903 jobs, package at `jobs_package` 9075. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: `StmtRSBound E` for an explicit `E` (Gabcke's remainder is not in Lean), and `StmtBandRun E M` at every band.
