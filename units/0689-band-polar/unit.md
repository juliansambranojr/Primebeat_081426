---
id: 0689
date: 2026-12-01
type: formalization
title: "BandPolar.lean: the polar form of the Gamma factor and the line function, block T8"
refs: [lean_stage3/Stage3/BandPolar.lean::gammaR_polar, lean_stage3/Stage3/BandPolar.lean::lineRe_eq]
supersedes: []
follows: 0688
context: unit 0688 defined the named approximant with the size of the Gamma factor and the tree's phase; this unit proves that the phase is the argument of the Gamma factor on the line, which is what lets the approximant be compared with the line function; it was proved in a scratch file first and moved into the tree on Julian's word
sealed: false
---

**Question.** Block `T8` of `table_to_proof.md` (`design` table_to_proof.md#t8). Is the tree's phase `Stage3.phaseTheta` the argument of `Gammaℝ` on the line, and what does the line function read through it?

**What was proved.** `module_lines` 138 lines, `theorems_proved` 4 theorems, `defs` 0 definitions, `pins` 2 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`gammaR_half_pos` says `Gammaℝ (1/2)` is a positive real. `gammaR_line_eq` says the Gamma factor on the line is its value at `1/2` times the exponential of `i` times the integral of its logarithmic derivative. The proof is an ODE argument: the product with the inverse exponential has slope zero. `gammaR_polar` says `Gammaℝ (1/2 + t i) = ‖Gammaℝ (1/2 + t i)‖·exp(i·phaseTheta t)`; the real part of that integral is `phaseTheta t` by `LevinsonSize.gamma_part_eq`. `lineRe_eq` says `lineRe t` is `‖Gammaℝ (1/2 + t i)‖` times the real part of `exp(i·phaseTheta t)·ζ(1/2 + t i)`.

**What it gives.** `BandTrunc.bandF M t` is the same size of the Gamma factor times `zTrunc M t`. So the margin of `StmtBandMarginAt` reads `|Z(t) − zTrunc M t| < |zTrunc M t|`, with `Z` the real part above.

**What is and is not here.** Identities for every real `t`. No bound.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 1 compile. In the scratch file before that: `scratch_passes` 3 passes, `scratch_fails` 2 of them with an error or an open goal. `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8903 jobs, package at `jobs_package` 9059. `steps_skipped` 0 steps. Loop version `loop_version` 30, `loop_edits` 0 edits.

What the next slice needs: a lower bound on the size of `zTrunc M t` at the points of a run, for every `M`.
