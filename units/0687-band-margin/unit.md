---
id: 0687
date: 2026-12-01
type: formalization
title: "BandMargin.lean: the band margin gives the Riemann hypothesis, block T6"
refs: [lean_stage3/Stage3/BandMargin.lean::signChange_of_margin, lean_stage3/Stage3/BandMargin.lean::rh_of_bandMargin, lean_stage3/Stage3/BandMargin.lean::wobbleSqrt_of_bandMargin, lean_stage3/Stage3/BandMargin.lean::cellsSqrt_of_bandMargin]
supersedes: []
follows: 0686
context: `lean_stage3/design/table_to_proof.md` leaves one open line, `WobbleSqrt`, and names the next step as the wobble written through the truncation at its own band; a candidate for that step compares an approximant with zeta at the approximant's sign changes; this unit proves the chain from that comparison to the target, with the comparison as a hypothesis
sealed: false
---

**Question.** Block `T6` of `table_to_proof.md` (`design` table_to_proof.md#t6). Suppose a function `F` changes sign along a run of points, the line function stays inside the margin `|F|` of `F` at each point, and the run has at least as many sign changes as zeta has zeros up to that height. Does the Riemann hypothesis follow, and `WobbleSqrt` with it?

**What was proved.** `module_lines` 116 lines, `theorems_proved` 5 theorems, `defs` 2 definitions, `pins` 4 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`lineRe t` is the real part of `Λ(1/2 + t i)`, the function whose sign changes the tree already counts. `StmtBandMargin` says: past every height `T` there is a height `T'`, a strictly increasing run of `k + 1` points in `(0, T']` and a function `F`, such that `F` changes sign between consecutive points, `|lineRe − F| < |F|` at every point, and `allCount T' ≤ k`.

`sign_of_margin` says that inside the margin the two values have the same sign: `|x − F| < |F|` gives `x·F > 0`. `signChange_of_margin` carries a sign change of `F` to the line function. `rh_of_bandMargin` takes `StmtBandMargin` and gives `RiemannHypothesis`. `wobbleSqrt_of_bandMargin` takes it and gives `HalfSieve.WobbleSqrt`. `cellsSqrt_of_bandMargin` takes it and gives the table's cells at square-root size, `CellResidual.CellsSqrt C r₀` for some `C` and `r₀`.

The proof of `rh_of_bandMargin` uses four theorems of the tree. `LineCount.signChanges_le_line_count` turns the `k` sign changes into `k` zeros on the line up to `T'`. `LineCount.lineCount_le_allCount` and the count `allCount T' ≤ k` make the zeros on the line all of the zeros up to `T'`. `Turing.defect_mono` carries that down to every height below `T'`, and `Defect.rh_iff_defect_zero` closes.

**What is and is not here.** `F` is any function. The module holds no truncation, no Riemann-Siegel formula and no zero count. `StmtBandMargin` is a hypothesis of the three closing theorems and is not proved. It is a statement about zeta on the line and holds no table object. The table enters at the conclusions: `WobbleSqrt` is the sieve's rounding over the primes up to `√N`, and `CellsSqrt` is the table's cells; both follow through `RiemannHypothesis`. It asks for a sign change of `F` for every zero, so it holds only where the zeros are simple and on the line.

**The build.** `errors_first` 0 error lines on the first build, so `roots` 0 root causes. `builds` 2 compiles of the module; the second followed the added theorem `cellsSqrt_of_bandMargin`. The whole proof was compiled first as a scratch file in `scratch_passes` 1 pass with `scratch_fails` 0 failures. `hyps_dropped` 0 hypotheses dropped, `extra_theorems` 0 theorems outside the block, `assumed_pins` 1 ASSUMED pin in `PINS.md`, `traps_added` 0 rows. Module at `jobs_module` 8901 jobs, package at `jobs_package` 9055. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 30, with `loop_edits` 0 edits to `LOOP.md`.

What the next slice needs: `StmtBandMargin` itself, band by band, for one named `F`.
