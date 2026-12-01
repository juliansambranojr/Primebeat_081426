---
id: 0688
date: 2026-12-01
type: formalization
title: "BandTrunc.lean: the named F and the margin of one band, block T7"
refs: [lean_stage3/Stage3/BandTrunc.lean::bandHi_eq_bandLo_succ, lean_stage3/Stage3/BandTrunc.lean::signChanges_of_marginAt]
supersedes: []
follows: 0687
context: unit 0687 proved that a margin statement for any approximant gives the Riemann hypothesis and the table's two square-root statements; Julian set the target as that statement for one named approximant, and the next step as its definition in Lean with the margin of one band stated in the tree's objects
sealed: false
---

**Question.** Block `T7` of `table_to_proof.md` (`design` table_to_proof.md#t7). What is the named `F` in the tree's own objects, and what does its margin on one band say as a Lean statement?

**What was built.** `module_lines` 122 lines, `theorems_proved` 4 theorems, `defs` 9 definitions, `pins` 2 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

Band `M` runs from `bandLo M = 2π·M²` to `bandHi M = 2π·(M+1)²`. `mainSum M t` is the truncation: twice the sum over `n` from `1` to `M` of `n^(−1/2)·cos(phaseTheta t − t·log n)`, with the tree's continuous phase `Stage3.phaseTheta`. `roundP M t` is the rounding `√(t/2π) − M`. `c0 p` is `cos(2π(p² − p − 1/16)) / cos(2π p)`. `roundTerm M t` is `(−1)^(M+1)·(t/2π)^(−1/4)·c0 (roundP M t)`. `zTrunc` is their sum. `bandF M t` is `zTrunc M t` times the size of the Gamma factor, `‖Gammaℝ (1/2 + t i)‖`, so that it stands at the scale of `BandMargin.lineRe`.

`StmtBandMarginAt M` says: there is a strictly increasing run of `k + 1` points in `(bandLo M, bandHi M]` such that `bandF M` changes sign between consecutive points, `|lineRe − bandF M| < |bandF M|` at every point, and the band's zero count `allCount (bandHi M) − allCount (bandLo M)` is at most `k`.

`bandHi_eq_bandLo_succ` says the bands tile the heights. `signChanges_of_marginAt` takes `StmtBandMarginAt M` and returns the same run with the sign changes of `Λ(1/2 + t i)` itself, the band's count, and `k ≤ lineCount (bandHi M)`.

**What is and is not here.** `StmtBandMarginAt M` is a statement and is proved for no `M`. The identity behind the Gamma factor, `Λ(1/2 + t i) = ‖Gammaℝ (1/2 + t i)‖·Z(t)` with Hardy's function, is not proved here. `c0` uses Lean's division, so it is `0` at the two roundings where its denominator vanishes. The sign changes are counted against the zeros on the line up to the band's top; the count against the zeros above the band's bottom is not here, so the bands do not yet add up to `BandMargin.StmtBandMargin`.

**The build.** `errors_first` 0 error lines on the first build, so `roots` 0 root causes. `builds` 1 compile of the module. The module was compiled first as a scratch file in `scratch_passes` 1 pass with `scratch_fails` 0 failures. `hyps_dropped` 0 hypotheses dropped, `extra_theorems` 0 theorems outside the block, `assumed_pins` 1 ASSUMED pin in `PINS.md`, `traps_added` 0 rows. Module at `jobs_module` 8902 jobs, package at `jobs_package` 9056. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 30, with `loop_edits` 0 edits to `LOOP.md`.

What the next slice needs: the band-relative count, then `StmtBandMarginAt M` for one `M`.
