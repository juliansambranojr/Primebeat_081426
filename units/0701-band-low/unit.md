---
id: 0701
date: 2026-12-01
type: formalization
title: "BandLow.lean: the main sum at the bottom of its band, and the join of the ends, block T15"
refs: [lean_stage3/Stage3/BandLow.lean::phase_bandLo, lean_stage3/Stage3/BandLow.lean::ends_join, lean_stage3/Stage3/BandLow.lean::low_term_cos, lean_stage3/Stage3/BandLow.lean::zTrunc_bandLo_alt]
supersedes: []
follows: 0700
context: unit 0700 left four open items; Julian asked for work on all four; this unit holds a step with M free on the first two (the bottom end and the top end) and records that the other two got no step
sealed: false
---

**Question.** Block `T15` of `table_to_proof.md` (`design` table_to_proof.md#t15). With `M` free: what is each term of the main sum at the bottom of band `M`, and how does the top end of band `M` relate to the bottom end of the next band?

**What was proved.** `module_lines` 246 lines, `theorems_proved` 6 theorems, `defs` 1 definition, `pins` 4 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

The phase for any `x`. `phase_bandLo` gives one `E` with `|E| ≤ 1/bandLo M` such that, for every `x`, `cos(phaseTheta (bandLo M) − x) = cos(bandLo M·log M − π·M² − π/8 + E − x)`. Its size part repeats `BandTop.top_term_cos` line for line.

The top end. `ends_join` says `|zTrunc (M+1) (bandLo (M+1)) − zTrunc M (bandHi M)| ≤ 2·(M+1)^(−1/2)/bandLo (M+1)`, for every `M`. The integers enter through `bandHi M = bandLo (M+1)`: the two ends are one height, and the main sums agree there. The bound shrinks with `M`; no growing factor is lost.

The bottom end, term by term. `lowR M k` is `bandLo M·(−log(1 − k/M) − k/M − (k/M)²/2)`. `low_term_cos` says the term `n = M − k` has cosine `(−1)^(M+k)·cos(π/8 − E − lowR M k)`, the same `E` for every `k < M`. The integers enter twice: `2π·M·k` is full turns, and `k²` has the parity of `k`. `lowR_zero` and `lowR_nonneg` give `lowR M 0 = 0` and `0 ≤ lowR M k`.

The sum. `zTrunc_bandLo_alt` writes `zTrunc M (bandLo M)` as `(−1)^M` times `2·Σ_(k<M) (−1)^k·(M − k)^(−1/2)·cos(π/8 − E − lowR M k) − M^(−1/2)·cos(π/8)`.

**The goals that did not close.** `open_goals` 2 goals. First, `0 < |zTrunc M (bandLo M)|`. The steps changed it: no phase of the Gamma factor and no full turn is left. It holds the sum over `k < M` with signs `(−1)^k`; `M` enters through the weights and through `lowR M k`. Second, the top end of band `M`: it follows from the bottom end of band `M+1` only where that one is above the bound of `ends_join`.

**What got no step.** `items_stepped` 2 of the four items got a step; `items_unstepped` 2 did not. The extrema (`hgoal` of `BandExtrema.zTrunc_pos_of_tails`) got none. For the bound on `Z(t) − zTrunc M t` I only searched: `map/ALL.md` holds `ZetaEM.zeta_eq_em` and `ApproxShift.approxFE`, and no formula for zeta with a sum of length `M` at height `2π·M²`.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 2 compiles. In the scratch file: `scratch_passes` 2 passes, `scratch_fails` 3 fails. `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8913 jobs, package at `jobs_package` 9064. `steps_skipped` 0 steps. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: the sum over `k < M` with signs `(−1)^k` at the bottom end, for every `M`; a step at the extrema; a formula for zeta with a sum of length `M`.
