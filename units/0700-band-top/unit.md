---
id: 0700
date: 2026-12-01
type: formalization
title: "BandTop.lean: the top term at the bottom of its band, block T14"
refs: [lean_stage3/Stage3/BandTop.lean::cos_phaseTheta_sub, lean_stage3/Stage3/BandTop.lean::top_term_cos, lean_stage3/Stage3/BandTop.lean::top_plus_round, lean_stage3/Stage3/BandTop.lean::zTrunc_bandLo_split, lean_stage3/Stage3/BandTop.lean::bracket_pos]
supersedes: []
follows: 0698
context: unit 0698 left the goal at the bottom of band M as the main sum at the one height 2π·M² against a fixed number; Julian named the step: the top term n = M, whose phase by hand is −π·M² − π/8 plus a small error, so that it cancels half against the rounding term; this unit proves that with M free
sealed: false
---

**Question.** Block `T14` of `table_to_proof.md` (`design` table_to_proof.md#t14). At the bottom of band `M`, with `M` free, what is the term `n = M` of the main sum, and what is left when it is joined with the rounding term?

**What was proved.** `module_lines` 316 lines, `theorems_proved` 9 theorems, `defs` 0 definitions, `pins` 5 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

The phase from the tree's Stirling series. `exp_phaseTheta` says `phaseTheta t` and `Im logG(1/4 + it/2) − (t/2)·log π` have the same exponential; it joins `BandPolar.gammaR_polar` with `Stirling.exp_logG`. `cos_phaseTheta_sub` reads any cosine of the phase from `logG`. `im_stirMain3` writes out the imaginary part of the Stirling main part. `log_one_sub_bounds` and `abs_sig3_le` size its two small pieces.

The top term. `top_term_cos` says: for every `M ≥ 1` there is an `E` with `|E| ≤ 1/bandLo M` such that `cos(phaseTheta (bandLo M) − bandLo M·log M) = (−1)^M·cos(π/8 − E)`. The integers are used twice. `t/2π = M²` exactly at the bottom of the band, so `(t/2)·log(t/2) − (t/2)·log π − t·log M` is zero. And `M²` has the parity of `M`.

The cancellation. `top_plus_round` joins the term `n = M` with the rounding term of unit 0698: together they are `(−1)^M·M^(−1/2)·(2·cos(π/8 − E) − cos(π/8))`. `zTrunc_bandLo_split` writes `zTrunc (k+1)` at the bottom of its band as the main sum over `n` from `1` to `k` plus that number.

**The goal that did not close.** `open_goals` 1 goal: `0 < |zTrunc (k+1) (bandLo (k+1))|`. The steps changed it: the top term and the rounding term are gone, and one number stands in their place. Its size is proved through the bound on `E`. Its sign is proved by `bracket_pos`. The goal still holds the main sum over `n` from `1` to `k` at the one height. It is recorded as OPEN in the block and is not a theorem of the module.

**A mistake, kept.** Earlier replies took the size of the phase to be out of the tree's reach. I had opened only the loose bounds `re_digamma_sub_log_le` and `theta_sub_le_sharp'`. The Stirling series `StirlingSeries.im_logG_ball` was in the tree the whole time, and a grep of `map/ALL.md` for it found it at once.

**A second mistake, kept.** This unit first said the number left has "known sign and size". Only the size was a theorem then; the sign was by hand. Julian named it. `bracket_pos` now proves it: for `M ≥ 1` and `|E| ≤ 1/bandLo M`, `0 < 2·cos(π/8 − E) − cos(π/8)`. The integers enter once: `M ≥ 1` gives `M² ≥ 1`, so `bandLo M ≥ 2π`; then `|π/8 − E| < π/3` and the cosine is above `1/2`.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 2 compiles. In the scratch file: `scratch_passes` 4 passes, `scratch_fails` 2 fails. `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8912 jobs, package at `jobs_package` 9063. `steps_skipped` 0 steps. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: the main sum over `n ≤ M − 1` at the height `2π·M²`, with its signs, for every `M`.
