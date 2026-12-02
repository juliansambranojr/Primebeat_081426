---
id: 0700
date: 2026-12-01
type: formalization
title: "BandTop.lean: the top term at the bottom of its band, block T14"
refs: [lean_stage3/Stage3/BandTop.lean::cos_phaseTheta_sub, lean_stage3/Stage3/BandTop.lean::top_term_cos, lean_stage3/Stage3/BandTop.lean::top_plus_round, lean_stage3/Stage3/BandTop.lean::zTrunc_bandLo_split]
supersedes: []
follows: 0698
context: unit 0698 left the goal at the bottom of band M as the main sum at the one height 2π·M² against a fixed number; Julian named the step: the top term n = M, whose phase by hand is −π·M² − π/8 plus a small error, so that it cancels half against the rounding term; this unit proves that with M free
sealed: false
---

**Question.** Block `T14` of `table_to_proof.md` (`design` table_to_proof.md#t14). At the bottom of band `M`, with `M` free, what is the term `n = M` of the main sum, and what is left when it is joined with the rounding term?

**What was proved.** `module_lines` 291 lines, `theorems_proved` 8 theorems, `defs` 0 definitions, `pins` 4 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

The phase from the tree's Stirling series. `exp_phaseTheta` says `phaseTheta t` and `Im logG(1/4 + it/2) − (t/2)·log π` have the same exponential; it joins `BandPolar.gammaR_polar` with `Stirling.exp_logG`. `cos_phaseTheta_sub` reads any cosine of the phase from `logG`. `im_stirMain3` writes out the imaginary part of the Stirling main part. `log_one_sub_bounds` and `abs_sig3_le` size its two small pieces.

The top term. `top_term_cos` says: for every `M ≥ 1` there is an `E` with `|E| ≤ 1/bandLo M` such that `cos(phaseTheta (bandLo M) − bandLo M·log M) = (−1)^M·cos(π/8 − E)`. The integers are used twice. `t/2π = M²` exactly at the bottom of the band, so `(t/2)·log(t/2) − (t/2)·log π − t·log M` is zero. And `M²` has the parity of `M`.

The cancellation. `top_plus_round` joins the term `n = M` with the rounding term of unit 0698: together they are `(−1)^M·M^(−1/2)·(2·cos(π/8 − E) − cos(π/8))`. `zTrunc_bandLo_split` writes `zTrunc (k+1)` at the bottom of its band as the main sum over `n` from `1` to `k` plus that number.

**The goal that did not close.** `open_goals` 1 goal: `0 < |zTrunc (k+1) (bandLo (k+1))|`. The steps changed it: the top term and the rounding term are gone, and one number of known sign and size stands in their place. The goal still holds the main sum over `n` from `1` to `k` at the one height. It is recorded as OPEN in the block and is not a theorem of the module.

**A mistake, kept.** Earlier replies took the size of the phase to be out of the tree's reach. I had opened only the loose bounds `re_digamma_sub_log_le` and `theta_sub_le_sharp'`. The Stirling series `StirlingSeries.im_logG_ball` was in the tree the whole time, and a grep of `map/ALL.md` for it found it at once.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 1 compile. In the scratch file: `scratch_passes` 3 passes, `scratch_fails` 1 at the open goal. `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8912 jobs, package at `jobs_package` 9063. `steps_skipped` 0 steps. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: the main sum over `n ≤ M − 1` at the height `2π·M²`, with its signs, for every `M`.
