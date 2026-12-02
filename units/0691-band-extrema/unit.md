---
id: 0691
date: 2026-12-01
type: formalization
title: "BandExtrema.lean: the truncation at its extrema for every M, block T10"
refs: [lean_stage3/Stage3/BandExtrema.lean::extremum_eq, lean_stage3/Stage3/BandExtrema.lean::extremum_identity, lean_stage3/Stage3/BandExtrema.lean::abs_zTrunc_ge_at_extremum, lean_stage3/Stage3/BandExtrema.lean::zTrunc_pos_of_tails]
supersedes: []
follows: 0690
context: Julian's target is a lower bound on the size of the truncation at the points of a run in band M, for every M at once, from the formula; this unit holds every step taken on it at the extrema, the goal that did not close, and the mistakes made on the way
sealed: false
---

**Question.** Block `T10` of `table_to_proof.md` (`design` table_to_proof.md#t10). At an extremum of `zTrunc M` in band `M`, with `M` free, what does the formula of `zTrunc` give for its size?

**What was proved.** `module_lines` 270 lines, `theorems_proved` 9 theorems, `defs` 0 definitions, `pins` 4 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries. Every theorem has `M` as a variable.

Write `φ_n = phaseTheta t − t·log n`, `ω_n = phasePoint t / 2 − log π / 2 − log n`, `θ' = ω_1`, `r'` for the slope of the rounding term, and `Tc`, `Ts` for the cosine and sine sums over `n` from `2` to `M` with weights `n^(−1/2)`.

Step one: `hasDerivAt_phaseTheta`, `hasDerivAt_mainSum` and `hasDerivAt_roundTerm` give the slopes. Step two: `extremum_eq` says that at an extremum twice the sine sum over `n` from `1` to `M`, each term times `ω_n`, equals `r'`. Step three: `extremum_identity` solves the term `n = 1` from the value and from that equation and joins them with `cos² + sin² = 1`; `abs_zTrunc_ge_at_extremum` reads it as `2·√(θ'² − (r'/2 − Ts)²) ≤ |θ'|·(|zTrunc M t| + |roundTerm M t| + 2·|Tc|)`. Step four: `abs_Tc_le` and `abs_Ts_le` bound each sum by the sum of its weights.

**The goal that did not close.** `open_goals` 1 goal. `zTrunc_pos_of_tails` proves `0 < |zTrunc M t|` from the hypothesis `hgoal`: `|θ'|·(|roundTerm M t| + 2·|Tc|) < 2·√(θ'² − (r'/2 − Ts)²)`. `hgoal` is proved for no `M`. It holds the two sums `Tc` and `Ts`, each of `M − 1` terms.

**The lost factor.** `hgoal` needs `2·|Tc|` below `2`. The size step bounds `|Tc|` by the sum of the weights, which is `weight_2` 0.7071 plus `weight_3` 0.5774, that is `weights_M3` 1.2845, at `M = 3`, and grows like `2√M`. So the route through the sizes of the terms fails from `M` equal to `lost_from_M` 3. The goal needs the signs of the terms.

**Mistakes on the way, kept.** The first statement of the step had the bound `(bandHi M)^(−3/4)`; no file or run gave that exponent. Its proof ended with `done` right after `unfold`, with no step taken, and I reported it as a goal that did not close. I then named an outcome smaller than the target and met it. The extrema were taken as the rule for the points, though a band can hold one more zero than extrema. The identity holds for any phases that satisfy the extremum equation; it uses nothing about the integers past `n = 1`.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 1 compile. In the scratch file before that: `scratch_passes` 6 passes, `scratch_fails` 5 of them with an error or an open goal. `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8903 jobs, package at `jobs_package` 9059. `steps_skipped` 0 steps. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: the sizes of `Tc` and `Ts` at the points of a run, with their signs, for every `M`.
