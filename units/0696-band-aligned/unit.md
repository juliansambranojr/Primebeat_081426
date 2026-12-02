---
id: 0696
date: 2026-12-01
type: formalization
title: "BandAligned.lean: the truncation where its sine sum is zero, block T11"
refs: [lean_stage3/Stage3/BandAligned.lean::sq_add_sq, lean_stage3/Stage3/BandAligned.lean::abs_integral_pairs_le, lean_stage3/Stage3/BandAligned.lean::zTrunc_pos_of_pairs]
supersedes: []
follows: 0691
context: the second rule tried for the points of a run in band M: the heights where the sine sum of the truncation is zero, so that every term's signed value sits in the cosine sum; this unit holds every step taken at those heights, the goal that did not close, and the first step of the session that uses the integers
sealed: false
---

**Question.** Block `T11` of `table_to_proof.md` (`design` table_to_proof.md#t11). At a height where the sine sum of the truncation of band `M` is zero, with `M` free, what does the formula give for the size of `zTrunc M`?

**What was proved.** `module_lines` 257 lines, `theorems_proved` 11 theorems, `defs` 0 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries. Every theorem has `M` as a variable.

The identities. `sq_add_sq` says the cosine sum squared plus the sine sum squared is the double sum over `(m, n)` of `(mn)^(−1/2)·cos(t·(log m − log n))`; the phase cancels. `double_sum_split` splits it into the harmonic sum and the pairs `m ≠ n`. `log_le_harmonic` and `roundTerm_sq_le` size the harmonic sum and the rounding term in band `M`.

The integer steps. `log_sub_log_ge` and `abs_log_sub_log_ge` turn "different integers are at least `1` apart" into `|log m − log n| ≥ |m − n|/max m n`. `abs_integral_cos_le` bounds the integral of a cosine of nonzero frequency. `abs_integral_pair_le` and `abs_integral_pairs_le` bound the integral of the pair sum over band `M` by the sum over pairs of the weight times `2·max m n/|m − n|`.

**The goal that did not close.** `open_goals` 1 goal. `zTrunc_pos_of_pairs` proves `0 < |zTrunc M t|` from the hypothesis `hgoal`: the pair sum is above the rounding term squared over four, less the harmonic sum. `hgoal` is proved for no `M`. By `sq_add_sq` it says the cosine sum is larger in size than half the rounding term, so the steps on the pair sum put the goal in new letters. The integral bound is the one new fact; it speaks of the whole band and `hgoal` of one height.

**The rule fails the count.** Unit 0699 measured that these heights number fewer than the band's zeros from band `3` on.

**Mistakes on the way, kept.** I listed four steps as the fix for the open goal before trying them; three of them rewrote the goal and the fourth gave an equation that no later step uses. A first version of the pair bound dropped the factor `|m − n|`.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 1 compile. In the scratch file before that: `scratch_passes` 7 passes, `scratch_fails` 7 of them with an error or an open goal. `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8903 jobs, package at `jobs_package` 9062. `steps_skipped` 0 steps. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: nothing on this rule. The rule that gives a full run is unit 0698's.
