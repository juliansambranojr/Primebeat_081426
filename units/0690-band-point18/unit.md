---
id: 0690
date: 2026-12-01
type: formalization
title: "BandPoint18.lean: a test of the objects at height 18 in band 1, block T9"
refs: [lean_stage3/Stage3/BandPoint18.lean::one_le_abs_zTrunc_one_18]
supersedes: []
follows: 0689
context: the first attempt at the margin of one band took one point, height 18 in band 1, and read the phase there from the tree's certified ball for zeta; Julian then set the target as every M at once and ruled the ball out as a source, because a ball is per point; the result is kept as a test
sealed: false
---

**Question.** Block `T9` of `table_to_proof.md` (`design` table_to_proof.md#t9). At height `18` in band `1`, does the truncation with its rounding term have size at least `1`?

**What was proved.** `module_lines` 143 lines, `theorems_proved` 3 theorems, `defs` 0 definitions, `pins` 1 axiom pin at `axioms` 3 axioms, `sorries` 0 sorries.

`cos_theta_18` says `cos (phaseTheta 18) ≥ 7/10`. It takes `Re ζ ≥ 2` and `‖ζ‖ ≤ 11/4` from the ball `SignData.p18_zeta`, the sign of `Λ` from `SignData.sign_18`, and the polar form of unit 0689. `roundTerm_one_18_pos` says the rounding term is positive: the rounding lies in `(1/4, 3/4)`, where both cosines of `c0` are negative. `one_le_abs_zTrunc_one_18` says `1 ≤ |zTrunc 1 18|`: in band `1` the main sum is `2·cos (phaseTheta 18)`.

**What it is.** A test of the objects. It is one point of one band, and its phase comes from a certified ball, which exists per point. It proves no part of the statement for every `M`. I reported it as the step at the time; Julian's correction is quoted in `question.md`.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 1 compile. In the scratch file before that: `scratch_passes` 2 passes, `scratch_fails` 1 of them with an error or an open goal. `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8909 jobs, package at `jobs_package` 9059. `steps_skipped` 0 steps. Loop version `loop_version` 30, `loop_edits` 0 edits.

What the next slice needs: nothing from this module. The statement for every `M` is unit 0691's.
