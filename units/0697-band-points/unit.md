---
id: 0697
date: 2026-12-01
type: formalization
title: "BandPoints.lean: sums over points, the reflected weights and the extrema between zeros, block T12"
refs: [lean_stage3/Stage3/BandPoints.lean::abs_sum_points_pairs_le, lean_stage3/Stage3/BandPoints.lean::weight_reflected_lt, lean_stage3/Stage3/BandPoints.lean::extremum_between_zeros]
supersedes: []
follows: 0696
context: Julian named three choices that no step had tried: sums over the points of a run, the function in place of the points, and the count of a rule's points; this unit holds the Lean step taken on each, with M free
sealed: false
---

**Question.** Block `T12` of `table_to_proof.md` (`design` table_to_proof.md#t12). What does one step on each of the three untried choices give, with `M` free?

**What was proved.** `module_lines` 142 lines, `theorems_proved` 5 theorems, `defs` 0 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

Sums over points. `two_sin_mul_sum_cos` says a cosine added over points in arithmetic progression telescopes. `abs_sum_cos_le` bounds the sum over `J` points by `1/|sin(x/2)|`, whatever `J` is. `abs_sum_points_pairs_le` applies it to the pair sum over the heights `t₀ + j·δ`: each pair `m ≠ n` adds up to at most its weight over `|sin(δ·(log m − log n)/2)|`. The terms with `m ≠ n` cancel from point to point.

The function. `weight_reflected_lt` says that for `n ≤ M`, a height above `bandLo M` and `σ > 1/2`, the reflected term's weight `n^(σ−1)·(t/2π)^(1/2−σ)` is below the direct term's `n^(−σ)`. It uses `n² ≤ M² < t/2π`.

The count. `extremum_between_zeros` is Rolle's theorem for `zTrunc M`: two zeros have a point of zero slope between them, so `k` zeros give at least `k − 1` extrema.

**The goal that did not close.** `open_goals` 1 goal: for `Re s > 1/2` and `Im s` in band `M`, the truncation plus its reflection, `Σ n^(−s) + Gammaℝ (1 − s) / Gammaℝ s · Σ n^(s−1)` over `n ≤ M`, is not zero. One step was taken, `weight_reflected_lt`. The goal still holds both sums with their phases and the size of the Gamma quotient. It is not a theorem of the module.

**What is and is not here.** `abs_sum_points_pairs_le` uses equally spaced heights; a run's points have no such spacing, and the statement to prove speaks of one height.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 1 compile. In the scratch file before that: `scratch_passes` 1 passes, `scratch_fails` 1 of them with an error or an open goal. `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8904 jobs, package at `jobs_package` 9062. `steps_skipped` 0 steps. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: the main sum at the ends of a band, unit 0698.
