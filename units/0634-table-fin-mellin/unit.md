---
id: 0634
date: 2026-11-28
type: formalization
title: "TableFinMellin.lean: a Mellin integral of a bounded function over a finite range is entire, block B7.2.5"
refs: [lean_stage3/Stage3/TableFinMellin.lean::cpow_norm_le, lean_stage3/Stage3/TableFinMellin.lean::finMellin_hasDerivAt, lean_stage3/Stage3/TableFinMellin.lean::finMellin_differentiable]
supersedes: []
follows: 0632
context: the full-range route of the B7.2 rung in `lean_stage3/design/table_side.md` splits the Mellin forms of Riemann's count and of Li at a point `x₀`; this block shows the finite pieces are entire, so only the tails carry the singularity
sealed: false
---

**Question.** Block `B7.2.5` of `table_side.md` (`design` table_side.md#b725). For `f` bounded and measurable on `(a, b]` with `0 < a`, is `z ↦ ∫_{(a,b]} f y · y^(−z)` entire, with derivative `∫_{(a,b]} f y · (−log y) · y^(−s)` at every `s`?

**What was proved.** `module_lines` 163 lines, `theorems_proved` 5 theorems, `defs` 0 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`cpow_norm_le` bounds `‖y^(−x)‖` by `a^(−T) + b^T` for `y` in `(a, b]` and `|re x| ≤ T`. The norm is `y^(−re x)`. For `y ≤ 1` it is at most `y^(−T)`, which is at most `a^(−T)`. For `y ≥ 1` it is at most `y^T`, which is at most `b^T`. The other term is nonnegative in each case.

`log_abs_le` bounds `|log y|` by `|log a| + |log b|`, from `log a ≤ log y ≤ log b`.

`re_abs_le_of_ball` says the ball of radius `1` about `s` lies in `|re x| ≤ |re s| + 1`.

`finMellin_hasDerivAt` is `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on that ball, with `T = |re s| + 1`. The bound on the derivative is the constant `B (|log a| + |log b|)(a^(−T) + b^T)`. A constant is integrable on `(a, b]` because the set has finite measure. The pointwise derivative is the one in `LandauTaylor.mellinLog_hasDerivAt`. `finMellin_differentiable` takes it at every point.

**What is and is not here.** No factor is lost: every bound is a constant on a set of finite measure. Nothing here is applied yet. Block `B7.2.7` applies `finMellin_differentiable` to the finite pieces `P₀` and `J₀`.

**Where the block and the module differ.** `hyps_dropped` 0 hypotheses were dropped. `extra_theorems` 1 theorem, `re_abs_le_of_ball`, is not in the block's Theorems line; its Proof line describes the step. The block's derivative hint `((hasDerivAt_id x).neg.const_cpow …)` does not close under `ring`; the module states the inner derivative as a typed `have`, as `LandauTaylor` does. The one ASSUMED line in `PINS.md`, `assumed_pins` 1 pin, is the go for this slice, written before the build.

**The build.** `errors_first` 3 error lines on the first build, from `roots` 1 root cause. The root was the Pi negation `-id` left unreduced as `(-id) x`, so `ring` did not match it with `-x`. The other `cascade_lines` 2 lines were pin cascades, `traps_hit` 1 row (`TRAPS.md` row `19`). `builds` 3 compiles of the module. The second compile repeated the first on the same file, to a log, for the count. The output of the first already held every error line, so that compile was not needed. The names pass had `scratch_examples` 15 examples. `scratch_fails` 1 failed, the derivative example, at a `simp only [id]` with no progress. It failed before its `ring` ran, so the pass did not catch the root. `traps_added` 1 row, `TRAPS.md` row `153`. Module at `jobs_module` 8655 jobs, package at `jobs_package` 9044. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 25. The retrospective made `loop_edits` 0 edits to `LOOP.md`.

What the next slice needs: block `B7.2.6`, `Li`'s Mellin form by parts. Block `B7.2.7` then uses `finMellin_differentiable` for `P₀` (`f = PiR`) and `J₀` (`f = 1/log y` on `(2, x₀]`).
