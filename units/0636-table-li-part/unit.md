---
id: 0636
date: 2026-11-28
type: formalization
title: "TableLiPart.lean: Li's Mellin form on (x₀, ∞) by parts, block B7.2.6"
refs: [lean_stage3/Stage3/TableLiPart.lean::Li_mellin_integrable, lean_stage3/Stage3/TableLiPart.lean::Li_mul_cpow_tendsto, lean_stage3/Stage3/TableLiPart.lean::mellin_Li]
supersedes: []
follows: 0634
context: the full-range route of the B7.2 rung in `lean_stage3/design/table_side.md` needs the Mellin transform of `Li` on the tail `(x₀, ∞)`; this block writes it by parts as a boundary term plus the log kernel's integral, over `s`
sealed: false
---

**Question.** Block `B7.2.6` of `table_side.md` (`design` table_side.md#b726). For `x₀ ≥ 2` and `re s > 1`, is `∫_{(x₀,∞)} Li y · y^(−s−1)` equal to `(Li x₀ · x₀^(−s) + ∫_{(x₀,∞)} y^(−s)/log y)/s`?

**What was proved.** `module_lines` 168 lines, `theorems_proved` 4 theorems, `defs` 0 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`Li_mellin_integrable` says `Li y · y^(−s−1)` is integrable on `(x₀, ∞)`. On `y ≥ 2` the bound `0 ≤ Li y ≤ 4y` from `HalfClean.Li_bounds` gives a norm at most `4y · y^(−σ−1) = 4 y^(−σ)`. That bound is integrable because `σ > 1`. `Li` is continuous there because it has a derivative.

`logKernel_integrable` says `y^(−s)/log y` is integrable on `(x₀, ∞)`. It is the proof of `TableLiMellin.J_integrable` with `2` replaced by `x₀`.

`Li_mul_cpow_tendsto` says the boundary term `Li y · y^(−s)/(−s)` tends to `0`. Its norm is at most `(4/‖s‖) y^(1−σ)`, and `y^(1−σ) → 0` because `σ > 1`.

`mellin_Li` is `integral_Ioi_mul_deriv_eq_deriv_mul` with `u = Li`, `u' = 1/log y`, `v = y^(−s)/(−s)` and `v' = y^(−s−1)`. The boundary term at `x₀` is the value of `u v` there, by continuity. The boundary term at infinity is `0`. The integral of `u' v` is `(−s)⁻¹` times the log kernel's integral.

**What is and is not here.** No factor is lost: every bound is a constant times `y^(−σ)` or `y^(1−σ)`, and the formula is an identity. Nothing here is applied yet.

**Where the block and the module differ.** `hyps_dropped` 0 hypotheses were dropped. `extra_theorems` 0 theorems are off the block's Theorems line. The block's hint for `s ≠ 0`, `fun h => by simp [h] at hs`, leaves `hs : 1 < 0` open. The module closes it with `rw [h, Complex.zero_re] at hs; linarith`. The block's rewrite of `y · y^(−σ−1)` through `−σ = 1 + (−σ − 1)` also rewrites inside the left side. The module states `Real.rpow_add` as a `have` and rewrites back. The one ASSUMED line in `PINS.md`, `assumed_pins` 1 pin, is the go for this slice, written before the build.

**The build.** `errors_first` 3 error lines on the first build, from `roots` 1 root cause. The root was a `congr 1` that closed `y ^ (1 + -σ) = y ^ (1 - σ)` by `rfl`, so the `ring` after it had no goal. The other `cascade_lines` 2 lines were pin cascades. `traps_hit` 2 rows (`TRAPS.md` rows `1` and `19`). `builds` 2 compiles of the module. The names pass ran `scratch_passes` 2 times on `scratch_examples` 24 examples in all. `scratch_fails` 2 failed in the first pass, the block's `s ≠ 0` hint and the rewrite at `−σ`. The second pass ran clean. It checked the `σ − 1` exponent shape and not the `1 − σ` one, so it did not catch the root. `traps_added` 0 rows were added. `traps_edited` 1 row, `TRAPS.md` row `1`, now names `congr 1` on a real power. Module at `jobs_module` 8839 jobs, package at `jobs_package` 9047. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 26. The retrospective made `loop_edits` 0 edits to `LOOP.md`.

What the next slice needs: block `B7.2.7`, the Mellin form of `H`, takes `mellin_Li` for the tail of `Li` on `(x₀, ∞)`.
