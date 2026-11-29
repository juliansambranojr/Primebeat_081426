---
id: 0638
date: 2026-11-28
type: formalization
title: "TableHMellin.lean: the Mellin form of H, s·M = L(lz, s) − J + R on re s > 1, block B7.2.7"
refs: [lean_stage3/Stage3/TableHMellin.lean::PiR_mellin_integrable, lean_stage3/Stage3/TableHMellin.lean::H_mellin_integrable, lean_stage3/Stage3/TableHMellin.lean::mellin_H]
supersedes: []
follows: 0636
context: the full-range route of the B7.2 rung in `lean_stage3/design/table_side.md` needs the Mellin transform of `H = PiR − Li + C·y^θ`, the function the table's bound makes nonnegative; this block writes `s·M` as the L-series of `lz`, less `J`, plus a remainder `R` built from finite-range pieces
sealed: false
---

**Question.** Block `B7.2.7` of `table_side.md` (`design` table_side.md#b727). For `X ≥ 2`, `θ < 1` and `re s > 1`, is `s · ∫_{(X,∞)} H y · y^(−s−1)` equal to `L(lz, s) − J s + R C θ X s`?

**What was proved.** `module_lines` 256 lines, `theorems_proved` 8 theorems, `defs` 5 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

The definitions are the block's. `H C θ y` is `PiR y − Li y + C·y^θ`. `M` is its Mellin integral on `(X, ∞)`. `P₀` is `PiR`'s Mellin integral on `(1, X]`. `J₀` is the log kernel's integral on `(2, X]`. `R` collects `−s·P₀`, the boundary term `−Li X · X^(−s)`, `J₀` and the C-term `s·C·X^(θ−s)/(s − θ)`.

`PiR_nonneg` and `PiR_le` give `0 ≤ PiR y ≤ y + 1`. The upper bound holds because `lz ≤ 1` and the sum has `⌊y⌋₊ + 1` terms. `PiR_measurable` writes `PiR` as a function of `⌊y⌋₊`, and every function on `ℕ` is measurable.

`PiR_mellin_integrable` says `PiR y · y^(−s−1)` is integrable on `(1, ∞)`. Its norm is at most `(y + 1)·y^(−σ−1)`, which is at most `2·y^(−σ)` on `y > 1`. That bound is integrable because `σ > 1`.

`rpow_mellin` says `y^θ · y^(−s−1)` is integrable on `(X, ∞)` and integrates to `X^(θ−s)/(s − θ)`. On `y > 0` the integrand is the single power `y^(θ−s−1)`, and Mathlib's `integral_Ioi_cpow_of_lt` gives its integral.

`H_nonneg` says the table's bound in `piRLower_of_piLower`'s form makes `H` nonnegative from `x₀` on.

`H_mellin_integrable` writes `H`'s integrand as the `PiR` piece, less the `Li` piece, plus `C` times the power piece. Each piece is integrable on `(X, ∞)`.

`mellin_H` splits `M` into the same three integrals. The `PiR` integral on `(X, ∞)` is `TablePiR.mellin_PiR`'s value on `(1, ∞)` less `P₀`. The `Li` integral is `TableLiPart.mellin_Li`. Its log-kernel integral on `(X, ∞)` is `J` less `J₀`. The power integral is `rpow_mellin`. Multiplying by `s` gives the identity.

**What is and is not here.** No factor is lost: the one bound is a constant times `y^(−σ)`, and the rest are identities. The hand check of the C-term is in the module's header. `B7.2.8` reads `M` as a holomorphic Mellin transform and `R` off `θ`; nothing here does that yet.

**Where the block and the module differ.** `hyps_dropped` 0 hypotheses were dropped. `extra_theorems` 0 theorems are off the block's Theorems line. The block's last step is `field_simp` and `ring`. The module states `s * s⁻¹ = 1` and closes with `linear_combination`, so it needs no `s − θ ≠ 0`. The block names `integral_mul_left`; the module uses `integral_const_mul`. The module writes `IntegrableOn.congr_fun` in full (`TRAPS.md` row `46`) and rewrites with bare `integral_add` (row `79`). The one ASSUMED line in `PINS.md`, `assumed_pins` 1 pin, is the go for this slice, written before the build.

**The build.** `errors_first` 0 error lines on the first build, from `roots` 0 root causes, with `cascade_lines` 0 cascade lines. `traps_hit` 0 rows were hit. `builds` 1 compile of the module. The names pass ran `scratch_passes` 1 time on `scratch_examples` 32 examples. `scratch_fails` 0 failed. `traps_added` 0 rows were added and `traps_edited` 0 rows were edited. Module at `jobs_module` 8843 jobs, package at `jobs_package` 9049. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 27. The retrospective made `loop_edits` 0 edits to `LOOP.md`.

What the next slice needs: block `B7.2.8` takes `M` as a Mellin transform holomorphic right of a point of integrability, and `R` holomorphic off `θ`, with `P₀` and `J₀` from `TableFinMellin.finMellin_differentiable`.
