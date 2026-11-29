---
id: 0635
date: 2026-11-28
type: formalization
title: "TableLogZeta.lean: the exponential of Riemann's count's L-series is ζ on re s > 1, block B7.2.3"
refs: [lean_stage3/Stage3/TableLogZeta.lean::logMul_lz, lean_stage3/Stage3/TableLogZeta.lean::zeta_mul_exp_eq_one, lean_stage3/Stage3/TableLogZeta.lean::exp_LSeries_lz]
supersedes: []
follows: 0632
context: the B7.2 rung of `lean_stage3/design/table_side.md` turns the table's lower bound on π into zeros of ζ; this block shows the L-series of Riemann's count is a logarithm of ζ, so the zeros of ζ are its logarithmic singularities
sealed: false
---

**Question.** Block `B7.2.3` of `table_side.md` (`design` table_side.md#b723). On `re s > 1`, is the exponential of the L-series of `lz = Λ/log` equal to `ζ(s)`?

**What was proved.** `module_lines` 148 lines, `theorems_proved` 5 theorems, `defs` 0 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`logMul_lz` says `log n · lz n = Λ n` at every `n`. When `log n` is zero, `Λ n` is zero too, because `0 ≤ Λ n ≤ log n`. Otherwise the logarithm cancels.

`abscissa_lz_le` says the abscissa of absolute convergence of `lz` is at most one. It uses the bounds `0 ≤ lz n ≤ 1` from `TablePiR`.

`deriv_zeta_mul_exp` says the function `ζ(z)·exp(−L(lz, z))` has derivative zero at each `s` with `re s > 1`. The derivative of `L(lz, ·)` is `−L(log · lz, ·)`, which by `logMul_lz` is `−L(Λ, ·)`. Mathlib gives `L(Λ, s) = −ζ'(s)/ζ(s)`, and `ζ(s)` is not zero there, so the two terms cancel.

`zeta_mul_exp_eq_one` says that function equals one on the half-plane. The half-plane is open and connected, so the function is a constant `c` there. Along real `σ → ∞`, `L(lz, σ)` tends to `lz 1`, which is zero, and `ζ(σ)` tends to one. So `c` is one.

`exp_LSeries_lz` says `exp L(lz, s) = ζ(s)` on `re s > 1`. It follows from the previous theorem and `exp(a)·exp(−a) = 1`.

**What is and is not here.** No size is estimated. Every step is an identity. Nothing here is about the zeros of ζ or about the table. The logarithmic singularities at the zeros are not read off here.

**Where the block and the module differ.** `hyps_dropped` 0 hypotheses were dropped. `extra_theorems` 0 theorems were added. The block quotes `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` without a namespace. Mathlib declares it in `ArithmeticFunction`, and the module writes it qualified. That is the `assumed_pins` 1 ASSUMED pin in `PINS.md`. `abscissa_lz_le` uses `TablePiR.lz_nonneg` and `TablePiR.lz_le_one` in place of the block's `div_le_one_of_le₀` step.

**The build.** `errors_first` 5 error lines on the first build, from `roots` 2 root causes. The first was a rewrite stated as the beta-redex `(fun n => ↑(lz n)) 1` against a hypothesis that was already reduced (`TRAPS.md` row `155`). The second was the local name `L`, which is the L-series notation token under `open scoped LSeries.notation` (`TRAPS.md` row `154`). One more line was the parse cascade of the second, and two were pin cascades (`TRAPS.md` row `19`). `builds` 2 compiles of the module. The names pass had `scratch_examples` 24 examples, all clean. `traps_added` 2 rows. Module at `jobs_module` 8783 jobs, package at `jobs_package` 9045. `steps_skipped` 0 steps of the loop. Built under loop version `loop_version` 26, with `loop_edits` 1 edit to `LOOP.md`: every `lake` line of § 4 to § 6 runs behind the § 2 wait.

What the next slice needs: block `B7.2.4` onward, the π-form of Landau's lemma, which reads the zeros of ζ off `L(lz, s) = log ζ(s)`.
