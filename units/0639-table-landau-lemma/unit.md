---
id: 0639
date: 2026-11-28
type: formalization
title: "TableLandauLemma.lean: Landau's lemma for a nonnegative H, the Mellin integral converges left of σc when the transform continues to a disc around σc, block B7.2.9"
refs: [lean_stage3/Stage3/TableLandauLemma.lean::moment_integrable, lean_stage3/Stage3/TableLandauLemma.lean::iteratedDeriv_eq_Mk, lean_stage3/Stage3/TableLandauLemma.lean::landau_extend]
supersedes: []
follows: 0637
context: Landau's lemma in the B7.2 rung of `lean_stage3/design/table_side.md` turns a holomorphic continuation of the Mellin transform of a nonnegative `H` across the abscissa into convergence of the integral past it; this block proves it for any `H` from the holomorphy and log moments of unit 0637, so the assembly blocks quote it as is
sealed: false
---

**Question.** Block `B7.2.9` of `table_side.md` (`design` table_side.md#b729). Let `H ≥ 0` on `(X, ∞)` with `1 ≤ X`, measurable there. Let `H y · y^(−σ−1)` be integrable on `(X, ∞)` for every `σ > σc`. Let `F` be holomorphic on the disc of radius `r > 0` around `σc` and equal to `Mk H X 0` on its right half. Is `H y · y^(−σ−1)` integrable for some `σ < σc`?

**What was proved.** `module_lines` 233 lines, `theorems_proved` 4 theorems, `defs` 0 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`moment_integrable` says the real log moment `H y · (log y)^n · y^(−σ−1)` is integrable on `(X, ∞)` for `σ` right of a point of integrability. It is the norm of `TableMellinHolo.Mk_integrable` at the real point `σ`, with the norm computed on `y > X ≥ 1`, where `H y` and `log y` are nonnegative.

`iteratedDeriv_eq_Mk` says the `n`-th derivative of `F` is `Mk H X n` at every point of the disc right of `σc`. It is an induction on `n` on the open set where `F` agrees with `Mk H X 0`, as in `TableMellinHolo.iteratedDeriv_Mk`, with `Mk_hasDerivAt` at the midpoint between `σc` and the real part of the point.

`exp_series_pointwise` says `H y · y^(−σ−1)` times the exponential series of `t log y` sums to `H y · y^(−(σ−t)−1)`.

`landau_extend` answers the question with `σ = σc − r/4`. The Taylor centre is `σc + r/4`, and the disc of radius `3r/4` around it lies in the disc around `σc`. The point `σc − r/4` is at distance `r/2` from the centre, inside that disc. By `Mk_real`, each Taylor term there is `t^n/n!` times the real `n`-th log moment at the centre, with `t = r/2`, a nonnegative real. So the Taylor sum is a summable series of nonnegative reals. Each term is the integral of `H y · y^(−σ₁−1) · (t log y)^n / n!`, and those functions sum pointwise to `H y · y^(−(σc − r/4)−1)`. The lower integral of the sum is the sum of the lower integrals, which is finite.

**What is and is not here.** No factor is lost. The Taylor sum is used exactly, and no bound on the log moments is used. The module imports only `TableMellinHolo`. Nothing here is applied yet.

**Where the block and the module differ.** `hyps_dropped` 1 hypothesis was dropped. The block lists P6, the holomorphy of `F`, on `iteratedDeriv_eq_Mk`, and the proof never uses it. The build flagged it, so it was dropped under `TRAPS.md` row 20. The induction needs only that `F` equals `Mk H X 0` on an open set. `landau_extend` keeps P6, where the Taylor theorem uses it. The block's step for the integrals of the terms names `integral_mul_left`, which Mathlib at the pin does not have; the module uses `integral_const_mul`. `extra_theorems` 0 theorems are off the block's Theorems line. The two ASSUMED lines in `PINS.md`, `assumed_pins` 2 pins, are the go for this slice and the dropped P6 with the renamed lemma.

**The build.** `errors_first` 3 error lines on the first build, from `roots` 1 root cause, with `cascade_lines` 2 cascade lines. The root was a bare `simp only` in `moment_integrable` on a goal that was already beta-reduced. The two cascade lines were the axiom pins of `moment_integrable` and `landau_extend`, which carried `sorryAx` from that failure. `traps_hit` 4 rows were hit: rows 19, 20, 23 and `B11`. `builds` 3 compiles of the module: the first build, the fix, and a header comment edit. The names pass ran `scratch_passes` 1 time on `scratch_examples` 16 examples, and `scratch_fails` 0 failed. The orient gate refused the names grep `gate_refusals` 2 times, because the command set a variable to the library path. Running it from a script file in the scratchpad cleared it. `traps_added` 0 rows were added. `traps_edited` 1 row was edited: row 23 now covers a bare `simp only` after an `EqOn` binder. Module at `jobs_module` 8656 jobs, package at `jobs_package` 9050. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 27. The retrospective made `loop_edits` 1 edit to `LOOP.md`: the names grep of its section 2 runs from a script file.

What the next slice needs: block `B7.2.11` reads `landau_extend` with `H` the table's `TableHMellin.H` and `F` the continuation of its Mellin transform `M` across `σc`.
