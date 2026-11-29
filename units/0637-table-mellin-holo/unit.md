---
id: 0637
date: 2026-11-28
type: formalization
title: "TableMellinHolo.lean: a Mellin transform is holomorphic right of a point of integrability, block B7.2.8"
refs: [lean_stage3/Stage3/TableMellinHolo.lean::Mk_integrable, lean_stage3/Stage3/TableMellinHolo.lean::Mk_hasDerivAt, lean_stage3/Stage3/TableMellinHolo.lean::iteratedDeriv_Mk, lean_stage3/Stage3/TableMellinHolo.lean::Mk_real]
supersedes: []
follows: 0636
context: Landau's lemma in the B7.2 rung of `lean_stage3/design/table_side.md` needs the Mellin transform of a function `H` to be holomorphic right of a point where it is integrable, with its derivatives as log moments; this block proves that for any `H`, so the next block quotes it as is
sealed: false
---

**Question.** Block `B7.2.8` of `table_side.md` (`design` table_side.md#b728). Let `H` be measurable on `(X, ∞)` with `1 ≤ X`, and let `H y · y^(−σ₀−1)` be integrable there. Is `Mk H X 0` holomorphic on `re s > σ₀`, with its `k`-th derivative equal to the log moment `Mk H X k`?

**What was proved.** `module_lines` 234 lines, `theorems_proved` 7 theorems, `defs` 1 definition, `pins` 4 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

The one definition is `Mk H X k s`, the integral over `(X, ∞)` of `H y · (−log y)^k · y^(−s−1)`.

`logpow_rpow_le` says `(log y)^k · y^(−δ) ≤ (k/δ)^k + 1` on `y ≥ 1`. The case `k = 0` is `y^(−δ) ≤ 1`. For `k ≥ 1` it is `Real.log_le_rpow_div` at `ε = δ/k`, raised to the `k`-th power.

`integrand_norm_le` bounds the integrand at `re z ≥ σ₀ + δ` by `((k/δ)^k + 1)` times `|H y| · y^(−σ₀−1)`. It splits `y^(−re z−1)` as `y^(−σ₀−1) · y^(−(re z − σ₀))` and applies `logpow_rpow_le`.

`Mk_integrable` says the integrand is integrable on `(X, ∞)` for `re s > σ₀`. It is `Integrable.mono'` with that bound at `δ = re s − σ₀`.

`Mk_hasDerivAt` says `Mk H X k` has derivative `Mk H X (k+1) s` at `s`. It is the proof of `LandauTaylor.mellinLog_hasDerivAt` on the ball of radius `δ/2`, with the bound of `integrand_norm_le` at `k + 1`.

`Mk_differentiableOn` says `Mk H X 0` is holomorphic on `re s > σ₀`. `iteratedDeriv_Mk` says its `k`-th derivative there is `Mk H X k`, by induction on `k` as in `LandauTaylor.iteratedDeriv_Phi`.

`Mk_real` says that at a real point `σ` the value `Mk H X k σ` is `(−1)^k` times the real integral of `H y · (log y)^k · y^(−σ−1)`. It is the proof of `LandauTaylor.mellinLog_real` with `Ioi X` and `H`.

**What is and is not here.** No factor is lost. The factor `(k/δ)^k` grows with `k`, but each lemma fixes `k` and nothing here sums over `k`. The module imports only Mathlib. Nothing here is applied yet.

**Where the block and the module differ.** `hyps_dropped` 0 hypotheses were dropped. `extra_theorems` 1 theorem is off the block's Theorems line. It is `integrand_norm_le`, the pointwise bound that the block's Proof line for `Mk_integrable` describes, stated once and used by both `Mk_integrable` and `Mk_hasDerivAt`. The one ASSUMED line in `PINS.md`, `assumed_pins` 1 pin, is the go for this slice, written before the build.

**The build.** `errors_first` 0 error lines on the first build, from `roots` 0 root causes, with `cascade_lines` 0 cascade lines. `traps_hit` 0 rows were hit. `builds` 1 compile of the module. The names pass ran `scratch_passes` 1 time on `scratch_examples` 20 examples, and `scratch_fails` 0 failed. The orient gate refused the import edit of the loop's section on the full build `gate_refusals` 1 time, though the tree had been listed at the start. A bare re-orient cleared it. `traps_added` 1 row was added, `TRAPS.md` row `B13`, for that refusal. `traps_edited` 0 rows were edited. Module at `jobs_module` 8655 jobs, package at `jobs_package` 9048. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 27. The retrospective made `loop_edits` 0 edits to `LOOP.md`.

What the next slice needs: block `B7.2.9`, Landau's lemma for a nonnegative `H`, reads `Mk_differentiableOn` and `iteratedDeriv_Mk` for the Taylor coefficients of `Mk H X 0` at a real point, and `Mk_real` for their sign.
