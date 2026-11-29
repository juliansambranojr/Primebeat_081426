---
id: 0642
date: 2026-11-29
type: formalization
title: "TableLandauClose.lean: the sign, the extension, and StmtLandauPi, block B7.2.11"
refs: [lean_stage3/Stage3/TableLandauClose.lean::Z_ne_zero_at, lean_stage3/Stage3/TableLandauClose.lean::extend, lean_stage3/Stage3/TableLandauClose.lean::integrable_all, lean_stage3/Stage3/TableLandauClose.lean::stmtLandauPi, lean_stage3/Stage3/TableLandauClose.lean::rh_of_table]
supersedes: []
follows: 0640
context: the full-range route of the B7.2 rung in `lean_stage3/design/table_side.md` turns the convergence of H's Mellin integral into a zero-free region for ζ; this block closes it, proving the integral converges for every σ > θ by Landau's argument at the abscissa, which gives `TableLandauPi.StmtLandauPi` and, with block B7.2.1, RH from the table's rows from below
sealed: false
---

**Question.** Block `B7.2.11` of `table_side.md` (`design` table_side.md#b7211). For `X ≥ 2`, `0 ≤ θ < 1` and `H ≥ 0` on `(X, ∞)`, does `H·y^(−σ−1)` integrate on `(X, ∞)` for every `σ > θ`, so that `StmtLandauPi` holds and RH follows from the table's rows from below?

**What was proved.** `module_lines` 336 lines, `theorems_proved` 7 theorems, `defs` 0 definitions, `pins` 5 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`integrable_mono` says integrability at σ passes to every larger σ'. On `y ≥ 1` the power `y^(−σ'−1)` is at most `y^(−σ−1)`, and `H ≥ 0`, so `Integrable.mono'` applies.

`integrable_two` reads integrability at `σ = 2` off block `B7.2.7`'s complex integrability at `s = 2`. The norm of the complex integrand is the real one.

`Z_ne_zero_at` is the sign. Let `g = −R + Eent`, so `Φ = s·M + g`. At real σ just right of σc, `M σ` is the real integral of `H·y^(−σ−1)`, which is nonnegative. So the real part of `Φ σ` is at least `−(‖g σc‖ + 1)` once `‖g σ − g σc‖ < 1`. Then `‖Z σ‖ = exp(re Φ σ)` stays above a fixed positive number. If `Z σc` were zero, continuity of Z would push `‖Z σ‖` below it.

`extend` is the extension. Z has no zero on a small disc around σc, so `Z′/Z` has a primitive `Lg` there. The disc's radius is at most `σc − θ`, so the disc lies in `re s > θ` and misses 0. On the part of the disc right of σc, `exp Φ = Z` from block `B7.2.10`. So `Φ′ = Z′/Z` there, and `Lg` equals `Φ` plus a constant c. Then `F s = (Lg s − c + R s − Eent s)/s` is holomorphic on the whole disc. Right of σc it equals `M = Mk H X 0`.

`integrable_all` is Landau's argument. Let σc be the infimum of the σ ≥ θ where the integral converges; the set contains `2`. Above σc the integral converges by `integrable_mono`. Suppose some σ > θ is at most σc. Then `θ < σc`, the sign gives `Z σc ≠ 0`, and the extension gives F. Block `B7.2.9`'s `landau_extend` then gives convergence at some σ' below σc. The point `max σ' θ` lies in the set and below σc, against the infimum.

`stmtLandauPi` takes π from below at θ to Riemann's count from below by `piRLower_of_piLower`. That gives `H ≥ 0` past `max x₀ 2`. Then `integrable_all` and `zeta_ne_zero_of_integrable` at `σ₀ = θ` give ζ no zero on `re s > θ` but at `s = 1`.

`rh_of_table` is block `B7.2.1`'s `rh_of_rowsLower` applied to `stmtLandauPi`.

**What is and is not here.** No size is compared and no factor is lost. The proofs use signs, continuity, a primitive on a disc and the identity theorem for derivatives. The block's hand check is in the module's header. The rows' bound `StmtRowsLower θ` itself is a hypothesis of `rh_of_table`; block `B7.3` supplies it.

**Where the block and the module differ.** `hyps_dropped` 0 hypotheses were dropped. `extra_theorems` 0 theorems are off the block's Theorems line. The block's Proof line writes `hE := TablePhi.exp_Phi_of_integrable hX hθ hσc.le hint`. That `have` leaves the implicit `s` open and fails. The module states `hE` with its binder `∀ {s : ℂ}, σc < s.re → …`. `PINS.md` carries `assumed_pins` 2 ASSUMED lines: the go for this slice, and that binder.

**The build.** `errors_first` 11 error lines on the first build, from `roots` 1 root cause, with `cascade_lines` 5 cascade lines. The root is the `hE` above, at its two sites; each site gave three error lines. `traps_hit` 1 row was hit, the pin cascade of row 19. `builds` 2 compiles of the module. The names pass ran `scratch_passes` 1 time on `scratch_examples` 37 examples. `scratch_fails` 0 failed. `traps_added` 1 row was added and `traps_edited` 0 rows were edited. Module at `jobs_module` 8850 jobs, package at `jobs_package` 9053. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 29. The retrospective made `loop_edits` 0 edits to `LOOP.md`; its edit is the new trap row. The names pass checked each lemma as an `example` and missed this class, because the class is in the shape of the `have` and the names were right.

What the next slice needs: block `B7.3`, the rows' bound `StmtRowsLower θ` for `θ ∈ (1/2, 1)`. With it, `rh_of_table` gives RH.
