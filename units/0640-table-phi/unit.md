---
id: 0640
date: 2026-11-28
type: formalization
title: "TablePhi.lean: Φ = s·M − R + Eent, exp Φ = (s − 1)ζ wherever H's Mellin integral converges, block B7.2.10"
refs: [lean_stage3/Stage3/TablePhi.lean::Z_differentiable, lean_stage3/Stage3/TablePhi.lean::exp_Phi, lean_stage3/Stage3/TablePhi.lean::exp_Phi_of_integrable, lean_stage3/Stage3/TablePhi.lean::zeta_ne_zero_of_integrable]
supersedes: []
follows: 0638
context: the full-range route of the B7.2 rung in `lean_stage3/design/table_side.md` turns the convergence of H's Mellin integral into a zero-free region for ζ; this block assembles `Φ = s·M − R + Eent` from blocks B7.2.3, B7.2.4, B7.2.7 and B7.2.8, shows `exp Φ = (s − 1)ζ` on `re s > 1`, and carries it left by the identity theorem
sealed: false
---

**Question.** Block `B7.2.10` of `table_side.md` (`design` table_side.md#b7210). For `X ≥ 2`, `θ < 1` and `θ ≤ σ₀`, if `H·y^(−σ−1)` is integrable on `(X, ∞)` for every `σ > σ₀`, is `exp Φ = (s − 1)ζ(s)` on `re s > σ₀`, so that ζ has no zero there except at `s = 1`?

**What was proved.** `module_lines` 253 lines, `theorems_proved` 12 theorems, `defs` 2 definitions, `pins` 4 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

The definitions are the block's. `Z` is `(s − 1)·ζ(s)` with the value 1 filled in at `s = 1`. `Phi C θ X s` is `s·M − R + Eent`.

`Z_eq`, `Z_differentiableAt_of_ne` and `Z_differentiable` are `Slice3.zetaE_eq`, `zetaE_differentiableAt_of_ne` and `zetaE_differentiable` from `Stage3/LineBound.lean`, copied with `Z` for `zetaE`. At `s = 1` the removable singularity theorem and `riemannZeta_residue_one` give differentiability.

`H_aesm` writes `H` as `PiR − Li + C·y^θ`. `PiR` is measurable, `Li` is continuous on `(X, ∞)` by `Stage3.hasDerivAt_Li`, and the power is measurable. `H_aesm_ofReal` composes with the complex cast.

`M_eq_Mk` says `M` is block `B7.2.8`'s `Mk` at `k = 0`.

`R_differentiableOn` says `R` is holomorphic on `re s > θ`. `P₀` is a finite-range Mellin integral at `z = s + 1`, with `PiR` bounded by `X + 1` on `(1, X]`. `J₀` is one at `z = s`, with `(log y)⁻¹` bounded by `(log 2)⁻¹` on `(2, X]`. Both are entire by `TableFinMellin.finMellin_differentiable`. The powers of `X` are entire, and `s − θ` is nonzero because its real part is positive.

`Eent_differentiable` reads `Eent` as `Eprim` plus a constant.

`exp_Phi` says `exp Φ = Z` on `re s > 1`. There `mellin_H` gives `Φ = L(lz, s) − J + Eent`. `J_eq` turns that into `L(lz, s) + log(s − 1)`. Then `exp L(lz, s) = ζ(s)` by `exp_LSeries_lz`.

`Phi_differentiableOn` says `Φ` is holomorphic on `re s > σ₀`. At a point `s` it takes `σ'` halfway between `σ₀` and `re s`. `Mk_differentiableOn` at `σ'` gives `M` near `s`, and `R_differentiableOn` gives `R` there.

`exp_Phi_of_integrable` applies the identity theorem on the half-plane `re s > σ₀`, which is open and convex. `exp Φ` and `Z` are analytic there and agree near the real point `|σ₀| + 2`, whose real part exceeds 1.

`zeta_ne_zero_of_integrable` reads off `Z s ≠ 0` from `exp Φ ≠ 0`. Away from `s = 1` that is `(s − 1)·ζ(s) ≠ 0`.

**What is and is not here.** No size is compared and no factor is lost. The proofs are identities and the identity theorem. The block's hand check at `s = 2` is in the module's header. Nothing here supplies the integrability hypothesis; block `B7.2.11` does.

**Where the block and the module differ.** `hyps_dropped` 0 hypotheses were dropped. `extra_theorems` 1 theorem is off the block's Theorems line: `Z_differentiableAt_of_ne`, which the block's Proof line names for the copy. The block lists F5 (`1 ≤ X`) as the hypothesis of `H_aesm`; the other theorems get it from `2 ≤ X`. `PINS.md` carries `assumed_pins` 2 ASSUMED lines: the go for this slice, and the helper.

**The build.** `errors_first` 0 error lines on the first build, from `roots` 0 root causes, with `cascade_lines` 0 cascade lines. `traps_hit` 0 rows were hit. `builds` 1 compile of the module. The names pass ran `scratch_passes` 1 time on `scratch_examples` 27 examples. `scratch_fails` 0 failed. `traps_added` 0 rows were added and `traps_edited` 0 rows were edited. Module at `jobs_module` 8847 jobs, package at `jobs_package` 9051. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 27. The retrospective made `loop_edits` 1 edit to `LOOP.md`. Another builder's uncommitted `TableLandauLemma` import sat in `Stage3.lean` when the import line went in. The edit tells a shared-tree builder to stage only its own line.

What the next slice needs: block `B7.2.11` supplies the integrability for every `σ > θ` from the sign of `Z` and the extension across the abscissa. It then reads `zeta_ne_zero_of_integrable` as `StmtLandauPi`'s conclusion.
