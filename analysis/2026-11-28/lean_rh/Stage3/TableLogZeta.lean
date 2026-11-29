/-
TableLogZeta — the exponential of Riemann's count's L-series is ζ.
Block B7.2.3 of `lean_stage3/design/table_side.md`, design slug
`table_side.md#b723`. 2026-11-28.

The table's count, through `Π`, has Dirichlet series `L(lz, s)` with
`exp L(lz, s) = ζ(s)` on `re s > 1`. The proof differentiates: the function
`F(s) = ζ(s)·exp(−L(lz, s))` has `F' = 0` on `re s > 1`, because
`log · lz = Λ` termwise and `L(Λ, s) = −ζ'(s)/ζ(s)`; and `F(σ) → 1` as
real `σ → ∞`. So `F = 1` on the half-plane.

  logMul_lz            (none) ⊢ LSeries.logMul (fun n => (TablePiR.lz n : ℂ))
                                    = fun n => (Λ n : ℂ)
  abscissa_lz_le       (none) ⊢ LSeries.abscissaOfAbsConv (fun n => (TablePiR.lz n : ℂ)) ≤ 1
  deriv_zeta_mul_exp   Z1 1 < s.re ⊢ HasDerivAt (fun z => riemannZeta z
                                    * Complex.exp (-LSeries (fun n => (TablePiR.lz n : ℂ)) z)) 0 s
  zeta_mul_exp_eq_one  Z1 1 < s.re ⊢ riemannZeta s
                                    * Complex.exp (-LSeries (fun n => (TablePiR.lz n : ℂ)) s) = 1
  exp_LSeries_lz       Z1 1 < s.re ⊢ Complex.exp (LSeries (fun n => (TablePiR.lz n : ℂ)) s)
                                    = riemannZeta s

The sizes. `0 ≤ lz n ≤ 1` (`TablePiR.lz_nonneg`, `TablePiR.lz_le_one`), so the
abscissa of absolute convergence is at most 1. No size is estimated; every step
is an identity. No factor that grows with a parameter is lost.

What the next slice needs: B7.2.4 onward, the π-form of Landau's lemma, reads
the zeros of ζ off `L(lz, s) = log ζ(s)`, which has nonnegative coefficients.

Pinned: logMul_lz, zeta_mul_exp_eq_one, exp_LSeries_lz.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.TablePiR

namespace TableLogZeta

noncomputable section

open Complex Filter Topology
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

/-- `log n · lz n = Λ n` at every `n`; at `n ∈ {0, 1}` both sides are `0`. -/
theorem logMul_lz :
    LSeries.logMul (fun n => (TablePiR.lz n : ℂ)) = fun n => (Λ n : ℂ) := by
  funext n
  simp only [LSeries.logMul, TablePiR.lz]
  rw [Complex.ofReal_div, ← Complex.natCast_log]
  by_cases h : Real.log n = 0
  · have hΛ : Λ n = 0 :=
      le_antisymm (by linarith [ArithmeticFunction.vonMangoldt_le_log (n := n)])
        ArithmeticFunction.vonMangoldt_nonneg
    simp [h, hΛ]
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h)

/-- The abscissa of absolute convergence of `lz` is at most 1, since `0 ≤ lz n ≤ 1`. -/
theorem abscissa_lz_le :
    LSeries.abscissaOfAbsConv (fun n => (TablePiR.lz n : ℂ)) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => by
    show ‖(TablePiR.lz n : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (TablePiR.lz_nonneg n)]
    exact TablePiR.lz_le_one n⟩

/-- `ζ(z)·exp(−L(lz, z))` has derivative `0` on `re z > 1`. -/
theorem deriv_zeta_mul_exp {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (fun z => riemannZeta z
        * Complex.exp (-LSeries (fun n => (TablePiR.lz n : ℂ)) z)) 0 s := by
  have habs : LSeries.abscissaOfAbsConv (fun n => (TablePiR.lz n : ℂ)) < s.re :=
    lt_of_le_of_lt abscissa_lz_le (by exact_mod_cast hs)
  have hs1 : s ≠ 1 := fun h => by simp [h] at hs
  have hL := LSeries_hasDerivAt habs
  have hζ := (differentiableAt_riemannZeta hs1).hasDerivAt
  have h2 : HasDerivAt (fun z => riemannZeta z
        * Complex.exp (-LSeries (fun n => (TablePiR.lz n : ℂ)) z))
      (deriv riemannZeta s * Complex.exp (-LSeries (fun n => (TablePiR.lz n : ℂ)) s)
        + riemannZeta s * (Complex.exp (-LSeries (fun n => (TablePiR.lz n : ℂ)) s)
          * -(-LSeries (LSeries.logMul (fun n => (TablePiR.lz n : ℂ))) s))) s :=
    hζ.mul hL.neg.cexp
  refine h2.congr_deriv ?_
  have hζ0 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  rw [logMul_lz, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  field_simp
  try ring

/-- `ζ(s)·exp(−L(lz, s)) = 1` on `re s > 1`. -/
theorem zeta_mul_exp_eq_one {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * Complex.exp (-LSeries (fun n => (TablePiR.lz n : ℂ)) s) = 1 := by
  let F : ℂ → ℂ := fun z =>
    riemannZeta z * Complex.exp (-LSeries (fun n => (TablePiR.lz n : ℂ)) z)
  have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ F {z : ℂ | 1 < z.re} := fun z hz =>
    (deriv_zeta_mul_exp hz).differentiableAt.differentiableWithinAt
  have hderiv : Set.EqOn (deriv F) 0 {z : ℂ | 1 < z.re} := fun z hz =>
    (deriv_zeta_mul_exp hz).deriv
  obtain ⟨c, hc⟩ := hU.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_re_gt 1).isPreconnected hdiff hderiv
  -- L(lz, σ) → lz 1 = 0
  have habsTop : LSeries.abscissaOfAbsConv (fun n => (TablePiR.lz n : ℂ)) < ⊤ :=
    lt_of_le_of_lt abscissa_lz_le (EReal.coe_lt_top 1)
  have hL := LSeries.tendsto_atTop habsTop
  have hlz1 : (TablePiR.lz 1 : ℂ) = 0 := by simp [TablePiR.lz]
  rw [hlz1] at hL
  -- ζ(σ) → 1
  have hone : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < ⊤ :=
    lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => by simp⟩)
      (EReal.coe_lt_top 1)
  have h1 := LSeries.tendsto_atTop hone
  have hζlim : Tendsto (fun x : ℝ => riemannZeta x) atTop (𝓝 1) := by
    have hev : (fun x : ℝ => LSeries 1 x) =ᶠ[atTop] fun x : ℝ => riemannZeta x :=
      (eventually_gt_atTop 1).mono fun x hx =>
        LSeries_one_eq_riemannZeta (by rw [Complex.ofReal_re]; exact hx)
    have h1' := h1.congr' hev
    simpa using h1'
  -- F σ → 1
  have hF1 : Tendsto (fun x : ℝ => F x) atTop (𝓝 1) := by
    have h := hζlim.mul hL.neg.cexp
    rw [neg_zero, Complex.exp_zero, one_mul] at h
    exact h
  -- F σ = c eventually
  have hFc : Tendsto (fun x : ℝ => F x) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 1).mono fun x hx =>
      (hc x (by show 1 < (x : ℂ).re; rw [Complex.ofReal_re]; exact hx)).symm)
  have hc1 : c = 1 := tendsto_nhds_unique hFc hF1
  exact (hc s hs).trans hc1

/-- `exp L(lz, s) = ζ(s)` on `re s > 1`. -/
theorem exp_LSeries_lz {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries (fun n => (TablePiR.lz n : ℂ)) s) = riemannZeta s := by
  have h := zeta_mul_exp_eq_one hs
  generalize LSeries (fun n => (TablePiR.lz n : ℂ)) s = Ls at h ⊢
  have h2 : Complex.exp Ls * Complex.exp (-Ls) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (-Complex.exp Ls) * h + riemannZeta s * h2

/-- info: 'TableLogZeta.logMul_lz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logMul_lz

/-- info: 'TableLogZeta.zeta_mul_exp_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeta_mul_exp_eq_one

/-- info: 'TableLogZeta.exp_LSeries_lz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exp_LSeries_lz

end

end TableLogZeta
