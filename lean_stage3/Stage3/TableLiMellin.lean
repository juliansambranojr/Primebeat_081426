/-
TableLiMellin — the Mellin form of Li: `J`, and `J + log(s − 1)` entire.
Block B7.2.4 of `lean_stage3/design/table_side.md`, design slug
`table_side.md#b724`. 2026-11-28.

  J s       = ∫_{(2,∞)} y^(−s)/log y, the part of Li's Mellin transform that is not
              holomorphic at 1
  K s       = dslope (z ↦ 1 − 2^(1−z)) 1 s, entire, (1 − 2^(1−s))/(s − 1) off 1
  Eprim     a primitive of K on ℂ (Morera, `Differentiable.isExactOn_univ`)
  Eent s    = Eprim s + (J 2 − Eprim 2)

  K_differentiable   (none) ⊢ Differentiable ℂ K
  hasDerivAt_Eprim   (s : ℂ) ⊢ HasDerivAt Eprim (K s) s
  K_of_ne            s ≠ 1 ⊢ K s = (1 − 2^(1−s))/(s − 1)
  J_integrable       J1 1 < s.re ⊢ IntegrableOn (y ↦ y^(−s)/log y) (Ioi 2)
  hasDerivAt_J       J1 1 < s.re ⊢ HasDerivAt J (2^(1−s)/(1 − s)) s
  J_eq               J1 1 < s.re ⊢ J s = Eent s − log(s − 1)

The sizes. On y > 2, ‖y^(−s)/log y‖ = y^(−σ)/log y ≤ y^(−σ)/log 2, and the s-derivative
of the integrand is −y^(−s), of norm y^(−σ). No factor is lost; the rest are identities.
J'(2) = 2^(−1)/(1 − 2) = −1/2 = −∫_{(2,∞)} y^(−2). The derivative of
J + log(s − 1) − Eent is 2^(1−s)/(1−s) + 1/(s−1) − (1 − 2^(1−s))/(s−1) = 0 on re s > 1,
a convex open set, so the difference is its value at 2, which is 0.

What the next slice needs: B7.2.6, Li's Mellin form by parts, takes `J`; B7.2.7, the
Mellin form of H, takes `J_eq` (J is an entire function minus log(s − 1) on re s > 1).

Pinned: K_differentiable, hasDerivAt_J, J_eq.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Mathlib

namespace TableLiMellin

open Complex MeasureTheory Set Filter Topology

noncomputable section

/-- The part of `Li`'s Mellin transform that is not holomorphic at 1:
`J s = ∫_{(2,∞)} y^(−s)/log y`. -/
def J (s : ℂ) : ℂ := ∫ y in Set.Ioi (2 : ℝ), (y : ℂ) ^ (-s) / (Real.log y : ℂ)

/-- The slope of `z ↦ 1 − 2^(1−z)` at 1, an entire function. -/
def K (s : ℂ) : ℂ := dslope (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) 1 s

/-- `K` is entire. -/
theorem K_differentiable : Differentiable ℂ K := by
  have hf : Differentiable ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) := fun z =>
    (differentiableAt_const _).sub (((differentiableAt_const _).sub
      differentiableAt_id).const_cpow (Or.inl two_ne_zero))
  exact differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 hf.differentiableOn)

/-- A primitive of `K` on `ℂ`. -/
def Eprim : ℂ → ℂ := Classical.choose (Differentiable.isExactOn_univ K_differentiable)

/-- The entire function with `J = Eent − log(s − 1)` on `re s > 1`. -/
def Eent (s : ℂ) : ℂ := Eprim s + (J 2 - Eprim 2)

/-- `Eprim` is a primitive of `K`. -/
theorem hasDerivAt_Eprim (s : ℂ) : HasDerivAt Eprim (K s) s :=
  Classical.choose_spec (Differentiable.isExactOn_univ K_differentiable) s (Set.mem_univ s)

/-- Off 1, `K s = (1 − 2^(1−s))/(s − 1)`. -/
theorem K_of_ne {s : ℂ} (hs : s ≠ 1) : K s = (1 - (2 : ℂ) ^ (1 - s)) / (s - 1) := by
  unfold K
  rw [dslope_of_ne _ hs, slope_def_field]
  simp only [sub_self, Complex.cpow_zero, sub_zero]

/-- For `re s > 1`, the integrand of `J s` is integrable on `(2, ∞)`. -/
theorem J_integrable {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (-s) / (Real.log y : ℂ)) (Set.Ioi 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : IntegrableOn (fun y : ℝ => (Real.log 2)⁻¹ * y ^ (-s.re)) (Set.Ioi 2) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by linarith) two_pos) _
  have hmeas : AEStronglyMeasurable (fun y : ℝ => (y : ℂ) ^ (-s) / (Real.log y : ℂ))
      (volume.restrict (Set.Ioi 2)) :=
    ((Complex.measurable_ofReal.pow_const (-s)).div
      (Complex.measurable_ofReal.comp Real.measurable_log)).aestronglyMeasurable
  refine Integrable.mono' hb hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy2 : (2 : ℝ) < y := hy
  have hy0 : (0 : ℝ) < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hle : Real.log 2 ≤ Real.log y := Real.log_le_log two_pos hy2.le
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hly, Complex.neg_re, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hl2 hle) (Real.rpow_nonneg hy0.le _)

/-- For `re s > 1`, `J` has complex derivative `2^(1−s)/(1 − s)` at `s`. -/
theorem hasDerivAt_J {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt J ((2 : ℂ) ^ (1 - s) / (1 - s)) s := by
  have ha : 0 < (s.re - 1) / 2 := by linarith
  have hball : ∀ x ∈ Metric.ball s ((s.re - 1) / 2), 1 + (s.re - 1) / 2 ≤ x.re := by
    intro x hx
    have h1 : |(x - s).re| ≤ ‖x - s‖ := Complex.abs_re_le_norm _
    have h2 : ‖x - s‖ < (s.re - 1) / 2 := by simpa [dist_eq_norm] using hx
    have h3 := abs_le.mp (h1.trans h2.le)
    rw [Complex.sub_re] at h3
    linarith [h3.1]
  have hF'int : IntegrableOn (fun y : ℝ => -(y : ℂ) ^ (-s)) (Set.Ioi 2) :=
    (integrableOn_Ioi_cpow_of_lt (by simp; linarith) two_pos).neg
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (2 : ℝ)))
    (F := fun (x : ℂ) (y : ℝ) => (y : ℂ) ^ (-x) / (Real.log y : ℂ))
    (F' := fun (x : ℂ) (y : ℝ) => -(y : ℂ) ^ (-x))
    (x₀ := s) (s := Metric.ball s ((s.re - 1) / 2))
    (bound := fun y : ℝ => y ^ (-(1 + (s.re - 1) / 2)))
    (Metric.ball_mem_nhds s ha)
    (by
      filter_upwards [Metric.ball_mem_nhds s ha] with x hx
      exact (J_integrable (by linarith [hball x hx])).aestronglyMeasurable)
    (J_integrable hs)
    hF'int.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy x hx
      have hy0 : (0 : ℝ) < y := by linarith [mem_Ioi.mp hy]
      rw [norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [mem_Ioi.mp hy])
        (by linarith [hball x hx]))
    (integrableOn_Ioi_rpow_of_lt (by linarith) two_pos)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy x _
      have hy0 : (0 : ℝ) < y := by linarith [mem_Ioi.mp hy]
      have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
      have hlog : (Real.log y : ℂ) ≠ 0 := by
        exact_mod_cast (Real.log_pos (by linarith [mem_Ioi.mp hy])).ne'
      have h2 : HasDerivAt (fun z : ℂ => (y : ℂ) ^ (-z) / (Real.log y : ℂ))
          ((y : ℂ) ^ (-x) * Complex.log y * (-1) / (Real.log y : ℂ)) x :=
        ((hasDerivAt_id x).neg.const_cpow (Or.inl hyC)).div_const _
      refine h2.congr_deriv ?_
      rw [← Complex.ofReal_log hy0.le, mul_neg_one, neg_div, mul_div_assoc, div_self hlog,
        mul_one])
  have hval : (∫ y in Ioi (2 : ℝ), -(y : ℂ) ^ (-s)) = (2 : ℂ) ^ (1 - s) / (1 - s) := by
    have h := integral_Ioi_cpow_of_lt (a := -s) (by simp; linarith) two_pos
    rw [show -s + 1 = 1 - s by ring] at h
    rw [integral_neg, h]
    push_cast
    ring
  have h2 : HasDerivAt J (∫ y in Ioi (2 : ℝ), -(y : ℂ) ^ (-s)) s := key.2
  rwa [hval] at h2

/-- For `re s > 1`, `J s = Eent s − log(s − 1)`, with `Eent` entire. -/
theorem J_eq {s : ℂ} (hs : 1 < s.re) : J s = Eent s - Complex.log (s - 1) := by
  have hD : ∀ z ∈ {z : ℂ | 1 < z.re},
      HasDerivAt (fun z => J z + Complex.log (z - 1) - Eent z) 0 z := by
    intro z hz
    have hz' : 1 < z.re := hz
    have hz1 : z - 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have h1z : 1 - z ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hlog : HasDerivAt (fun t : ℂ => Complex.log (t - 1)) (1 / (z - 1)) z :=
      ((hasDerivAt_id' z).sub_const 1).clog
        (Complex.mem_slitPlane_iff.2 (Or.inl (by simp; linarith)))
    have hE : HasDerivAt Eent (K z) z := (hasDerivAt_Eprim z).add_const _
    have h := ((hasDerivAt_J hz').add hlog).sub hE
    refine h.congr_deriv ?_
    have hzne : z ≠ 1 := fun h => hz1 (by rw [h, sub_self])
    rw [K_of_ne hzne]
    field_simp
    try ring
  have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc := IsOpen.is_const_of_deriv_eq_zero hU (convex_halfSpace_re_gt 1).isPreconnected
    (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hD z hz).deriv) (x := s) (y := 2) hs (by norm_num : (1 : ℝ) < (2 : ℂ).re)
  beta_reduce at hc
  rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.log_one] at hc
  unfold Eent at hc ⊢
  linear_combination hc

/-- info: 'TableLiMellin.K_differentiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K_differentiable

/-- info: 'TableLiMellin.hasDerivAt_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_J

/-- info: 'TableLiMellin.J_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms J_eq

end

end TableLiMellin
