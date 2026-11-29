/-
TableLiPart — Li's Mellin form, by parts.
Block B7.2.6 of `lean_stage3/design/table_side.md`, design slug
`table_side.md#b726`. 2026-11-28.

The parts pair on `(x₀, ∞)`:
  u y = Li y,        u' y = 1 / log y,
  v y = y^(−s−1+1)/(−s−1+1) = −y^(−s)/s,   v' y = y^(−s−1).

  Li_mellin_integrable   L1 2 ≤ x₀, L2 1 < s.re ⊢ IntegrableOn (y ↦ Li y · y^(−s−1)) (Ioi x₀)
  logKernel_integrable   L1 2 ≤ x₀, L2 1 < s.re ⊢ IntegrableOn (y ↦ y^(−s)/log y) (Ioi x₀)
  Li_mul_cpow_tendsto    L2 1 < s.re ⊢ Li y · (y^(−s−1+1)/(−s−1+1)) → 0 as y → ∞
  mellin_Li              L1 2 ≤ x₀, L2 1 < s.re ⊢
                           ∫_{(x₀,∞)} Li y · y^(−s−1)
                             = (Li x₀ · x₀^(−s) + ∫_{(x₀,∞)} y^(−s)/log y) / s

The sizes. On y ≥ 2, 0 ≤ Li y ≤ 4y (`HalfClean.Li_bounds`), so
‖u·v'‖ ≤ 4y · y^(−σ−1) = 4·y^(−σ), integrable on (x₀, ∞) at σ > 1;
‖u'·v‖ ≤ y^(−σ)/(log 2 · ‖s‖); ‖u·v‖ ≤ (4/‖s‖)·y^(1−σ) → 0. No factor is lost; the
formula is an identity. With u y = y and s = 2 its shape reads
∫_{(x₀,∞)} y · y^(−3) = 1/x₀ = (x₀ · x₀^(−2) + ∫_{(x₀,∞)} y^(−2))/2.

What the next slice needs: B7.2.7, H's Mellin form, takes `mellin_Li` (Li's Mellin
transform is a boundary term plus the log kernel's integral, over s).

Pinned: Li_mellin_integrable, Li_mul_cpow_tendsto, mellin_Li.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.HalfClean

namespace TableLiPart

open Complex MeasureTheory Set Filter Topology

/-- `Li y · y^(−s−1)` is integrable on `(x₀, ∞)` for `x₀ ≥ 2`, `re s > 1`. -/
theorem Li_mellin_integrable {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => (Stage3.Li y : ℂ) * (y : ℂ) ^ (-s - 1)) (Set.Ioi x₀) := by
  have hx0 : 0 < x₀ := by linarith
  have hb : IntegrableOn (fun y : ℝ => 4 * y ^ (-s.re)) (Set.Ioi x₀) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by linarith) hx0) _
  have hLi : ContinuousOn (fun y : ℝ => (Stage3.Li y : ℂ)) (Set.Ioi x₀) := fun y hy =>
    ((Stage3.hasDerivAt_Li (by have : x₀ < y := hy; linarith)).ofReal_comp).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun y : ℝ => (Stage3.Li y : ℂ) * (y : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi x₀)) :=
    (hLi.aestronglyMeasurable measurableSet_Ioi).mul
      (Complex.measurable_ofReal.pow_const _).aestronglyMeasurable
  refine Integrable.mono' hb hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy2 : 2 ≤ y := by have : x₀ < y := hy; linarith
  have hy0 : (0 : ℝ) < y := by linarith
  obtain ⟨hL0, hL4⟩ := HalfClean.Li_bounds hy2
  have hre : (-s - 1).re = -s.re - 1 := by simp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0,
    Complex.norm_cpow_eq_rpow_re_of_pos hy0, hre]
  have hpow : y * y ^ (-s.re - 1) = y ^ (-s.re) := by
    have h := Real.rpow_add hy0 1 (-s.re - 1)
    rw [Real.rpow_one] at h
    rw [← h]; congr 1; ring
  calc Stage3.Li y * y ^ (-s.re - 1) ≤ (4 * y) * y ^ (-s.re - 1) :=
        mul_le_mul_of_nonneg_right hL4 (Real.rpow_nonneg hy0.le _)
    _ = 4 * y ^ (-s.re) := by rw [mul_assoc, hpow]

/-- The log kernel `y^(−s)/log y` is integrable on `(x₀, ∞)` for `x₀ ≥ 2`, `re s > 1`
(`TableLiMellin.J_integrable` with `2` replaced by `x₀`). -/
theorem logKernel_integrable {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (-s) / (Real.log y : ℂ)) (Set.Ioi x₀) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 < x₀ := by linarith
  have hb : IntegrableOn (fun y : ℝ => (Real.log 2)⁻¹ * y ^ (-s.re)) (Set.Ioi x₀) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by linarith) hx0) _
  have hmeas : AEStronglyMeasurable (fun y : ℝ => (y : ℂ) ^ (-s) / (Real.log y : ℂ))
      (volume.restrict (Set.Ioi x₀)) :=
    ((Complex.measurable_ofReal.pow_const (-s)).div
      (Complex.measurable_ofReal.comp Real.measurable_log)).aestronglyMeasurable
  refine Integrable.mono' hb hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy2 : 2 ≤ y := by have : x₀ < y := hy; linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hle : Real.log 2 ≤ Real.log y := Real.log_le_log two_pos hy2
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hly, Complex.neg_re, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hl2 hle) (Real.rpow_nonneg hy0.le _)

/-- The boundary term at infinity vanishes: `Li y · (y^(−s−1+1)/(−s−1+1)) → 0`, `re s > 1`. -/
theorem Li_mul_cpow_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun y : ℝ => (Stage3.Li y : ℂ) * ((y : ℂ) ^ (-s - 1 + 1) / (-s - 1 + 1)))
      atTop (𝓝 0) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have he : -s - 1 + 1 = -s := by ring
  refine squeeze_zero_norm' (a := fun y : ℝ => 4 / ‖s‖ * y ^ (1 - s.re)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with y hy2
    have hy0 : (0 : ℝ) < y := by linarith
    obtain ⟨hL0, hL4⟩ := HalfClean.Li_bounds hy2
    rw [he, norm_mul, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0,
      Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.neg_re]
    have hpow : y * y ^ (-s.re) = y ^ (1 - s.re) := by
      have h := Real.rpow_add hy0 1 (-s.re)
      rw [Real.rpow_one] at h
      rw [← h]; congr 1
    calc Stage3.Li y * (y ^ (-s.re) / ‖s‖) ≤ (4 * y) * (y ^ (-s.re) / ‖s‖) :=
          mul_le_mul_of_nonneg_right hL4 (div_nonneg (Real.rpow_nonneg hy0.le _) hsn.le)
      _ = 4 / ‖s‖ * y ^ (1 - s.re) := by rw [← hpow]; ring
  · have h := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).const_mul (4 / ‖s‖)
    simp only [neg_sub, mul_zero] at h
    exact h

/-- **Li's Mellin form, by parts.** For `x₀ ≥ 2` and `re s > 1`,
`∫_{(x₀,∞)} Li y · y^(−s−1) = (Li x₀ · x₀^(−s) + ∫_{(x₀,∞)} y^(−s)/log y) / s`. -/
theorem mellin_Li {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s : ℂ} (hs : 1 < s.re) :
    ∫ y in Set.Ioi x₀, (Stage3.Li y : ℂ) * (y : ℂ) ^ (-s - 1)
      = ((Stage3.Li x₀ : ℂ) * (x₀ : ℂ) ^ (-s)
          + ∫ y in Set.Ioi x₀, (y : ℂ) ^ (-s) / (Real.log y : ℂ)) / s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
  have hr : -s - 1 ≠ -1 := fun h => hs0 (by linear_combination -h)
  have he : -s - 1 + 1 = -s := by ring
  have hx1 : 1 < x₀ := by linarith
  have hx0 : 0 < x₀ := by linarith
  have hu : ∀ y ∈ Set.Ioi x₀, HasDerivAt (fun t : ℝ => (Stage3.Li t : ℂ))
      ((1 / Real.log y : ℝ) : ℂ) y := fun y hy =>
    (Stage3.hasDerivAt_Li (by have : x₀ < y := hy; linarith)).ofReal_comp
  have hv : ∀ y ∈ Set.Ioi x₀, HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s - 1 + 1) / (-s - 1 + 1))
      ((y : ℂ) ^ (-s - 1)) y := fun y hy =>
    hasDerivAt_ofReal_cpow_const' (ne_of_gt (by have : x₀ < y := hy; linarith)) hr
  have huv' : IntegrableOn ((fun t : ℝ => (Stage3.Li t : ℂ)) * fun t : ℝ => (t : ℂ) ^ (-s - 1))
      (Set.Ioi x₀) :=
    Li_mellin_integrable hx₀ hs
  have hu'v : IntegrableOn ((fun t : ℝ => ((1 / Real.log t : ℝ) : ℂ)) *
      fun t : ℝ => (t : ℂ) ^ (-s - 1 + 1) / (-s - 1 + 1)) (Set.Ioi x₀) := by
    refine IntegrableOn.congr_fun ((logKernel_integrable hx₀ hs).const_mul (-s)⁻¹) ?_
      measurableSet_Ioi
    intro y _
    simp only [Pi.mul_apply, he, Complex.ofReal_div, Complex.ofReal_one]
    ring
  have h_zero : Tendsto ((fun t : ℝ => (Stage3.Li t : ℂ)) *
      fun t : ℝ => (t : ℂ) ^ (-s - 1 + 1) / (-s - 1 + 1)) (𝓝[>] x₀)
      (𝓝 ((Stage3.Li x₀ : ℂ) * ((x₀ : ℂ) ^ (-s - 1 + 1) / (-s - 1 + 1)))) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((Stage3.hasDerivAt_Li hx1).ofReal_comp.continuousAt.mul
        (hasDerivAt_ofReal_cpow_const' hx0.ne' hr).continuousAt).tendsto)
  have hparts := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero
    (Li_mul_cpow_tendsto hs)
  beta_reduce at hparts
  have hint : ∫ y in Set.Ioi x₀, ((1 / Real.log y : ℝ) : ℂ) * ((y : ℂ) ^ (-s - 1 + 1) / (-s - 1 + 1))
      = (-s)⁻¹ * ∫ y in Set.Ioi x₀, (y : ℂ) ^ (-s) / (Real.log y : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro y _
    simp only [he, Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [hparts, hint, he]
  ring

/-- info: 'TableLiPart.Li_mellin_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Li_mellin_integrable

/-- info: 'TableLiPart.Li_mul_cpow_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Li_mul_cpow_tendsto

/-- info: 'TableLiPart.mellin_Li' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mellin_Li

end TableLiPart
