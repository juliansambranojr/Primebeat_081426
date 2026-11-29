/-
PsiTail — block B6.2b of `lean_stage3/design/target_logsaving.md`
(design slug target_logsaving.md#b62b). 2026-11-28.

Integrability and the tail under the ψ log saving: `E t / t²` is integrable on
`(1, ∞)`, `G y = c₀·y + r y` for `y > 1`, and `|r y| ≤ y·(log y)^(−B)/B`
eventually, for every `B > 0`.

Objects. `WindowsOfRH.E t = ψ t − t`, `WindowsOfRH.c0`,
`WindowsOfRH.r y = −y·∫_{(y,∞)} E/t²` (`Stage3/WindowsOfRH.lean`, defs only, no RH).
`G_eq_of_integrable` is `WindowsOfRH.G_eq`'s proof with the integrability as a
hypothesis. The tail weight `w_B t = (log t)^(−(B+1))/t` has the antiderivative
`g_B t = −(log t)^(−B)/B`.

Sizes. `∫_{(a,∞)} w_B = (log a)^(−B)/B`, exact. With the ψ saving at `B + 1`,
`|E t/t²| ≤ w_B t`, so `|r y| ≤ y·(log y)^(−B)/B`. Integrability uses the saving
at 2. No factor is lost; the tail integral is exact.

Regime. S1: 0 < B. S2: 1 < a. S3: max t₀ 2 ≤ t. S4: 1 < y.

Defs. none

Theorems.
  hasDerivAt_logTail {B t : ℝ} (hB : 0 < B) (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => -(Real.log u ^ (-B)) / B)
      (Real.log t ^ (-(B + 1)) / t) t
  integral_logTail {B a : ℝ} (hB : 0 < B) (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => Real.log t ^ (-(B + 1)) / t) (Set.Ioi a) ∧
      ∫ t in Set.Ioi a, Real.log t ^ (-(B + 1)) / t = Real.log a ^ (-B) / B
  E_div_le_of_saving {B t₀ t : ℝ}
    (h : ∀ t : ℝ, t₀ ≤ t → |ψ t - t| ≤ t / Real.log t ^ B)
    (ht : max t₀ 2 ≤ t) :
    |WindowsOfRH.E t / t ^ 2| ≤ Real.log t ^ (-B) / t
  E_div_integrableOn_of_saving (h : PsiLogSaving.StmtPsiLogSaving) :
    IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1)
  G_eq_of_integrable
    (hint : IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1))
    {y : ℝ} (hy : 1 < y) :
    LandauWindow.G y = WindowsOfRH.c0 * y + WindowsOfRH.r y
  r_le_of_saving (h : PsiLogSaving.StmtPsiLogSaving) {B : ℝ} (hB : 0 < B) :
    ∃ y₀ : ℝ, 1 < y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      |WindowsOfRH.r y| ≤ y * (Real.log y ^ (-B) / B)

Pinned: integral_logTail, E_div_integrableOn_of_saving, G_eq_of_integrable,
r_le_of_saving, each to [propext, Classical.choice, Quot.sound].

What the next slice needs. B6.2c shows `WindowsOfRH.c0 = 0` under the log saving;
B6.2d combines `G_eq_of_integrable` with `r_le_of_saving` at `B` into the leaf
`StmtGLogSaving`.
-/
import Stage3.WindowsOfRH
import Stage3.PsiLogSaving

open scoped ArithmeticFunction.vonMangoldt Chebyshev
open Finset MeasureTheory Filter Topology

namespace PsiTail

/-- The antiderivative of the tail weight: `d/dt (−(log t)^(−B)/B) = (log t)^(−(B+1))/t`. -/
theorem hasDerivAt_logTail {B t : ℝ} (hB : 0 < B) (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => -(Real.log u ^ (-B)) / B)
      (Real.log t ^ (-(B + 1)) / t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hB0 : B ≠ 0 := hB.ne'
  have hL : 0 < Real.log t := Real.log_pos ht
  have h := ((Real.hasDerivAt_log ht0).rpow_const (p := -B) (Or.inl hL.ne')).neg.div_const B
  have h2 : HasDerivAt (fun u : ℝ => -(Real.log u ^ (-B)) / B)
      (-(t⁻¹ * -B * Real.log t ^ (-B - 1)) / B) t := h
  refine h2.congr_deriv ?_
  rw [show (-B - 1 : ℝ) = -(B + 1) by ring]
  field_simp
  try ring

/-- The tail weight is integrable on `(a, ∞)` and its integral is `(log a)^(−B)/B`. -/
theorem integral_logTail {B a : ℝ} (hB : 0 < B) (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => Real.log t ^ (-(B + 1)) / t) (Set.Ioi a) ∧
      ∫ t in Set.Ioi a, Real.log t ^ (-(B + 1)) / t = Real.log a ^ (-B) / B := by
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt (fun u : ℝ => -(Real.log u ^ (-B)) / B)
      (Real.log x ^ (-(B + 1)) / x) x :=
    fun x hx => hasDerivAt_logTail hB (lt_of_lt_of_le ha hx)
  have hpos : ∀ x ∈ Set.Ioi a, 0 ≤ Real.log x ^ (-(B + 1)) / x := by
    intro x hx
    have hx1 : 1 < x := lt_trans ha hx
    exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1.le) _) (by linarith)
  have hlim : Tendsto (fun u : ℝ => -(Real.log u ^ (-B)) / B) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hB).comp Real.tendsto_log_atTop).neg.div_const B
    rw [neg_zero, zero_div] at this
    exact this
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  show (0 : ℝ) - -(Real.log a ^ (-B)) / B = Real.log a ^ (-B) / B
  ring

/-- The ψ saving at `B` bounds `E t / t²` by `(log t)^(−B)/t` for `t ≥ max t₀ 2`. -/
theorem E_div_le_of_saving {B t₀ t : ℝ}
    (h : ∀ t : ℝ, t₀ ≤ t → |ψ t - t| ≤ t / Real.log t ^ B)
    (ht : max t₀ 2 ≤ t) :
    |WindowsOfRH.E t / t ^ 2| ≤ Real.log t ^ (-B) / t := by
  have ht2 : 2 ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := by linarith
  have ht0' : t ≠ 0 := ht0.ne'
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hLB : 0 < Real.log t ^ B := Real.rpow_pos_of_pos hL B
  have hLB' : Real.log t ^ B ≠ 0 := hLB.ne'
  have hs := h t (le_trans (le_max_left _ _) ht)
  simp only [WindowsOfRH.E]
  rw [abs_div, abs_of_pos (pow_pos ht0 2), div_le_iff₀ (pow_pos ht0 2), Real.rpow_neg hL.le]
  refine le_trans hs (le_of_eq ?_)
  field_simp
  try ring

/-- **B6.2b (a).** Under the ψ log saving, `E t / t²` is integrable on `(1, ∞)`. -/
theorem E_div_integrableOn_of_saving (h : PsiLogSaving.StmtPsiLogSaving) :
    IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1) := by
  obtain ⟨t₀, h₂⟩ := h 2 two_pos
  have ha1 : 1 ≤ max t₀ 2 := le_trans one_le_two (le_max_right _ _)
  have ha1' : 1 < max t₀ 2 := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha1]
  refine IntegrableOn.union ?_ ?_
  · have hbound : ∀ t ∈ Set.Ioc 1 (max t₀ 2),
        ‖WindowsOfRH.E t / t ^ 2‖ ≤ ψ (max t₀ 2) + max t₀ 2 := by
      intro t ht
      have ht1 : 1 ≤ t := ht.1.le
      have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < t ^ 2 by positivity)]
      refine le_trans (div_le_self (abs_nonneg _) ht2) ?_
      simp only [WindowsOfRH.E]
      have hψ0 := Chebyshev.psi_nonneg t
      have hψ := Chebyshev.psi_mono ht.2
      rw [abs_le]
      constructor <;> linarith [ht.2]
    refine Integrable.mono' (g := fun _ => ψ (max t₀ 2) + max t₀ 2) ?_
      WindowsOfRH.E_div_measurable.aestronglyMeasurable ?_
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall hbound
  · have hint := (integral_logTail one_pos ha1').1
    rw [show (-(1 + 1) : ℝ) = -2 by norm_num] at hint
    refine Integrable.mono' hint WindowsOfRH.E_div_measurable.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall (fun t ht => by
      rw [Real.norm_eq_abs]; exact E_div_le_of_saving h₂ (le_of_lt ht))

/-- **B6.2b (b).** With `E t / t²` integrable on `(1, ∞)`, `G y = c₀·y + r y` for `y > 1`. -/
theorem G_eq_of_integrable
    (hint : IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1))
    {y : ℝ} (hy : 1 < y) :
    LandauWindow.G y = WindowsOfRH.c0 * y + WindowsOfRH.r y := by
  have hy0 : 0 < y := by linarith
  have hintC : IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioc 1 y) :=
    hint.mono_set Set.Ioc_subset_Ioi_self
  have hintI : IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi y) :=
    hint.mono_set (Set.Ioi_subset_Ioi hy.le)
  have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 y) := by
    have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 y) :=
      continuousOn_inv₀.mono (fun t ht => ne_of_gt (lt_of_lt_of_le one_pos ht.1))
    exact (hc.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hlog : ∫ t in Set.Ioc 1 y, t⁻¹ = Real.log y := by
    rw [← intervalIntegral.integral_of_le hy.le, integral_inv_of_pos one_pos hy0, div_one]
  have hsplit : ∫ t in Set.Ioi 1, WindowsOfRH.E t / t ^ 2
      = (∫ t in Set.Ioc 1 y, WindowsOfRH.E t / t ^ 2)
        + (∫ t in Set.Ioi y, WindowsOfRH.E t / t ^ 2) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hintC hintI,
      Set.Ioc_union_Ioi_eq_Ioi hy.le]
  have hpsi : ∫ t in Set.Ioc 1 y, ψ t / t ^ 2
      = (∫ t in Set.Ioc 1 y, WindowsOfRH.E t / t ^ 2) + (∫ t in Set.Ioc 1 y, t⁻¹) := by
    rw [← integral_add hintC hinv]
    refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [WindowsOfRH.E]
    field_simp
    try ring
  rw [LandauWindow.G, WindowsOfRH.rampSum_eq_integral hy.le, hpsi, hlog, WindowsOfRH.c0,
    WindowsOfRH.r, hsplit]
  ring

/-- **B6.2b (c).** Under the ψ log saving, for every `B > 0`, eventually
`|r y| ≤ y·(log y)^(−B)/B`. -/
theorem r_le_of_saving (h : PsiLogSaving.StmtPsiLogSaving) {B : ℝ} (hB : 0 < B) :
    ∃ y₀ : ℝ, 1 < y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      |WindowsOfRH.r y| ≤ y * (Real.log y ^ (-B) / B) := by
  obtain ⟨t₀, h₁⟩ := h (B + 1) (by linarith)
  have hy₀ : 1 < max t₀ 2 := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  refine ⟨max t₀ 2, hy₀, fun y hy => ?_⟩
  have hy1 : 1 < y := lt_of_lt_of_le hy₀ hy
  have hy0 : 0 < y := by linarith
  have hb := integral_logTail hB hy1
  have hI : |∫ t in Set.Ioi y, WindowsOfRH.E t / t ^ 2| ≤ Real.log y ^ (-B) / B := by
    rw [← hb.2, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hb.1 ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall (fun t ht => by
      rw [Real.norm_eq_abs]; exact E_div_le_of_saving h₁ (hy.trans (le_of_lt ht)))
  simp only [WindowsOfRH.r]
  rw [abs_mul, abs_neg, abs_of_pos hy0]
  exact mul_le_mul_of_nonneg_left hI hy0.le

/-- info: 'PsiTail.integral_logTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integral_logTail

/--
info: 'PsiTail.E_div_integrableOn_of_saving' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms E_div_integrableOn_of_saving

/-- info: 'PsiTail.G_eq_of_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms G_eq_of_integrable

/-- info: 'PsiTail.r_le_of_saving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms r_le_of_saving

end PsiTail
