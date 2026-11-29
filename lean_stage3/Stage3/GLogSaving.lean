/-
GLogSaving — block B6.2c of `lean_stage3/design/target_logsaving.md`
(design slug target_logsaving.md#b62c). 2026-11-28. B6.2d folded in.

The constant of G is zero under the ψ log saving, and the leaf `StmtGLogSaving`.

Objects. `WindowsOfRH.E, c0, r` and `PsiTail.G_eq_of_integrable` (B6.2b):
`G y = c0·y + r y` on `(1, ∞)`. `LandauMellinG.Phi` is G's Mellin transform,
regular at 1 (`LandauPoleLocal.Phi_regular_at_one`). `phi_sub_pole_le_of` is
`WindowsOfRH.phi_sub_pole_le` with any integrable majorant `b` of `|r y|/y²`;
here `b y = A/(y·(1 + log y)²)`, whose antiderivative is `−(1 + log y)⁻¹`.

Sizes. On `(1, y₀]`: `|r y| ≤ C₀·y` with `C₀ = ∫_{(1,∞)} |E/t²|`, so
`|r y|/y² ≤ C₀(1 + log y₀)²/(y(1 + log y)²)`. On `[y₀, ∞)`, `y₀ ≥ e`:
`|r y|/y² ≤ 1/(2y log² y) ≤ 2/(y(1 + log y)²)`. `A := max 2 (C₀(1 + log y₀)²)`,
`∫_{(1,∞)} b = A`, so `‖Phi σ − c0/(σ − 1)‖` is bounded for σ > 1 and regularity
gives `c0 = 0`. No factor is lost; the majorant does not depend on σ.

Regime. C1: `h : PsiLogSaving.StmtPsiLogSaving`. C2: 1 ≤ t. C3: 1 < σ. C4: 1 < y.

Defs. none

Theorems.
  hasDerivAt_invLog {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun u : ℝ => -(1 + Real.log u)⁻¹) (1 / (t * (1 + Real.log t) ^ 2)) t
  integrableOn_invLog :
    IntegrableOn (fun t : ℝ => 1 / (t * (1 + Real.log t) ^ 2)) (Set.Ioi 1)
  r_le_mul (hint : IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1))
    {y : ℝ} (hy : 1 < y) :
    |WindowsOfRH.r y| ≤ y * ∫ t in Set.Ioi 1, |WindowsOfRH.E t / t ^ 2|
  r_div_le (h : PsiLogSaving.StmtPsiLogSaving) :
    ∃ A : ℝ, ∀ y ∈ Set.Ioi (1 : ℝ),
      |WindowsOfRH.r y| / y ^ 2 ≤ A * (1 / (y * (1 + Real.log y) ^ 2))
  phi_sub_pole_le_of {c : ℝ} {r b : ℝ → ℝ}
    (hG : ∀ y ∈ Set.Ioi (1 : ℝ), LandauWindow.G y = c * y + r y)
    (hb : IntegrableOn b (Set.Ioi 1))
    (hrb : ∀ y ∈ Set.Ioi (1 : ℝ), |r y| / y ^ 2 ≤ b y) {σ : ℝ} (hσ : 1 < σ) :
    ‖LandauMellinG.Phi σ - c / ((σ : ℂ) - 1)‖ ≤ ∫ y in Set.Ioi 1, b y
  const_eq_zero_of_bdd {c B₀ : ℝ}
    (hbd : ∀ σ : ℝ, 1 < σ → ‖LandauMellinG.Phi σ - c / ((σ : ℂ) - 1)‖ ≤ B₀) : c = 0
  c0_eq_zero (h : PsiLogSaving.StmtPsiLogSaving) : WindowsOfRH.c0 = 0
  gLogSaving : TargetTransfer.StmtGLogSaving
  rh_of_transfer_only (hT : TargetTransfer.StmtTransfer) : RiemannHypothesis

Pinned: c0_eq_zero, gLogSaving, rh_of_transfer_only, each to
[propext, Classical.choice, Quot.sound].

What the next slice needs. Nothing from this module beyond `gLogSaving`:
`rh_of_transfer_only` leaves `TargetTransfer.StmtTransfer` as the only open
statement of the side route.
-/
import Stage3.PsiTail
import Stage3.TargetTransfer

open scoped ArithmeticFunction.vonMangoldt Chebyshev
open Finset MeasureTheory Filter Topology

namespace GLogSaving

/-- The antiderivative of the majorant: `d/dt (−(1 + log t)⁻¹) = 1/(t(1 + log t)²)`. -/
theorem hasDerivAt_invLog {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun u : ℝ => -(1 + Real.log u)⁻¹) (1 / (t * (1 + Real.log t) ^ 2)) t := by
  have ht0 : 0 < t := by linarith
  have hL : 0 ≤ Real.log t := Real.log_nonneg ht
  have hpos : 0 < 1 + Real.log t := by linarith
  have h1 : HasDerivAt (fun u => 1 + Real.log u) (t⁻¹) t :=
    (Real.hasDerivAt_log (ne_of_gt ht0)).const_add 1
  have h2 := (h1.inv (ne_of_gt hpos)).neg
  refine h2.congr_deriv ?_
  field_simp

/-- The majorant `1/(t(1 + log t)²)` is integrable on `(1, ∞)`. -/
theorem integrableOn_invLog :
    IntegrableOn (fun t : ℝ => 1 / (t * (1 + Real.log t) ^ 2)) (Set.Ioi 1) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (g := fun u : ℝ => -(1 + Real.log u)⁻¹) (l := 0)
    (fun x hx => hasDerivAt_invLog hx) (fun x hx => ?_) ?_
  · have hx0 : 0 < x := lt_trans one_pos hx
    exact one_div_nonneg.2 (mul_nonneg hx0.le (sq_nonneg _))
  · have := (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ 1 Real.tendsto_log_atTop)).neg
    simpa [neg_zero] using this

/-- With `E/t²` integrable on `(1, ∞)`, `|r y| ≤ y·C₀`, `C₀ = ∫_{(1,∞)} |E/t²|`. -/
theorem r_le_mul (hint : IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1))
    {y : ℝ} (hy : 1 < y) :
    |WindowsOfRH.r y| ≤ y * ∫ t in Set.Ioi 1, |WindowsOfRH.E t / t ^ 2| := by
  have hy0 : 0 < y := by linarith
  simp only [WindowsOfRH.r]
  rw [abs_mul, abs_neg, abs_of_pos hy0]
  refine mul_le_mul_of_nonneg_left ?_ hy0.le
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact setIntegral_mono_set hint.abs (ae_of_all _ fun _ => abs_nonneg _)
    (Set.Ioi_subset_Ioi hy.le).eventuallyLE

/-- Under the ψ log saving, `|r y|/y² ≤ A/(y(1 + log y)²)` on `(1, ∞)` for some `A`. -/
theorem r_div_le (h : PsiLogSaving.StmtPsiLogSaving) :
    ∃ A : ℝ, ∀ y ∈ Set.Ioi (1 : ℝ),
      |WindowsOfRH.r y| / y ^ 2 ≤ A * (1 / (y * (1 + Real.log y) ^ 2)) := by
  obtain ⟨y₁, -, hr₁⟩ := PsiTail.r_le_of_saving h two_pos
  have hint := PsiTail.E_div_integrableOn_of_saving h
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = max y₁ (Real.exp 1) := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = ∫ t in Set.Ioi 1, |WindowsOfRH.E t / t ^ 2| := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by
    rw [hC₀]
    exact setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _
  have hy₁0 : y₁ ≤ y₀ := hy₀ ▸ le_max_left _ _
  have he0 : Real.exp 1 ≤ y₀ := hy₀ ▸ le_max_right _ _
  refine ⟨max 2 (C₀ * (1 + Real.log y₀) ^ 2), fun y hy => ?_⟩
  have hy1 : 1 < y := hy
  have hy0 : 0 < y := by linarith
  have hyne : y ≠ 0 := hy0.ne'
  have hL0 : 0 ≤ Real.log y := Real.log_nonneg hy1.le
  have hP : 0 < 1 + Real.log y := by linarith
  have hPne : 1 + Real.log y ≠ 0 := hP.ne'
  have hD : 0 < y * (1 + Real.log y) ^ 2 := mul_pos hy0 (pow_pos hP 2)
  rcases lt_or_ge y y₀ with hyy | hyy
  · -- y < y₀: the integrable bound
    have h1 : |WindowsOfRH.r y| / y ^ 2 ≤ C₀ / y := by
      have h0 := div_le_div_of_nonneg_right (r_le_mul hint hy1) (sq_nonneg y)
      rw [← hC₀] at h0
      calc |WindowsOfRH.r y| / y ^ 2 ≤ y * C₀ / y ^ 2 := h0
        _ = C₀ / y := by
          field_simp
          try ring
    have hlog : Real.log y ≤ Real.log y₀ := Real.log_le_log hy0 hyy.le
    have hsq : (1 + Real.log y) ^ 2 ≤ (1 + Real.log y₀) ^ 2 :=
      pow_le_pow_left₀ hP.le (by linarith) 2
    have h2 : C₀ / y = C₀ * (1 + Real.log y) ^ 2 * (1 / (y * (1 + Real.log y) ^ 2)) := by
      field_simp
      try ring
    calc |WindowsOfRH.r y| / y ^ 2 ≤ C₀ / y := h1
      _ = C₀ * (1 + Real.log y) ^ 2 * (1 / (y * (1 + Real.log y) ^ 2)) := h2
      _ ≤ C₀ * (1 + Real.log y₀) ^ 2 * (1 / (y * (1 + Real.log y) ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC₀0)
            (one_div_pos.2 hD).le
      _ ≤ max 2 (C₀ * (1 + Real.log y₀) ^ 2) * (1 / (y * (1 + Real.log y) ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (one_div_pos.2 hD).le
  · -- y₀ ≤ y: the saving at B = 2
    have hey : Real.exp 1 ≤ y := he0.trans hyy
    have hL1 : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).2 hey
    have hr := hr₁ y (hy₁0.trans hyy)
    obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log y := ⟨_, rfl⟩
    rw [← hLdef] at hr hL1 hD ⊢
    have hLpos : 0 < L := by linarith
    have hLne : L ≠ 0 := hLpos.ne'
    have hpow : L ^ (-(2 : ℝ)) = (L ^ 2)⁻¹ := by
      rw [Real.rpow_neg hLpos.le, Real.rpow_two]
    rw [hpow] at hr
    have h1 : |WindowsOfRH.r y| / y ^ 2 ≤ (L ^ 2)⁻¹ / (2 * y) := by
      calc |WindowsOfRH.r y| / y ^ 2 ≤ y * ((L ^ 2)⁻¹ / 2) / y ^ 2 :=
            div_le_div_of_nonneg_right hr (sq_nonneg y)
        _ = (L ^ 2)⁻¹ / (2 * y) := by
          field_simp
          try ring
    have hsq : (1 + L) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
    have key : y * (1 + L) ^ 2 ≤ y * (4 * L ^ 2) := by
      rw [← h4]
      exact mul_le_mul_of_nonneg_left hsq hy0.le
    have hd1 : 0 < 2 * y * L ^ 2 := mul_pos (mul_pos two_pos hy0) (pow_pos hLpos 2)
    have h2 : (L ^ 2)⁻¹ / (2 * y) ≤ 2 * (1 / (y * (1 + L) ^ 2)) := by
      have e1 : (L ^ 2)⁻¹ / (2 * y) = 1 / (2 * y * L ^ 2) := by
        field_simp
        try ring
      have e2 : 2 * (1 / (y * (1 + L) ^ 2)) = 2 / (y * (1 + L) ^ 2) := by ring
      rw [e1, e2, div_le_div_iff₀ hd1 hD]
      linarith [key]
    calc |WindowsOfRH.r y| / y ^ 2 ≤ (L ^ 2)⁻¹ / (2 * y) := h1
      _ ≤ 2 * (1 / (y * (1 + L) ^ 2)) := h2
      _ ≤ max 2 (C₀ * (1 + Real.log y₀) ^ 2) * (1 / (y * (1 + L) ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (one_div_pos.2 hD).le

/-- **The Mellin transform less its pole, with an integrable majorant.** If
`G y = c·y + r y` on `(1, ∞)` and `|r y|/y² ≤ b y` with `b` integrable, then for `σ > 1`,
`‖Phi σ − c/(σ − 1)‖ ≤ ∫_{(1,∞)} b`. -/
theorem phi_sub_pole_le_of {c : ℝ} {r b : ℝ → ℝ}
    (hG : ∀ y ∈ Set.Ioi (1 : ℝ), LandauWindow.G y = c * y + r y)
    (hb : IntegrableOn b (Set.Ioi 1))
    (hrb : ∀ y ∈ Set.Ioi (1 : ℝ), |r y| / y ^ 2 ≤ b y) {σ : ℝ} (hσ : 1 < σ) :
    ‖LandauMellinG.Phi σ - c / ((σ : ℂ) - 1)‖ ≤ ∫ y in Set.Ioi 1, b y := by
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hInt := LandauMellinG.G_mellin_integrable hs
  have hC : IntegrableOn (fun y : ℝ => (c : ℂ) * (y : ℂ) ^ (-(σ : ℂ))) (Set.Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos).const_mul _
  have hpole : ∫ y in Set.Ioi (1 : ℝ), (c : ℂ) * (y : ℂ) ^ (-(σ : ℂ))
      = c / ((σ : ℂ) - 1) := by
    rw [integral_const_mul, WindowsOfRH.integral_cpow_neg hσ]
    ring
  have hdiff : LandauMellinG.Phi σ - c / ((σ : ℂ) - 1)
      = ∫ y in Set.Ioi (1 : ℝ),
          ((LandauWindow.G y : ℂ) * (y : ℂ) ^ (-(σ : ℂ) - 1)
            - (c : ℂ) * (y : ℂ) ^ (-(σ : ℂ))) := by
    rw [integral_sub hInt hC, ← LandauMellinG.mellin_G hs, hpole]
  rw [hdiff]
  refine norm_integral_le_of_norm_le hb ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  have hy0 : 0 < y := lt_trans one_pos hy
  have heq : (LandauWindow.G y : ℂ) * (y : ℂ) ^ (-(σ : ℂ) - 1)
      - (c : ℂ) * (y : ℂ) ^ (-(σ : ℂ)) = (r y : ℂ) * (y : ℂ) ^ (-(σ : ℂ) - 1) := by
    rw [hG y hy, ← WindowsOfRH.mul_cpow_eq hy0 σ]
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hy0]
  have hre : (-(σ : ℂ) - 1).re = -σ - 1 := by simp
  rw [hre]
  have hy1 : (1 : ℝ) ≤ y := le_of_lt hy
  have hp1 : y ^ (-σ - 1) ≤ y ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have hp2 : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
    rw [Real.rpow_neg hy0.le, Real.rpow_two]
  calc |r y| * y ^ (-σ - 1) ≤ |r y| * (y ^ 2)⁻¹ := by
        rw [← hp2]
        exact mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
    _ = |r y| / y ^ 2 := (div_eq_mul_inv _ _).symm
    _ ≤ b y := hrb y hy

/-- **The constant is zero when the rest is bounded.** If `‖Phi σ − c/(σ − 1)‖ ≤ B₀`
for every `σ > 1`, then `c = 0`: `Phi` is regular at `1`. -/
theorem const_eq_zero_of_bdd {c B₀ : ℝ}
    (hbd : ∀ σ : ℝ, 1 < σ → ‖LandauMellinG.Phi σ - c / ((σ : ℂ) - 1)‖ ≤ B₀) : c = 0 := by
  obtain ⟨h, hh, hev⟩ := LandauPoleLocal.Phi_regular_at_one
  -- the real approach to 1 from the right, carried into ℂ
  have hmap : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      intro h1
      have h1' : (σ : ℂ) = 1 := h1
      have : σ = 1 := by exact_mod_cast h1'
      exact absurd this (ne_of_gt hσ)
  -- along it, (σ − 1)·Phi σ tends to 0, by the regularity
  have hlim0 : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * LandauMellinG.Phi σ)
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hcont : Tendsto h (𝓝 (1 : ℂ)) (𝓝 (h 1)) := hh.continuousAt.tendsto
    have hh' : Tendsto (fun σ : ℝ => h σ) (𝓝[>] (1 : ℝ)) (𝓝 (h 1)) :=
      hcont.comp (hmap.mono_right nhdsWithin_le_nhds)
    have hsub : Tendsto (fun σ : ℝ => (σ : ℂ) - 1) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have := (hmap.mono_right nhdsWithin_le_nhds).sub_const (1 : ℂ)
      simpa using this
    have hprod := hsub.mul hh'
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hmap.eventually hev] with σ hσ
    rw [hσ]
  -- and it tends to c, by the bound on the rest
  have hlimc : Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) * LandauMellinG.Phi σ)
      (𝓝[>] (1 : ℝ)) (𝓝 (c : ℂ)) := by
    have hrest : Tendsto (fun σ : ℝ =>
        ((σ : ℂ) - 1) * (LandauMellinG.Phi σ - c / ((σ : ℂ) - 1)))
        (𝓝[>] (1 : ℝ)) (𝓝 0) := by
      have hb : Tendsto (fun σ : ℝ => (σ - 1) * B₀) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
        have : Tendsto (fun σ : ℝ => (σ - 1) * B₀) (𝓝 (1 : ℝ))
            (𝓝 ((1 - 1) * B₀)) :=
          ((continuous_id.sub continuous_const).mul continuous_const).tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ1 : (1 : ℝ) < σ := hσ
      rw [norm_mul]
      have hn1 : ‖(σ : ℂ) - 1‖ = σ - 1 := by
        rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by linarith)]
      rw [hn1]
      exact mul_le_mul_of_nonneg_left (hbd σ hσ1) (by linarith)
    have hsum := hrest.add_const (c : ℂ)
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ1 : (1 : ℝ) < σ := hσ
    have hne : (σ : ℂ) - 1 ≠ 0 := by
      intro h0
      have : (σ : ℂ) = 1 := by linear_combination h0
      exact absurd (by exact_mod_cast this) (ne_of_gt hσ1)
    field_simp
    try ring
  have := tendsto_nhds_unique hlimc hlim0
  exact_mod_cast this

/-- **B6.2c.** Under the ψ log saving, the constant `c₀` of `G` is zero. -/
theorem c0_eq_zero (h : PsiLogSaving.StmtPsiLogSaving) : WindowsOfRH.c0 = 0 := by
  have hint := PsiTail.E_div_integrableOn_of_saving h
  have hG : ∀ y ∈ Set.Ioi (1 : ℝ), LandauWindow.G y = WindowsOfRH.c0 * y + WindowsOfRH.r y :=
    fun y hy => PsiTail.G_eq_of_integrable hint hy
  obtain ⟨A, hA⟩ := r_div_le h
  have hb : IntegrableOn (fun y : ℝ => A * (1 / (y * (1 + Real.log y) ^ 2))) (Set.Ioi 1) :=
    integrableOn_invLog.const_mul A
  exact const_eq_zero_of_bdd (fun σ hσ => phi_sub_pole_le_of hG hb hA hσ)

/-- **B6.2d, the leaf.** `|G y| ≤ y/(log y)^B` for all large `y`, for every `B > 0`. -/
theorem gLogSaving : TargetTransfer.StmtGLogSaving := by
  intro B hB
  have h := PsiLogSaving.psiLogSaving
  obtain ⟨y₁, hy₁, hr⟩ := PsiTail.r_le_of_saving h (B := B + 1) (by linarith)
  have hint := PsiTail.E_div_integrableOn_of_saving h
  have hc := c0_eq_zero h
  refine ⟨max y₁ (Real.exp 1), fun y hy => ?_⟩
  have hy1y : y₁ ≤ y := (le_max_left _ _).trans hy
  have hy1 : 1 < y := lt_of_lt_of_le hy₁ hy1y
  have hy0 : 0 < y := by linarith
  have hL1 : 1 ≤ Real.log y := (Real.le_log_iff_exp_le hy0).2 ((le_max_right _ _).trans hy)
  have hG : LandauWindow.G y = WindowsOfRH.r y := by
    rw [PsiTail.G_eq_of_integrable hint hy1, hc, zero_mul, zero_add]
  rw [hG]
  have hL0 : 0 ≤ Real.log y := by linarith
  have h1 : Real.log y ^ (-(B + 1)) / (B + 1) ≤ Real.log y ^ (-(B + 1)) :=
    div_le_self (Real.rpow_nonneg hL0 _) (by linarith)
  have h2 : Real.log y ^ (-(B + 1)) ≤ Real.log y ^ (-B) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h3 : Real.log y ^ (-B) = (Real.log y ^ B)⁻¹ := Real.rpow_neg hL0 B
  calc |WindowsOfRH.r y| ≤ y * (Real.log y ^ (-(B + 1)) / (B + 1)) := hr y hy1y
    _ ≤ y * Real.log y ^ (-B) := mul_le_mul_of_nonneg_left (h1.trans h2) hy0.le
    _ = y / Real.log y ^ B := by rw [h3, div_eq_mul_inv]

/-- RH from the transfer alone: the log saving is now a theorem. -/
theorem rh_of_transfer_only (hT : TargetTransfer.StmtTransfer) : RiemannHypothesis :=
  TargetTransfer.rh_of_transfer hT gLogSaving

/-- info: 'GLogSaving.c0_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms c0_eq_zero

/-- info: 'GLogSaving.gLogSaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gLogSaving

/--
info: 'GLogSaving.rh_of_transfer_only' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rh_of_transfer_only

end GLogSaving
