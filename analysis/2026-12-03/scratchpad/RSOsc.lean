import Mathlib
import PrimeNumberTheoremAnd.IEANTN.ZetaAppendix

/-!
RSOsc — the oscillating integrals of the Riemann–Siegel error, left of the stationary point.

PNT+ (`ZetaAppendix.lemma_aachfour`) estimates `∫_a^b t^(−s) e(νt) dt` when `[a, b]` lies right of the stationary
point `t = τ/(2πν)`. The Riemann–Siegel error also needs the left side, where the cut integrals `∫_0^x` live.
The exact two-term expansion (`ZetaAppendix.integral_power_phase_ibp`) holds on either side; what changes is that
the two remainder weights increase instead of decrease, so they are bounded by their value at the right end.

  monophase_inc   the monotone-phase bound with an increasing weight: `‖∫ h e(φ)‖ ≤ |g b|/π`
  aachfour_left   left of the stationary point, `∫ = Φ b − Φ a + b^(−σ−1)/(2π²)·E`,
                  `‖E‖ ≤ σ/(c/b − ν)² + (c/b)/(c/b − ν)³`
-/

namespace RSOsc

open Real Complex MeasureTheory Set ZetaAppendix

noncomputable section

/-- **The monotone-phase bound with an increasing weight.** The mirror image of PNT+'s `lemma_aachmonophase`,
by the reflection `t ↦ a + b − t`. -/
theorem monophase_inc {a b : ℝ} (ha : a < b) (φ : ℝ → ℝ) (hφ_C1 : ContDiffOn ℝ 1 φ (Icc a b))
    (hφ'_ne0 : ∀ t ∈ Icc a b, deriv φ t ≠ 0) (h g : ℝ → ℝ) (hg : ∀ t, g t = h t / deriv φ t)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_mon : MonotoneOn (fun t ↦ |g t|) (Icc a b)) :
    ‖∫ t in Icc a b, h t * ZetaAppendix.e (φ t)‖ ≤ |g b| / π := by
  set ψ : ℝ → ℝ := fun u => φ (a + b - u) with hψdef
  set h' : ℝ → ℝ := fun u => h (a + b - u) with hh'
  set g' : ℝ → ℝ := fun u => -g (a + b - u) with hg'def
  have hmaps : MapsTo (fun u : ℝ => a + b - u) (Icc a b) (Icc a b) :=
    fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hψ : ContDiffOn ℝ 1 ψ (Icc a b) :=
    hφ_C1.comp (by fun_prop : ContDiff ℝ 1 (fun u : ℝ => a + b - u)).contDiffOn hmaps
  have hdψ : ∀ u, deriv ψ u = -deriv φ (a + b - u) := fun u => deriv_comp_const_sub ..
  have hg' : ∀ u, g' u = h' u / deriv ψ u := by
    intro u; simp only [hg'def, hh', hdψ, hg, div_neg]
  have hcont' : ContinuousOn g' (Icc a b) :=
    (hg_cont.comp (by fun_prop : Continuous fun u : ℝ => a + b - u).continuousOn hmaps).neg
  have hanti : AntitoneOn (fun u ↦ |g' u|) (Icc a b) := by
    intro u hu v hv huv
    simp only [hg'def, abs_neg]
    exact hg_mon (hmaps hv) (hmaps hu) (by linarith)
  have hb := lemma_aachmonophase ha ψ hψ
    (fun u hu => by rw [hdψ]; exact neg_ne_zero.mpr (hφ'_ne0 _ (hmaps hu))) h' g' hg' hcont' hanti
  have heq : ∫ t in Icc a b, (h t : ℂ) * ZetaAppendix.e (φ t) = ∫ u in Icc a b, (h' u : ℂ) * ZetaAppendix.e (ψ u) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.le,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.le]
    have := intervalIntegral.integral_comp_sub_left (fun t => (h t : ℂ) * ZetaAppendix.e (φ t)) (a + b)
      (a := a) (b := b)
    simp only [add_sub_cancel_right, add_sub_cancel_left] at this
    rw [← this]
  rw [heq]
  calc _ ≤ |g' a| / π := hb
    _ = |g b| / π := by simp [hg'def]

/-- The phase `νt − c log t`, its derivative and its second derivative, for `t > 0`. -/
theorem deriv_phase (ν c : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun t : ℝ => ν * t - c * Real.log t) t = ν - c / t := by
  have h : HasDerivAt (fun t : ℝ => ν * t - c * Real.log t) (ν * 1 - c * t⁻¹) t :=
    ((hasDerivAt_id t).const_mul ν).sub ((Real.hasDerivAt_log ht.ne').const_mul c)
  rw [h.deriv]; field_simp

theorem deriv_deriv_phase (ν c : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun t : ℝ => ν * t - c * Real.log t)) t = c / t ^ 2 := by
  have hev : deriv (fun t : ℝ => ν * t - c * Real.log t) =ᶠ[nhds t] fun t => ν - c * t⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [deriv_phase ν c hu]; field_simp
  rw [hev.deriv_eq]
  have h : HasDerivAt (fun t : ℝ => ν - c * t⁻¹) (-(c * (-(t ^ 2)⁻¹))) t :=
    ((hasDerivAt_inv ht.ne').const_mul c).const_sub ν
  rw [h.deriv]; field_simp

/-- **Left of the stationary point.** For `0 ≤ σ ≤ 1`, `c, ν > 0` and `0 < a < b` with `νb < c` (so the
stationary point `c/ν` lies right of `b`), the two-term expansion holds with a remainder measured at `b`. -/
theorem aachfour_left (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : ν * b < c) :
    let φ : ℝ → ℝ := fun t ↦ ν * t - c * Real.log t
    let Φ : ℝ → ℂ := fun t ↦ (t ^ (-σ) : ℝ) * ZetaAppendix.e (φ t) / (2 * π * I * (deriv φ t))
    ∃ E : ℂ, ∫ t in Icc a b, (t ^ (-σ) : ℝ) * ZetaAppendix.e (φ t) = Φ b - Φ a +
      ((b ^ (-σ - 1) : ℝ) / (2 * π ^ 2)) * E ∧
      ‖E‖ ≤ σ / (c / b - ν) ^ 2 + (c / b) / (c / b - ν) ^ 3 := by
  intro φ Φ
  have hpos : ∀ t ∈ Icc a b, 0 < t := fun t ht => lt_of_lt_of_le ha ht.1
  have hd : ∀ t ∈ Icc a b, deriv φ t = ν - c / t := fun t ht => deriv_phase ν c (hpos t ht)
  have hdd : ∀ t ∈ Icc a b, deriv (deriv φ) t = c / t ^ 2 := fun t ht => deriv_deriv_phase ν c (hpos t ht)
  -- on `[a, b]`, `c − νt > 0`
  have hgap : ∀ t ∈ Icc a b, 0 < c - ν * t := fun t ht => by nlinarith [ht.2]
  have hd_neg : ∀ t ∈ Icc a b, deriv φ t < 0 := by
    intro t ht; rw [hd t ht]
    have := hgap t ht; have := hpos t ht
    rw [sub_neg, lt_div_iff₀ this]; linarith
  have h_phi_ne : ∀ t ∈ Icc a b, deriv φ t ≠ 0 := fun t ht => (hd_neg t ht).ne
  have hsmooth : ContDiffOn ℝ 2 φ (Ioi 0) := by
    apply ContDiffOn.sub
    · fun_prop
    · exact contDiffOn_const.mul (contDiffOn_log.mono fun x hx => ne_of_gt hx)
  have hIcc : Icc a b ⊆ Ioi 0 := fun t ht => hpos t ht
  have h_diff : ∀ t ∈ Icc a b, DifferentiableAt ℝ φ t :=
    fun t ht => (hsmooth.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds (hpos t ht))
  have h_diff2 : ∀ t ∈ Icc a b, DifferentiableAt ℝ (deriv φ) t := by
    intro t ht
    have h := hsmooth.contDiffAt (Ioi_mem_nhds (hpos t ht))
    have h1 : ContDiffAt ℝ 1 (deriv φ) t := h.derivWithin (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have h_cont : ContinuousOn φ (Icc a b) := (hsmooth.mono hIcc).continuousOn
  have h_deriv_cont : ContinuousOn (fun t ↦ deriv φ t) (Icc a b) :=
    (hsmooth.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hIcc
  have h_deriv2_cont : ContinuousOn (fun t ↦ deriv (deriv φ) t) (Icc a b) := by
    have h1 : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hsmooth).2.2
    exact (h1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hIcc
  have hφC1 : ContDiffOn ℝ 1 φ (Icc a b) := (hsmooth.mono hIcc).of_le (by norm_num)
  have hid := integral_power_phase_ibp σ φ a b hab ha h_phi_ne h_diff h_diff2 h_cont h_deriv_cont
    h_deriv2_cont
  -- the first remainder
  set h1 : ℝ → ℝ := fun t => t ^ (-σ - 1) / deriv φ t with hh1
  set g1 : ℝ → ℝ := fun t => h1 t / deriv φ t with hg1
  have hg1_abs : ∀ t ∈ Icc a b, |g1 t| = t ^ (1 - σ) / (c - ν * t) ^ 2 := by
    intro t ht
    have htp := hpos t ht
    have hgp := hgap t ht
    show |t ^ (-σ - 1) / deriv φ t / deriv φ t| = _
    rw [hd t ht]
    have e1 : ν - c / t = -((c - ν * t) / t) := by field_simp; ring
    rw [e1]
    have e2 : t ^ (-σ - 1) = t ^ (1 - σ) / t ^ 2 := by
      rw [show (-σ - 1 : ℝ) = (1 - σ) - 2 by ring, Real.rpow_sub htp, Real.rpow_two]
    rw [e2, abs_of_nonneg (by
      have : 0 < t ^ (1 - σ) := Real.rpow_pos_of_pos htp _
      field_simp
      positivity)]
    field_simp
  have hg1_mono : MonotoneOn (fun t ↦ |g1 t|) (Icc a b) := by
    intro u hu v hv huv
    simp only
    rw [hg1_abs u hu, hg1_abs v hv]
    apply div_le_div₀ (Real.rpow_nonneg (hpos v hv).le _)
      (Real.rpow_le_rpow (hpos u hu).le huv (by linarith)) (pow_pos (hgap v hv) 2)
    exact pow_le_pow_left₀ (hgap v hv).le (by nlinarith) 2
  have hg1_cont : ContinuousOn g1 (Icc a b) := by
    apply ContinuousOn.div _ h_deriv_cont h_phi_ne
    apply ContinuousOn.div _ h_deriv_cont h_phi_ne
    exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (hpos t ht).ne'
  have hR1 := monophase_inc hab φ hφC1 h_phi_ne h1 g1 (fun t => rfl) hg1_cont hg1_mono
  -- the second remainder
  set h2 : ℝ → ℝ := fun t => t ^ (-σ) * deriv (deriv φ) t / (deriv φ t) ^ 2 with hh2
  set g2 : ℝ → ℝ := fun t => h2 t / deriv φ t with hg2
  have hg2_abs : ∀ t ∈ Icc a b, |g2 t| = c * t ^ (1 - σ) / (c - ν * t) ^ 3 := by
    intro t ht
    have htp := hpos t ht
    have hgp := hgap t ht
    show |t ^ (-σ) * deriv (deriv φ) t / (deriv φ t) ^ 2 / deriv φ t| = _
    rw [hd t ht, hdd t ht]
    have e1 : ν - c / t = -((c - ν * t) / t) := by field_simp; ring
    rw [e1]
    have e2 : t ^ (-σ) = t ^ (1 - σ) / t := by
      rw [show (-σ : ℝ) = (1 - σ) - 1 by ring, Real.rpow_sub htp, Real.rpow_one]
    rw [e2]
    have : 0 < t ^ (1 - σ) := Real.rpow_pos_of_pos htp _
    have e3 : t ^ (1 - σ) / t * (c / t ^ 2) / (-((c - ν * t) / t)) ^ 2 / (-((c - ν * t) / t))
        = -(c * t ^ (1 - σ) / (c - ν * t) ^ 3) := by
      field_simp
    rw [e3, abs_neg, abs_of_nonneg (by positivity)]
  have hg2_mono : MonotoneOn (fun t ↦ |g2 t|) (Icc a b) := by
    intro u hu v hv huv
    simp only
    rw [hg2_abs u hu, hg2_abs v hv]
    apply div_le_div₀ (by have := Real.rpow_nonneg (hpos v hv).le (1 - σ); positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hpos u hu).le huv (by linarith)) hc.le)
      (pow_pos (hgap v hv) 3)
    exact pow_le_pow_left₀ (hgap v hv).le (by nlinarith) 3
  have hg2_cont : ContinuousOn g2 (Icc a b) := by
    apply ContinuousOn.div _ h_deriv_cont h_phi_ne
    apply ContinuousOn.div _ (h_deriv_cont.pow 2) (fun t ht => pow_ne_zero 2 (h_phi_ne t ht))
    exact (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (hpos t ht).ne').mul h_deriv2_cont
  have hR2 := monophase_inc hab φ hφC1 h_phi_ne h2 g2 (fun t => rfl) hg2_cont hg2_mono
  -- the remainders as written in the identity
  set I1 := ∫ t in Icc a b, ((t ^ (-σ - 1) : ℝ) : ℂ) / (2 * π * I * (deriv φ t)) * ZetaAppendix.e (φ t) with hI1
  set I2 := ∫ t in Icc a b, ((t ^ (-σ) : ℝ) : ℂ) * (deriv (deriv φ) t) /
      (2 * π * I * (deriv φ t) ^ 2) * ZetaAppendix.e (φ t) with hI2
  have hI1' : I1 = (1 / (2 * π * I)) * ∫ t in Icc a b, (h1 t : ℂ) * ZetaAppendix.e (φ t) := by
    rw [hI1, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    simp only [hh1]; push_cast; field_simp
  have hI2' : I2 = (1 / (2 * π * I)) * ∫ t in Icc a b, (h2 t : ℂ) * ZetaAppendix.e (φ t) := by
    rw [hI2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    simp only [hh2]; push_cast; field_simp
  have hn : ‖(1 / (2 * π * I) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
  have hbpos : 0 < b ^ (-σ - 1) := Real.rpow_pos_of_pos (by linarith) _
  have hK : (0 : ℝ) < (b ^ (-σ - 1)) / (2 * π ^ 2) := by positivity
  refine ⟨(((b ^ (-σ - 1)) / (2 * π ^ 2) : ℝ) : ℂ)⁻¹ * (σ * I1 + I2), ?_, ?_⟩
  · rw [hid]
    have hK' : (((b ^ (-σ - 1)) / (2 * π ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hK.ne'
    push_cast at hK' ⊢
    rw [← mul_assoc, mul_inv_cancel₀ hK', one_mul]
    ring
  · have hb0 : 0 < b := by linarith
    have hgb : 0 < c / b - ν := by rw [sub_pos, lt_div_iff₀ hb0]; linarith
    have e1 : |g1 b| = b ^ (-σ - 1) / (c / b - ν) ^ 2 := by
      rw [hg1_abs b ⟨hab.le, le_rfl⟩]
      have e : c - ν * b = b * (c / b - ν) := by field_simp
      rw [e, mul_pow, show (1 - σ : ℝ) = (-σ - 1) + 2 by ring, Real.rpow_add hb0, Real.rpow_two]
      field_simp
    have e2 : |g2 b| = b ^ (-σ - 1) * (c / b) / (c / b - ν) ^ 3 := by
      rw [hg2_abs b ⟨hab.le, le_rfl⟩]
      have e : c - ν * b = b * (c / b - ν) := by field_simp
      rw [e, mul_pow, show (1 - σ : ℝ) = (-σ - 1) + 2 by ring, Real.rpow_add hb0, Real.rpow_two]
      field_simp
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hK.le]
    have hsum : ‖σ * I1 + I2‖ ≤ σ * (1 / (2 * π) * (|g1 b| / π)) + 1 / (2 * π) * (|g2 b| / π) := by
      calc ‖σ * I1 + I2‖ ≤ ‖(σ : ℂ) * I1‖ + ‖I2‖ := norm_add_le _ _
        _ = σ * ‖I1‖ + ‖I2‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0]
        _ ≤ _ := by
          gcongr
          · rw [hI1', norm_mul, hn]; gcongr
          · rw [hI2', norm_mul, hn]; gcongr
    rw [inv_mul_le_iff₀ hK]
    refine hsum.trans (le_of_eq ?_)
    rw [e1, e2]
    field_simp

#print axioms monophase_inc
#print axioms aachfour_left

/-! ## Unit amplitude: the first- and second-derivative bounds, and the amplitude by Abel's step -/

theorem norm_e (α : ℝ) : ‖ZetaAppendix.e α‖ = 1 := by
  rw [ZetaAppendix.e, Complex.norm_exp]; simp

theorem continuous_e : Continuous ZetaAppendix.e := by
  unfold ZetaAppendix.e; fun_prop

/-- **The first-derivative bound.** If `φ'` is monotone with `|φ'| ≥ m > 0` on `[p, q]`, then
`‖∫_p^q e(φ)‖ ≤ 1/(πm)`. -/
theorem fd_unit {p q m : ℝ} (hpq : p < q) (hm : 0 < m) (φ : ℝ → ℝ)
    (hφ : ContDiffOn ℝ 1 φ (Icc p q)) (hc' : ContinuousOn (deriv φ) (Icc p q))
    (hmono : MonotoneOn (deriv φ) (Icc p q)) (hlow : ∀ t ∈ Icc p q, m ≤ |deriv φ t|) :
    ‖∫ t in Icc p q, ZetaAppendix.e (φ t)‖ ≤ 1 / (π * m) := by
  have hne : ∀ t ∈ Icc p q, deriv φ t ≠ 0 := fun t ht h => by
    have := hlow t ht; rw [h, abs_zero] at this; linarith
  set g : ℝ → ℝ := fun t => 1 / deriv φ t with hgdef
  have hg : ∀ t, g t = (fun _ => (1 : ℝ)) t / deriv φ t := fun t => rfl
  have hgc : ContinuousOn g (Icc p q) := continuousOn_const.div hc' hne
  have hint : ∫ t in Icc p q, (((fun _ => (1 : ℝ)) t : ℝ) : ℂ) * ZetaAppendix.e (φ t)
      = ∫ t in Icc p q, ZetaAppendix.e (φ t) := by simp
  have hp : p ∈ Icc p q := ⟨le_rfl, hpq.le⟩
  have hq : q ∈ Icc p q := ⟨hpq.le, le_rfl⟩
  have hgm : ∀ t ∈ Icc p q, |g t| ≤ 1 / m := fun t ht => by
    simp only [hgdef, abs_div, abs_one]; exact one_div_le_one_div_of_le hm (hlow t ht)
  have hfin : ∀ t ∈ Icc p q, |g t| / π ≤ 1 / (π * m) := fun t ht => by
    calc |g t| / π ≤ (1 / m) / π := by gcongr; exact hgm t ht
      _ = 1 / (π * m) := by field_simp
  rcases lt_or_gt_of_ne (hne p hp) with hneg | hpos
  · have hallneg : ∀ t ∈ Icc p q, deriv φ t < 0 := by
      intro t ht
      by_contra hcon; push_neg at hcon
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc ht.1 (hc'.mono (Icc_subset_Icc le_rfl ht.2))
        ⟨hneg.le, hcon⟩
      exact hne r ⟨hr.1, hr.2.trans ht.2⟩ hr0
    have hmon : MonotoneOn (fun t => |g t|) (Icc p q) := by
      intro u hu v hv huv
      simp only [hgdef, abs_div, abs_one]
      rw [abs_of_neg (hallneg u hu), abs_of_neg (hallneg v hv)]
      apply one_div_le_one_div_of_le (neg_pos.mpr (hallneg v hv)); linarith [hmono hu hv huv]
    have h := monophase_inc hpq φ hφ hne (fun _ => 1) g hg hgc hmon
    rw [hint] at h
    exact h.trans (hfin q hq)
  · have hallpos : ∀ t ∈ Icc p q, 0 < deriv φ t := fun t ht => lt_of_lt_of_le hpos (hmono hp ht ht.1)
    have hanti : AntitoneOn (fun t => |g t|) (Icc p q) := by
      intro u hu v hv huv
      simp only [hgdef, abs_div, abs_one]
      rw [abs_of_pos (hallpos u hu), abs_of_pos (hallpos v hv)]
      exact one_div_le_one_div_of_le (hallpos u hu) (hmono hu hv huv)
    have h := lemma_aachmonophase hpq φ hφ hne (fun _ => 1) g hg hgc hanti
    rw [hint] at h
    exact h.trans (hfin p hp)

theorem integral_Icc_eq_interval' {a b : ℝ} (h : a ≤ b) (f : ℝ → ℂ) :
    ∫ t in Icc a b, f t = ∫ t in a..b, f t := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h]

/-- **The second-derivative bound.** If `φ'` grows at rate at least `λ > 0` on `[a, b]`, then
`‖∫_a^b e(φ)‖ ≤ 4/√λ`. -/
theorem vdc_unit {a b lam : ℝ} (hab : a < b) (hlam : 0 < lam) (φ : ℝ → ℝ)
    (hφ : ContDiffOn ℝ 1 φ (Icc a b)) (hc' : ContinuousOn (deriv φ) (Icc a b))
    (hgrow : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → lam * (t - s) ≤ deriv φ t - deriv φ s) :
    ‖∫ t in Icc a b, ZetaAppendix.e (φ t)‖ ≤ 4 / Real.sqrt lam := by
  have hmono : MonotoneOn (deriv φ) (Icc a b) := fun s hs t ht hst => by
    have := hgrow s hs t ht hst; nlinarith
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc'.abs
  have key : ∀ t ∈ Icc a b, lam * |t - t0| ≤ 2 * |deriv φ t| := by
    intro t ht
    have h1 : |deriv φ t0| ≤ |deriv φ t| := hmin ht
    have h2 : lam * |t - t0| ≤ |deriv φ t - deriv φ t0| := by
      rcases le_total t0 t with h | h
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith [hgrow t0 ht0 t ht h, mul_nonneg hlam.le (sub_nonneg.mpr h)])]
        exact hgrow t0 ht0 t ht h
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by nlinarith [hgrow t ht t0 ht0 h, mul_nonneg hlam.le (sub_nonneg.mpr h)])]
        linarith [hgrow t ht t0 ht0 h]
    have h3 := abs_sub (deriv φ t) (deriv φ t0)
    linarith
  set sq := Real.sqrt lam with hsq
  have hsq0 : 0 < sq := Real.sqrt_pos.mpr hlam
  set δ := 1 / sq with hδ
  have hδ0 : 0 < δ := by positivity
  have hlamδ : lam * δ = sq := by
    rw [hδ, hsq]; field_simp; rw [Real.sq_sqrt hlam.le]
  set p := max a (t0 - δ) with hp
  set q := min b (t0 + δ) with hq
  have hap : a ≤ p := le_max_left _ _
  have hpt : p ≤ t0 := max_le ht0.1 (by linarith)
  have htq : t0 ≤ q := le_min ht0.2 (by linarith)
  have hqb : q ≤ b := min_le_left _ _
  have hcont : ContinuousOn (fun t => ZetaAppendix.e (φ t)) (Icc a b) :=
    continuous_e.comp_continuousOn hφ.continuousOn
  have hII : ∀ u v, u ∈ Icc a b → v ∈ Icc a b →
      IntervalIntegrable (fun t => ZetaAppendix.e (φ t)) volume u v := fun u v hu hv =>
    (hcont.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hpI : p ∈ Icc a b := ⟨hap, hpt.trans ht0.2⟩
  have hqI : q ∈ Icc a b := ⟨ht0.1.trans htq, hqb⟩
  rw [integral_Icc_eq_interval' hab.le,
    ← intervalIntegral.integral_add_adjacent_intervals (hII a p ⟨le_rfl, hab.le⟩ hpI)
      (hII p b hpI ⟨hab.le, le_rfl⟩),
    ← intervalIntegral.integral_add_adjacent_intervals (hII p q hpI hqI) (hII q b hqI ⟨hab.le, le_rfl⟩)]
  have hm : 0 < sq / 2 := by positivity
  -- the left piece
  have hL : ‖∫ t in a..p, ZetaAppendix.e (φ t)‖ ≤ 2 / (π * sq) := by
    rcases eq_or_lt_of_le hap with h | h
    · rw [← h, intervalIntegral.integral_same, norm_zero]; positivity
    · have hpe : p = t0 - δ := by
        rcases le_total a (t0 - δ) with h' | h'
        · exact max_eq_right h'
        · rw [hp, max_eq_left h'] at h; exact absurd h (lt_irrefl _)
      have hsub : Icc a p ⊆ Icc a b := Icc_subset_Icc le_rfl (hpt.trans ht0.2)
      have hlow : ∀ t ∈ Icc a p, sq / 2 ≤ |deriv φ t| := by
        intro t ht
        have := key t (hsub ht)
        have hd : δ ≤ |t - t0| := by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2]
        nlinarith
      have := fd_unit h hm φ (hφ.mono hsub) (hc'.mono hsub) (hmono.mono hsub) hlow
      rw [integral_Icc_eq_interval' h.le] at this
      refine this.trans (le_of_eq ?_); field_simp
  -- the right piece
  have hR : ‖∫ t in q..b, ZetaAppendix.e (φ t)‖ ≤ 2 / (π * sq) := by
    rcases eq_or_lt_of_le hqb with h | h
    · rw [h, intervalIntegral.integral_same, norm_zero]; positivity
    · have hqe : q = t0 + δ := by
        rcases le_total b (t0 + δ) with h' | h'
        · rw [hq, min_eq_left h'] at h; exact absurd h (lt_irrefl _)
        · exact min_eq_right h'
      have hsub : Icc q b ⊆ Icc a b := Icc_subset_Icc (ht0.1.trans htq) le_rfl
      have hlow : ∀ t ∈ Icc q b, sq / 2 ≤ |deriv φ t| := by
        intro t ht
        have := key t (hsub ht)
        have hd : δ ≤ |t - t0| := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
        nlinarith
      have := fd_unit h hm φ (hφ.mono hsub) (hc'.mono hsub) (hmono.mono hsub) hlow
      rw [integral_Icc_eq_interval' h.le] at this
      refine this.trans (le_of_eq ?_); field_simp
  -- the middle piece
  have hM : ‖∫ t in p..q, ZetaAppendix.e (φ t)‖ ≤ 2 * δ := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (C := 1)
      (f := fun t => ZetaAppendix.e (φ t)) (fun t _ => (norm_e _).le)
    refine this.trans ?_
    rw [one_mul, abs_of_nonneg (by linarith)]
    have : q - p ≤ (t0 + δ) - (t0 - δ) := by
      have := min_le_right b (t0 + δ); have := le_max_right a (t0 - δ); linarith
    linarith
  calc ‖(∫ t in a..p, ZetaAppendix.e (φ t)) + ((∫ t in p..q, ZetaAppendix.e (φ t))
          + ∫ t in q..b, ZetaAppendix.e (φ t))‖
      ≤ ‖∫ t in a..p, ZetaAppendix.e (φ t)‖ + (‖∫ t in p..q, ZetaAppendix.e (φ t)‖
          + ‖∫ t in q..b, ZetaAppendix.e (φ t)‖) :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 2 / (π * sq) + (2 * δ + 2 / (π * sq)) := by gcongr
    _ ≤ 4 / sq := by
        have e : 2 / (π * sq) + (2 * δ + 2 / (π * sq)) = (4 / π + 2) / sq := by
          rw [hδ]; field_simp; ring
        rw [e]
        apply div_le_div_of_nonneg_right _ hsq0.le
        have : 4 / π ≤ 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
        linarith

/-- **Abel's step.** A decreasing nonnegative amplitude costs at most its value at the left end:
if every `‖∫_a^c f‖ ≤ S`, then `‖∫_a^b u f‖ ≤ u(a) S`. -/
theorem abel_bound {a b S : ℝ} (hab : a < b) {u u' : ℝ → ℝ} (f : ℝ → ℂ)
    (hu : ContinuousOn u (Icc a b)) (hud : ∀ x ∈ Ioo a b, HasDerivAt u (u' x) x)
    (hu'c : ContinuousOn u' (Icc a b)) (hu'n : ∀ x ∈ Ioo a b, u' x ≤ 0) (hub : 0 ≤ u b)
    (hf : ContinuousOn f (Icc a b)) (hS : ∀ c ∈ Icc a b, ‖∫ t in a..c, f t‖ ≤ S) :
    ‖∫ t in a..b, (u t : ℂ) * f t‖ ≤ u a * S := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS a ⟨le_rfl, hab.le⟩)
  set F : ℝ → ℂ := fun c => ∫ t in a..c, f t with hFdef
  have huI : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hfI : IntegrableOn f (uIcc a b) := by rw [huI]; exact hf.integrableOn_Icc
  have hFc : ContinuousOn F (uIcc a b) := intervalIntegral.continuousOn_primitive_interval hfI
  have hFd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x := by
    intro x hx
    have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hf.mono (uIcc_subset_Icc ⟨le_rfl, hab.le⟩ hxI)).intervalIntegrable
    · exact (hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    · exact hf.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have hmm : min a b = a := min_eq_left hab.le
  have hMM : max a b = b := max_eq_right hab.le
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := fun t => (u t : ℂ)) (v := F) (u' := fun t => (u' t : ℂ)) (v' := f)
    (by rw [huI]; exact continuous_ofReal.comp_continuousOn hu) hFc
    (fun x hx => by rw [hmm, hMM] at hx; exact (hud x hx).ofReal_comp.hasDerivWithinAt)
    (fun x hx => by rw [hmm, hMM] at hx; exact (hFd x hx).hasDerivWithinAt)
    ((continuous_ofReal.comp_continuousOn hu'c).intervalIntegrable_of_Icc hab.le)
    (hf.intervalIntegrable_of_Icc hab.le)
  have hFa : F a = 0 := intervalIntegral.integral_same
  rw [hibp, hFa, mul_zero, sub_zero]
  have hint : ∫ t in a..b, -u' t = u a - u b := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hu hud
      (hu'c.intervalIntegrable_of_Icc hab.le)]
    ring
  have hrest : ‖∫ t in a..b, (u' t : ℂ) * F t‖ ≤ (u a - u b) * S := by
    calc ‖∫ t in a..b, (u' t : ℂ) * F t‖ ≤ ∫ t in a..b, ‖(u' t : ℂ) * F t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab.le
      _ ≤ ∫ t in a..b, -u' t * S := by
          apply intervalIntegral.integral_mono_on_of_le_Ioo hab.le
          · exact ((continuous_ofReal.comp_continuousOn hu'c).mul (hFc.mono (by rw [huI]))).norm
              |>.intervalIntegrable_of_Icc hab.le
          · exact ((hu'c.neg).mul continuousOn_const).intervalIntegrable_of_Icc hab.le
          · intro x hx
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonpos (hu'n x hx)]
            exact mul_le_mul_of_nonneg_left (hS x (Ioo_subset_Icc_self hx)) (by linarith [hu'n x hx])
      _ = (u a - u b) * S := by rw [intervalIntegral.integral_mul_const, hint]
  calc ‖(u b : ℂ) * F b - ∫ t in a..b, (u' t : ℂ) * F t‖
      ≤ ‖(u b : ℂ) * F b‖ + ‖∫ t in a..b, (u' t : ℂ) * F t‖ := norm_sub_le _ _
    _ ≤ u b * S + (u a - u b) * S := by
        gcongr
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hub]
        exact mul_le_mul_of_nonneg_left (hS b ⟨hab.le, le_rfl⟩) hub
    _ = u a * S := by ring

#print axioms fd_unit
#print axioms vdc_unit
#print axioms abel_bound

/-! ## The sign with no stationary point, on any interval -/

/-- **The negative frequency.** For `k ≥ 0`, `c > 0`, `0 ≤ σ < 1` and `0 < a < b`, with phase `−kt − c log t`
(never stationary), `‖∫_a^b t^(−σ) e(φ)‖ ≤ (2 + (1+σ)/(1−σ)) · b^(1−σ) / (2πc)`. -/
theorem neg_freq_bound (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ‖∫ t in Icc a b, ((t ^ (-σ) : ℝ) : ℂ) * ZetaAppendix.e ((-k) * t - c * Real.log t)‖
      ≤ (2 + (1 + σ) / (1 - σ)) * b ^ (1 - σ) / (2 * π * c) := by
  set φ : ℝ → ℝ := fun t ↦ (-k) * t - c * Real.log t with hφdef
  have hpos : ∀ t ∈ Icc a b, 0 < t := fun t ht => lt_of_lt_of_le ha ht.1
  have hd : ∀ t ∈ Icc a b, deriv φ t = -k - c / t := fun t ht => deriv_phase (-k) c (hpos t ht)
  have hdd : ∀ t ∈ Icc a b, deriv (deriv φ) t = c / t ^ 2 := fun t ht => deriv_deriv_phase (-k) c (hpos t ht)
  have habs : ∀ t ∈ Icc a b, c / t ≤ |deriv φ t| := by
    intro t ht; rw [hd t ht, abs_of_neg (by have h1 := hpos t ht; have h2 : 0 < c / t := div_pos hc h1; linarith)]
    linarith
  have h_phi_ne : ∀ t ∈ Icc a b, deriv φ t ≠ 0 := fun t ht h => by
    have := habs t ht; rw [h, abs_zero] at this; have : 0 < c / t := div_pos hc (hpos t ht); linarith
  have hsmooth : ContDiffOn ℝ 2 φ (Ioi 0) := by
    apply ContDiffOn.sub
    · fun_prop
    · exact contDiffOn_const.mul (contDiffOn_log.mono fun x hx => ne_of_gt hx)
  have hIcc : Icc a b ⊆ Ioi 0 := fun t ht => hpos t ht
  have h_diff : ∀ t ∈ Icc a b, DifferentiableAt ℝ φ t :=
    fun t ht => (hsmooth.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds (hpos t ht))
  have h_diff2 : ∀ t ∈ Icc a b, DifferentiableAt ℝ (deriv φ) t := by
    intro t ht
    have h := hsmooth.contDiffAt (Ioi_mem_nhds (hpos t ht))
    have h1 : ContDiffAt ℝ 1 (deriv φ) t := h.derivWithin (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have h_cont : ContinuousOn φ (Icc a b) := (hsmooth.mono hIcc).continuousOn
  have h_deriv_cont : ContinuousOn (fun t ↦ deriv φ t) (Icc a b) :=
    (hsmooth.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hIcc
  have h_deriv2_cont : ContinuousOn (fun t ↦ deriv (deriv φ) t) (Icc a b) := by
    have h1 : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hsmooth).2.2
    exact (h1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hIcc
  have hid := integral_power_phase_ibp σ φ a b hab ha h_phi_ne h_diff h_diff2 h_cont h_deriv_cont
    h_deriv2_cont
  simp only at hid
  rw [hid]
  have h2π : 0 < 2 * π := by positivity
  have h1σ : 0 < 1 - σ := by linarith
  have nb : ∀ (r α d : ℝ), ‖((r : ℝ) : ℂ) * ZetaAppendix.e α / (2 * π * I * (d : ℂ))‖ = |r| / (2 * π * |d|) := by
    intro r α d
    simp only [norm_div, norm_mul, norm_e, norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
      mul_one, abs_of_pos Real.pi_pos]
  have nb2 : ∀ (r α d d2 : ℝ), ‖((r : ℝ) : ℂ) * (d2 : ℂ) / (2 * π * I * (d : ℂ) ^ 2) * ZetaAppendix.e α‖
      = |r| * |d2| / (2 * π * |d| ^ 2) := by
    intro r α d d2
    simp only [norm_div, norm_mul, norm_e, norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
      mul_one, abs_of_pos Real.pi_pos, norm_pow]
  have nb1 : ∀ (r α d : ℝ), ‖((r : ℝ) : ℂ) / (2 * π * I * (d : ℂ)) * ZetaAppendix.e α‖ = |r| / (2 * π * |d|) := by
    intro r α d
    simp only [norm_div, norm_mul, norm_e, norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
      mul_one, abs_of_pos Real.pi_pos]
  -- the boundary terms
  have hΦ : ∀ y ∈ Icc a b, ‖((y ^ (-σ) : ℝ) : ℂ) * ZetaAppendix.e (φ y) / (2 * π * I * (deriv φ y))‖
      ≤ y ^ (1 - σ) / (2 * π * c) := by
    intro y hy
    have hy0 := hpos y hy
    rw [nb, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    have hl := habs y hy
    have hcy : 0 < c / y := div_pos hc hy0
    have hdp : 0 < |deriv φ y| := lt_of_lt_of_le hcy hl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : y ^ (1 - σ) = y ^ (-σ) * y := by
      rw [show (1 - σ : ℝ) = -σ + 1 by ring, Real.rpow_add hy0, Real.rpow_one]
    rw [e]
    have hyσ : 0 < y ^ (-σ) := Real.rpow_pos_of_pos hy0 _
    calc y ^ (-σ) * (2 * π * c) = y ^ (-σ) * y * (2 * π * (c / y)) := by field_simp
      _ ≤ y ^ (-σ) * y * (2 * π * |deriv φ y|) := by gcongr
  -- the two remainder integrands are at most `t^(−σ)/(2πc)`
  have hint : ∫ t in a..b, t ^ (-σ) / (2 * π * c) = (b ^ (1 - σ) - a ^ (1 - σ)) / ((1 - σ) * (2 * π * c)) := by
    rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith))]
    rw [show -σ + 1 = 1 - σ by ring]; field_simp
  have hgi : IntervalIntegrable (fun t : ℝ => t ^ (-σ) / (2 * π * c)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab.le
    exact (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (hpos t ht).ne').div_const _
  have hR1 : ‖∫ t in Icc a b, ((t ^ (-σ - 1) : ℝ) : ℂ) / (2 * π * I * (deriv φ t)) * ZetaAppendix.e (φ t)‖
      ≤ (b ^ (1 - σ) - a ^ (1 - σ)) / ((1 - σ) * (2 * π * c)) := by
    rw [← hint, integral_Icc_eq_interval' hab.le]
    apply intervalIntegral.norm_integral_le_of_norm_le hab.le _ hgi
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
    have ht0 := hpos t ht'
    rw [nb1, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have hl := habs t ht'
    have hct : 0 < c / t := by positivity
    have e : t ^ (-σ - 1) = t ^ (-σ) / t := by
      rw [Real.rpow_sub ht0, Real.rpow_one]
    have hdp : 0 < |deriv φ t| := lt_of_lt_of_le hct hl
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have htσ : 0 < t ^ (-σ) := Real.rpow_pos_of_pos ht0 _
    calc t ^ (-σ) / t * (2 * π * c) = t ^ (-σ) * (2 * π * (c / t)) := by field_simp
      _ ≤ t ^ (-σ) * (2 * π * |deriv φ t|) := by gcongr
  have hR2 : ‖∫ t in Icc a b, ((t ^ (-σ) : ℝ) : ℂ) * (deriv (deriv φ) t) / (2 * π * I * (deriv φ t) ^ 2)
      * ZetaAppendix.e (φ t)‖ ≤ (b ^ (1 - σ) - a ^ (1 - σ)) / ((1 - σ) * (2 * π * c)) := by
    rw [← hint, integral_Icc_eq_interval' hab.le]
    apply intervalIntegral.norm_integral_le_of_norm_le hab.le _ hgi
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
    have ht0 := hpos t ht'
    rw [nb2, abs_of_pos (Real.rpow_pos_of_pos ht0 _), hdd t ht', abs_of_pos (by positivity)]
    have hl := habs t ht'
    have hct : 0 < c / t := by positivity
    have hsq : (c / t) ^ 2 ≤ |deriv φ t| ^ 2 := pow_le_pow_left₀ hct.le hl 2
    have htσ : 0 < t ^ (-σ) := Real.rpow_pos_of_pos ht0 _
    have hdp : 0 < |deriv φ t| := lt_of_lt_of_le hct hl
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc t ^ (-σ) * (c / t ^ 2) * (2 * π * c) = t ^ (-σ) * (2 * π * (c / t) ^ 2) := by field_simp
      _ ≤ t ^ (-σ) * (2 * π * |deriv φ t| ^ 2) := by gcongr
  have hab' : a ^ (1 - σ) ≤ b ^ (1 - σ) := Real.rpow_le_rpow ha.le hab.le (by linarith)
  have ha0 : 0 ≤ a ^ (1 - σ) := Real.rpow_nonneg ha.le _
  have key : ∀ (X1 X2 X3 X4 : ℂ) (B1 B2 B3 B4 : ℝ), ‖X1‖ ≤ B1 → ‖X2‖ ≤ B2 → ‖X3‖ ≤ B3 → ‖X4‖ ≤ B4 →
      ‖X1 - X2 + (σ : ℂ) * X3 + X4‖ ≤ B1 + B2 + σ * B3 + B4 := by
    intro X1 X2 X3 X4 B1 B2 B3 B4 h1 h2 h3 h4
    calc ‖X1 - X2 + (σ : ℂ) * X3 + X4‖ ≤ ‖X1‖ + ‖X2‖ + σ * ‖X3‖ + ‖X4‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ0]
          gcongr
          exact norm_sub_le _ _
      _ ≤ B1 + B2 + σ * B3 + B4 := by gcongr
  refine (key _ _ _ _ _ _ _ _ (hΦ b ⟨hab.le, le_rfl⟩) (hΦ a ⟨le_rfl, hab.le⟩) hR1 hR2).trans ?_
  have hP : 0 < 2 * π * c := by positivity
  have hQ : 0 < (1 - σ) * (2 * π * c) := by positivity
  have h1σ' : (1 - σ) ≠ 0 := h1σ.ne'
  have hb0 : 0 ≤ b ^ (1 - σ) := Real.rpow_nonneg (by linarith) _
  have e1 : b ^ (1 - σ) / (2 * π * c) + a ^ (1 - σ) / (2 * π * c)
      + σ * ((b ^ (1 - σ) - a ^ (1 - σ)) / ((1 - σ) * (2 * π * c)))
      + (b ^ (1 - σ) - a ^ (1 - σ)) / ((1 - σ) * (2 * π * c))
      = (2 * b ^ (1 - σ) - 2 * σ * a ^ (1 - σ)) / ((1 - σ) * (2 * π * c)) := by
    field_simp; ring
  have e2 : (2 + (1 + σ) / (1 - σ)) * b ^ (1 - σ) / (2 * π * c)
      = ((3 - σ) * b ^ (1 - σ)) / ((1 - σ) * (2 * π * c)) := by
    field_simp; ring
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ hQ.le
  nlinarith [mul_nonneg hσ0 ha0]

#print axioms neg_freq_bound

end

end RSOsc
