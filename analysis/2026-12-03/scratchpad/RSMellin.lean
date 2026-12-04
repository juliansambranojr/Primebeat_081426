import Mathlib
import Stage3.BandPolar

/-!
RSMellin — the Gamma integral at a complex rate, the step where the Riemann–Siegel mirror sum is born.

`∫_0^∞ t^(a−1) e^(−r t) dt = r^(−a) Γ(a)` for `Re a > 0` and every `r` with `Re r > 0`. Mathlib has it for real
`r > 0` (`Complex.integral_cpow_mul_exp_neg_mul_Ioi`). Both sides are analytic in `r` on the right half-plane, so
they agree there.
-/

namespace RSMellin

open Complex MeasureTheory Set Filter Topology

noncomputable section

/-- The integrand `t^(a−1) e^(−r t)`. -/
def kern (a r : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (a - 1) * exp (-(r * t))

/-- The Gamma integral at rate `r`. -/
def lap (a r : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), kern a r t

theorem norm_kern (a r : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖kern a r t‖ = t ^ (a.re - 1) * Real.exp (-(r.re * t)) := by
  unfold kern
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  simp [Complex.mul_re]

theorem continuousOn_kern (a r : ℂ) : ContinuousOn (kern a r) (Ioi 0) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  unfold kern
  apply ContinuousAt.mul
  · exact (continuousAt_cpow_const (Or.inl (by simpa using ht))).comp continuous_ofReal.continuousAt
  · fun_prop

theorem integrableOn_kern {a r : ℂ} (ha : 0 < a.re) (hr : 0 < r.re) :
    IntegrableOn (kern a r) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := a.re - 1) (p := 1) (b := r.re)
    (by linarith) le_rfl hr
  refine Integrable.mono' h ((continuousOn_kern a r).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_kern a r ht, Real.rpow_one, neg_mul]

/-- The derivative of the integrand in the rate. -/
theorem hasDerivAt_kern (a r : ℂ) (t : ℝ) :
    HasDerivAt (fun r => kern a r t) ((t : ℂ) ^ (a - 1) * (exp (-(r * t)) * -(1 * t))) r := by
  unfold kern
  exact (((hasDerivAt_id r).mul_const (t : ℂ)).neg.cexp).const_mul _

theorem differentiableAt_lap {a r₀ : ℂ} (ha : 0 < a.re) (hr₀ : 0 < r₀.re) :
    DifferentiableAt ℂ (lap a) r₀ := by
  set ε := r₀.re / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hball : Metric.ball r₀ ε ∈ 𝓝 r₀ := Metric.ball_mem_nhds r₀ hε0
  have hre : ∀ r ∈ Metric.ball r₀ ε, ε < r.re := by
    intro r hr
    have h1 : |r.re - r₀.re| < ε := by
      have := Complex.abs_re_le_norm (r - r₀)
      rw [Metric.mem_ball, dist_eq_norm] at hr
      rw [← Complex.sub_re]
      linarith
    rw [abs_lt] at h1
    linarith
  set bound : ℝ → ℝ := fun t => t ^ a.re * Real.exp (-ε * t) with hbound
  have hbi : IntegrableOn bound (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := a.re) (p := 1) (b := ε) (by linarith) le_rfl hε0
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [hbound, Real.rpow_one]
  have hF'meas : AEStronglyMeasurable
      (fun t : ℝ => (t : ℂ) ^ (a - 1) * (exp (-(r₀ * t)) * -(1 * t))) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact (continuousAt_cpow_const (Or.inl (by simpa using ht))).comp continuous_ofReal.continuousAt
    · fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun r t => kern a r t) (x₀ := r₀)
    (F' := fun r t => (t : ℂ) ^ (a - 1) * (exp (-(r * t)) * -(1 * t))) (bound := bound) hball
    (Eventually.of_forall fun r => (continuousOn_kern a r).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_kern ha hr₀) hF'meas ?_ hbi ?_
  · exact h.2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht r hr
    have ht' : (0 : ℝ) < t := ht
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht', Complex.norm_exp, norm_neg, one_mul,
      Complex.norm_real, Real.norm_of_nonneg ht'.le]
    have e1 : (a - 1).re = a.re - 1 := by simp
    have e2 : (-(r * (t : ℂ))).re = -(r.re * t) := by simp [Complex.mul_re]
    rw [e1, e2]
    have hexp : Real.exp (-(r.re * t)) ≤ Real.exp (-ε * t) := by
      apply Real.exp_le_exp.mpr
      have := hre r hr
      nlinarith
    have hpow : t ^ (a.re - 1) * t = t ^ a.re := by
      rw [Real.rpow_sub_one ht'.ne']
      field_simp
    calc t ^ (a.re - 1) * (Real.exp (-(r.re * t)) * t)
        = t ^ (a.re - 1) * t * Real.exp (-(r.re * t)) := by ring
      _ = t ^ a.re * Real.exp (-(r.re * t)) := by rw [hpow]
      _ ≤ t ^ a.re * Real.exp (-ε * t) :=
          mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ht'.le _)
  · exact Eventually.of_forall fun t r _ => hasDerivAt_kern a r t

/-- **The Gamma integral at a complex rate.** -/
theorem lap_eq {a r : ℂ} (ha : 0 < a.re) (hr : 0 < r.re) : lap a r = r ^ (-a) * Gamma a := by
  set U : Set ℂ := {r | 0 < r.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hslit : ∀ r ∈ U, r ∈ slitPlane := fun r hr => Or.inl hr
  have hf : AnalyticOnNhd ℂ (lap a) U :=
    DifferentiableOn.analyticOnNhd (fun r hr => (differentiableAt_lap ha hr).differentiableWithinAt) hUo
  have hg : AnalyticOnNhd ℂ (fun r => r ^ (-a) * Gamma a) U := by
    refine DifferentiableOn.analyticOnNhd (fun r hr => ?_) hUo
    exact ((differentiableAt_id.cpow (differentiableAt_const _) (hslit r hr)).mul_const _).differentiableWithinAt
  have hreal : ∀ x : ℝ, 0 < x → lap a x = (x : ℂ) ^ (-a) * Gamma a := by
    intro x hx
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hx
    unfold lap kern
    rw [h, cpow_neg, one_div,
      inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm)]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), lap a z = z ^ (-a) * Gamma a := by
    have hT : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h0 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        have h1 := (continuous_ofReal.tendsto (1 : ℝ)).comp h0
        rw [ofReal_one] at h1
        exact h1
      · refine Eventually.of_forall fun n => ?_
        intro h
        have h2 : (1 + 1 / ((n : ℝ) + 1) : ℝ) = 1 := by
          exact_mod_cast (show ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 1 from h)
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact hT.frequently (Frequently.of_forall fun n => hreal _ (by positivity))
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hUc (show (1 : ℂ) ∈ U by simp [hU]) hfreq hr

/-- The tail integrand `t^(a−2) e^(−r t)`, integrable on `(A, ∞)` when `Re a < 1` and `Re r ≥ 0`. -/
theorem integrableOn_tail {a r : ℂ} (ha1 : a.re < 1) (hr : 0 ≤ r.re) {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (a - 1 - 1) * exp (-(r * t))) (Ioi A) := by
  have h := integrableOn_Ioi_rpow_of_lt (a := a.re - 1 - 1) (by linarith) hA
  refine Integrable.mono' h ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have ht' : (0 : ℝ) < t := lt_trans hA ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul
    · exact (continuousAt_cpow_const (Or.inl (by simpa using ht'))).comp continuous_ofReal.continuousAt
    · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := lt_trans hA ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', Complex.norm_exp]
    have e1 : (a - 1 - 1).re = a.re - 1 - 1 := by simp
    have e2 : (-(r * (t : ℂ))).re = -(r.re * t) := by simp [Complex.mul_re]
    rw [e1, e2]
    have : Real.exp (-(r.re * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc t ^ (a.re - 1 - 1) * Real.exp (-(r.re * t)) ≤ t ^ (a.re - 1 - 1) * 1 :=
          mul_le_mul_of_nonneg_left this (Real.rpow_nonneg ht'.le _)
      _ = t ^ (a.re - 1 - 1) := mul_one _

/-- **Integration by parts on the tail.** -/
theorem tail_ibp {a r : ℂ} (ha : 0 < a.re) (ha1 : a.re < 1) (hr : 0 < r.re) {A : ℝ} (hA : 0 < A) :
    ∫ t in Ioi A, kern a r t = (A : ℂ) ^ (a - 1) * exp (-(r * A)) / r
      + (a - 1) / r * ∫ t in Ioi A, (t : ℂ) ^ (a - 1 - 1) * exp (-(r * t)) := by
  have hr0 : r ≠ 0 := fun h => by rw [h, zero_re] at hr; exact lt_irrefl _ hr
  set u : ℝ → ℂ := fun t => (t : ℂ) ^ (a - 1) with hu
  set u' : ℝ → ℂ := fun t => (a - 1) * (t : ℂ) ^ (a - 1 - 1) with hu'
  set v : ℝ → ℂ := fun t => -exp (-(r * t)) / r with hv
  set v' : ℝ → ℂ := fun t => exp (-(r * t)) with hv'
  have hud : ∀ x ∈ Ioi A, HasDerivAt u (u' x) x := by
    intro x hx
    have hx' : (0 : ℝ) < x := lt_trans hA hx
    exact (hasStrictDerivAt_cpow_const (c := a - 1) (Or.inl (by simpa using hx'))).hasDerivAt.comp_ofReal
  have hvd : ∀ x ∈ Ioi A, HasDerivAt v (v' x) x := by
    intro x _
    have h0 : HasDerivAt (fun z : ℂ => -(r * z)) (-r) (x : ℂ) := by
      simpa [neg_mul] using (hasDerivAt_id (x : ℂ)).const_mul (-r)
    have h1 : HasDerivAt (fun z : ℂ => -exp (-(r * z)) / r) (-(exp (-(r * x)) * -r) / r) (x : ℂ) :=
      (h0.cexp.neg).div_const r
    exact (h1.congr_deriv (show _ = exp (-(r * (x : ℂ))) by field_simp)).comp_ofReal
  have huv' : IntegrableOn (u * v') (Ioi A) :=
    (integrableOn_kern ha hr).mono_set (Ioi_subset_Ioi hA.le)
  have hu'v : IntegrableOn (u' * v) (Ioi A) := by
    refine IntegrableOn.congr_fun
      (f := fun t : ℝ => -(a - 1) / r * ((t : ℂ) ^ (a - 1 - 1) * exp (-(r * t))))
      ((integrableOn_tail ha1 hr.le hA).const_mul _) (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply, hu', hv]
    ring
  have hcont : ContinuousAt (u * v) A := by
    apply ContinuousAt.mul
    · exact (continuousAt_cpow_const (Or.inl (by simpa using hA))).comp continuous_ofReal.continuousAt
    · simp only [hv]; fun_prop
  have hzero : Tendsto (u * v) (𝓝[>] A) (𝓝 ((u * v) A)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (u * v) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => t ^ (-(1 - a.re)) / ‖r‖) atTop (𝓝 (0 / ‖r‖)) :=
      (tendsto_rpow_neg_atTop (by linarith)).div_const _
    rw [zero_div] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Pi.mul_apply, hu, hv]
    rw [norm_mul, norm_div, norm_neg, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
    have e1 : (a - 1).re = -(1 - a.re) := by simp
    have e2 : (-(r * (t : ℂ))).re = -(r.re * t) := by simp [Complex.mul_re]
    rw [e1, e2]
    have h1 : Real.exp (-(r.re * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ h2.le
    calc t ^ (-(1 - a.re)) * Real.exp (-(r.re * t)) ≤ t ^ (-(1 - a.re)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le _)
      _ = t ^ (-(1 - a.re)) := mul_one _
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hud hvd huv' hu'v hzero hinf
  have hl : ∫ t in Ioi A, kern a r t = ∫ x in Ioi A, u x * v' x := rfl
  rw [hl, h]
  have hr2 : ∫ x in Ioi A, u' x * v x
      = -((a - 1) / r) * ∫ t in Ioi A, (t : ℂ) ^ (a - 1 - 1) * exp (-(r * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [hu', hv]
    ring
  rw [hr2]
  simp only [Pi.mul_apply, hu, hv]
  ring

/-- **The Gamma integral, cut at `A`, at a complex rate.** -/
theorem cut_eq {a r : ℂ} (ha : 0 < a.re) (ha1 : a.re < 1) (hr : 0 < r.re) {A : ℝ} (hA : 0 < A) :
    ∫ t in (0 : ℝ)..A, kern a r t = r ^ (-a) * Gamma a
      - ((A : ℂ) ^ (a - 1) * exp (-(r * A)) / r
        + (a - 1) / r * ∫ t in Ioi A, (t : ℂ) ^ (a - 1 - 1) * exp (-(r * t))) := by
  rw [← tail_ibp ha ha1 hr hA, ← lap_eq ha hr, eq_sub_iff_add_eq, intervalIntegral.integral_of_le hA.le]
  unfold lap
  rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    ((integrableOn_kern ha hr).mono_set Ioc_subset_Ioi_self)
    ((integrableOn_kern ha hr).mono_set (Ioi_subset_Ioi hA.le)), Ioc_union_Ioi_eq_Ioi hA.le]

#print axioms lap_eq
#print axioms cut_eq

theorem norm_tail_le {a r : ℂ} (hr : 0 ≤ r.re) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (a - 1 - 1) * exp (-(r * t))‖ ≤ t ^ (a.re - 1 - 1) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  have e1 : (a - 1 - 1).re = a.re - 1 - 1 := by simp
  have e2 : (-(r * (t : ℂ))).re = -(r.re * t) := by simp [Complex.mul_re]
  rw [e1, e2]
  have : Real.exp (-(r.re * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc t ^ (a.re - 1 - 1) * Real.exp (-(r.re * t)) ≤ t ^ (a.re - 1 - 1) * 1 :=
        mul_le_mul_of_nonneg_left this (Real.rpow_nonneg ht.le _)
    _ = t ^ (a.re - 1 - 1) := mul_one _

theorem norm_kern_le {a r : ℂ} (hr : 0 ≤ r.re) {t : ℝ} (ht : 0 < t) :
    ‖kern a r t‖ ≤ t ^ (a.re - 1) := by
  rw [norm_kern a r ht]
  have : Real.exp (-(r.re * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc t ^ (a.re - 1) * Real.exp (-(r.re * t)) ≤ t ^ (a.re - 1) * 1 :=
        mul_le_mul_of_nonneg_left this (Real.rpow_nonneg ht.le _)
    _ = t ^ (a.re - 1) := mul_one _

/-- **The oscillating integral, cut at `A`.** For `0 < Re a < 1`, real `κ ≠ 0` and `A > 0`,
`∫_0^A t^(a−1) e^(−iκt) dt = (iκ)^(−a) Γ(a) − A^(a−1) e^(−iκA)/(iκ) − ((a−1)/(iκ)) ∫_A^∞ t^(a−2) e^(−iκt) dt`,
every integral absolutely convergent. -/
theorem cut_imag {a : ℂ} (ha : 0 < a.re) (ha1 : a.re < 1) {κ : ℝ} (hκ : κ ≠ 0) {A : ℝ} (hA : 0 < A) :
    ∫ t in (0 : ℝ)..A, kern a (κ * I) t = (κ * I) ^ (-a) * Gamma a
      - ((A : ℂ) ^ (a - 1) * exp (-(κ * I * A)) / (κ * I)
        + (a - 1) / (κ * I) * ∫ t in Ioi A, (t : ℂ) ^ (a - 1 - 1) * exp (-(κ * I * t))) := by
  set R : ℝ → ℂ := fun ε => (ε : ℂ) + κ * I with hRdef
  have hκI : (κ : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hκ) I_ne_zero
  have hR : Tendsto R (𝓝[>] 0) (𝓝 (κ * I)) := by
    have hc : Continuous R := by rw [hRdef]; fun_prop
    have h0 : R 0 = κ * I := by simp [hRdef]
    rw [← h0]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hRre : ∀ ε : ℝ, (R ε).re = ε := fun ε => by simp [hRdef]
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ t in (0 : ℝ)..A, kern a (R ε) t = (R ε) ^ (-a) * Gamma a
      - ((A : ℂ) ^ (a - 1) * exp (-(R ε * A)) / R ε
        + (a - 1) / R ε * ∫ t in Ioi A, (t : ℂ) ^ (a - 1 - 1) * exp (-(R ε * t))) :=
    eventually_nhdsWithin_of_forall fun ε hε => cut_eq ha ha1 (by rw [hRre]; exact hε) hA
  -- the cut integral converges
  have hL1 : Tendsto (fun ε => ∫ t in (0 : ℝ)..A, kern a (R ε) t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..A, kern a (κ * I) t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => t ^ (a.re - 1))
    · refine Eventually.of_forall fun ε => ?_
      rw [uIoc_of_le hA.le]
      exact ((continuousOn_kern a _).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    · refine eventually_nhdsWithin_of_forall fun ε hε => ?_
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hA.le] at ht
      exact norm_kern_le (by rw [hRre]; exact le_of_lt hε) ht.1
    · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    · refine Eventually.of_forall fun t _ => ?_
      have hc : Continuous (fun r => kern a r t) := by unfold kern; fun_prop
      exact (hc.tendsto _).comp hR
  -- the tail converges
  have hL2 : Tendsto (fun ε => ∫ t in Ioi A, (t : ℂ) ^ (a - 1 - 1) * exp (-(R ε * t))) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi A, (t : ℂ) ^ (a - 1 - 1) * exp (-(κ * I * t)))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => t ^ (a.re - 1 - 1))
    · refine eventually_nhdsWithin_of_forall fun ε hε => ?_
      exact (integrableOn_tail ha1 (by rw [hRre]; exact le_of_lt hε) hA).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun ε hε => ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_tail_le (by rw [hRre]; exact le_of_lt hε) (lt_trans hA ht)
    · exact integrableOn_Ioi_rpow_of_lt (by linarith) hA
    · refine Eventually.of_forall fun t => ?_
      have hc : Continuous (fun r : ℂ => (t : ℂ) ^ (a - 1 - 1) * exp (-(r * t))) := by fun_prop
      exact (hc.tendsto _).comp hR
  -- the right side converges
  have hpow : Tendsto (fun ε => R ε ^ (-a)) (𝓝[>] 0) (𝓝 ((κ * I) ^ (-a))) :=
    (continuousAt_cpow_const (Or.inr (by simp [hκ]))).tendsto.comp hR
  have hb : Tendsto (fun ε => (A : ℂ) ^ (a - 1) * exp (-(R ε * A)) / R ε) (𝓝[>] 0)
      (𝓝 ((A : ℂ) ^ (a - 1) * exp (-(κ * I * A)) / (κ * I))) := by
    have hc : Continuous (fun r : ℂ => (A : ℂ) ^ (a - 1) * exp (-(r * A))) := by fun_prop
    exact ((hc.tendsto _).comp hR).div hR hκI
  have hRHS := (hpow.mul_const (Gamma a)).sub (hb.add (((tendsto_const_nhds (x := a - 1)).div hR hκI).mul hL2))
  have hRHS' : Tendsto (fun ε => ∫ t in (0 : ℝ)..A, kern a (R ε) t) (𝓝[>] 0)
      (𝓝 ((κ * I) ^ (-a) * Gamma a
        - ((A : ℂ) ^ (a - 1) * exp (-(κ * I * A)) / (κ * I)
          + (a - 1) / (κ * I) * ∫ t in Ioi A, (t : ℂ) ^ (a - 1 - 1) * exp (-(κ * I * t))))) :=
    hRHS.congr' (heq.mono fun ε h => h.symm)
  exact tendsto_nhds_unique hL1 hRHS'

#print axioms cut_imag

/-! ## The mirror coefficient -/

open scoped Real

/-- The power of `κ i` for `κ > 0`. -/
theorem cpow_mul_I {κ : ℝ} (hκ : 0 < κ) (w : ℂ) :
    ((κ : ℂ) * I) ^ w = (κ : ℂ) ^ w * exp (π / 2 * I * w) := by
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hκ.ne') I_ne_zero),
    log_ofReal_mul hκ I_ne_zero, log_I, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hκ.ne'),
    ← ofReal_log hκ.le, ← exp_add]
  congr 1; ring

/-- The power of `−κ i` for `κ > 0`. -/
theorem cpow_neg_mul_I {κ : ℝ} (hκ : 0 < κ) (w : ℂ) :
    (((-κ : ℝ) : ℂ) * I) ^ w = (κ : ℂ) ^ w * exp (-(π / 2 * I * w)) := by
  have hm : ((-κ : ℝ) : ℂ) * I = (κ : ℂ) * (-I) := by push_cast; ring
  have hnI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  rw [hm, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hκ.ne') hnI),
    log_ofReal_mul hκ hnI, log_neg_I, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hκ.ne'),
    ← ofReal_log hκ.le, ← exp_add]
  congr 1; ring

/-- **The two signs of the frequency together** give the cosine: for `κ > 0`,
`(κi)^w + (−κi)^w = 2 κ^w cos(πw/2)`. -/
theorem cpow_I_add_cpow_neg_I {κ : ℝ} (hκ : 0 < κ) (w : ℂ) :
    ((κ : ℂ) * I) ^ w + (((-κ : ℝ) : ℂ) * I) ^ w = 2 * (κ : ℂ) ^ w * cos (π * w / 2) := by
  rw [cpow_mul_I hκ, cpow_neg_mul_I hκ, Complex.cos]
  have e1 : π * w / 2 * I = π / 2 * I * w := by ring
  have e2 : -(π * w / 2) * I = -(π / 2 * I * w) := by ring
  rw [e1, e2]; ring

/-- **The mirror factor is the ratio of Gamma factors.** For `0 < Re s < 1` and an integer `k ≥ 1`, the two
oscillating Gamma integrals at frequency `±2πk` add up to `Γℝ(1−s)/Γℝ(s) · k^(s−1)`. -/
theorem mirror_coeff {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) {k : ℕ} (hk : 1 ≤ k) :
    ((2 * π * k : ℝ) * I : ℂ) ^ (-(1 - s)) * Gamma (1 - s)
      + (((-(2 * π * k) : ℝ) : ℂ) * I) ^ (-(1 - s)) * Gamma (1 - s)
      = Gammaℝ (1 - s) / Gammaℝ s * (k : ℂ) ^ (s - 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hκ : (0 : ℝ) < 2 * π * k := by positivity
  rw [← add_mul, cpow_I_add_cpow_neg_I hκ]
  have hre : 0 < (1 - s).re := by simp; linarith
  have hratio := Gammaℝ_div_Gammaℝ_one_sub (s := 1 - s) (fun n h => by
    have := congrArg Complex.re h; simp at this; linarith)
  rw [sub_sub_cancel] at hratio
  rw [hratio, Gammaℂ_def]
  have hsplit : ((2 * π * k : ℝ) : ℂ) ^ (-(1 - s))
      = (2 * π : ℂ) ^ (-(1 - s)) * (k : ℂ) ^ (-(1 - s)) := by
    have := mul_cpow_ofReal_nonneg (a := 2 * π) (b := k) (by positivity) hk0.le (-(1 - s))
    push_cast at this ⊢; exact this
  have hneg : -(1 - s) = s - 1 := by ring
  have hcos : cos (π * -(1 - s) / 2) = cos (π * (1 - s) / 2) := by
    rw [← cos_neg]; ring_nf
  rw [hsplit, hcos, hneg]; ring

/-- **On the line the mirror factor is `e^(−2iθ)`**, with the tree's phase `θ`. -/
theorem ratio_line (t : ℝ) :
    Gammaℝ (1 - (1 / 2 + t * I)) / Gammaℝ (1 / 2 + t * I)
      = exp (-(2 * I * (Stage3.phaseTheta t : ℂ))) := by
  have hc : 1 - (1 / 2 + t * I) = (starRingEnd ℂ) (1 / 2 + t * I) := by
    apply Complex.ext <;> simp; norm_num
  have hne : Gammaℝ (1 / 2 + t * I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp)
  have hn : (‖Gammaℝ (1 / 2 + t * I)‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
  rw [hc, Stage3.gammaR_conj, BandPolar.gammaR_polar t, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [div_eq_iff (mul_ne_zero hn (exp_ne_zero _)), mul_left_comm, ← exp_add]
  congr 1; ring

#print axioms mirror_coeff
#print axioms ratio_line

end

end RSMellin
