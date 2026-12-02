import Stage3.LevinsonSize
import Stage3.BandTrunc
import Stage3.SignDataPt18

namespace BandPolar

open Complex

noncomputable section

theorem gammaR_half_pos : ∃ c : ℝ, 0 < c ∧ Gammaℝ (1 / 2) = (c : ℂ) := by
  refine ⟨Real.pi ^ (-(1 / 4 : ℝ)) * Real.Gamma (1 / 4),
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by norm_num)), ?_⟩
  rw [Complex.Gammaℝ_def]
  have e1 : (-(1 / 2 : ℂ) / 2) = ((-(1 / 4 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((1 / 2 : ℂ) / 2) = (((1 / 4 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, ← Complex.ofReal_cpow Real.pi_pos.le, Complex.Gamma_ofReal]
  push_cast
  ring

theorem gammaR_line_eq (t : ℝ) :
    Gammaℝ (1 / 2 + t * I)
      = Gammaℝ (1 / 2) * exp (I * ∫ u in (0 : ℝ)..t, logDeriv Gammaℝ (1 / 2 + u * I)) := by
  have hcont : Continuous fun u : ℝ => logDeriv Gammaℝ (1 / 2 + u * I) :=
    Stage3.logDeriv_gammaR_comp_continuous (g := fun u : ℝ => (1 / 2 + u * I : ℂ))
      LevinsonTurn.continuous_line (fun u => (LevinsonLine.line_facts u).2.2)
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun u : ℝ => Gammaℝ (1 / 2 + u * I)
        * exp (-(I * ∫ v in (0 : ℝ)..u, logDeriv Gammaℝ (1 / 2 + v * I)))) 0 u := by
    intro u
    have hpos := (LevinsonLine.line_facts u).2.2
    have hne : Gammaℝ (1 / 2 + u * I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos hpos
    have h1 : HasDerivAt (fun u : ℝ => Gammaℝ (1 / 2 + u * I))
        (deriv Gammaℝ (1 / 2 + u * I) * I) u :=
      LevinsonTurn.hasDerivAt_line_comp (Stage3.differentiableAt_gammaR hpos)
    have h2 : HasDerivAt (fun u : ℝ => ∫ v in (0 : ℝ)..u, logDeriv Gammaℝ (1 / 2 + v * I))
        (logDeriv Gammaℝ (1 / 2 + u * I)) u :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have h2' : HasDerivAt (fun u : ℝ => -(I * ∫ v in (0 : ℝ)..u, logDeriv Gammaℝ (1 / 2 + v * I)))
        (-(I * logDeriv Gammaℝ (1 / 2 + u * I))) u := (h2.const_mul I).neg
    have h3 : HasDerivAt
        (fun u : ℝ => exp (-(I * ∫ v in (0 : ℝ)..u, logDeriv Gammaℝ (1 / 2 + v * I))))
        (exp (-(I * ∫ v in (0 : ℝ)..u, logDeriv Gammaℝ (1 / 2 + v * I)))
          * (-(I * logDeriv Gammaℝ (1 / 2 + u * I)))) u := h2'.cexp
    have h4 := h1.mul h3
    have hz : deriv Gammaℝ (1 / 2 + u * I) * I
          * exp (-(I * ∫ v in (0 : ℝ)..u, logDeriv Gammaℝ (1 / 2 + v * I)))
        + Gammaℝ (1 / 2 + u * I)
          * (exp (-(I * ∫ v in (0 : ℝ)..u, logDeriv Gammaℝ (1 / 2 + v * I)))
            * (-(I * logDeriv Gammaℝ (1 / 2 + u * I)))) = 0 := by
      have hmul : Gammaℝ (1 / 2 + u * I) * logDeriv Gammaℝ (1 / 2 + u * I)
          = deriv Gammaℝ (1 / 2 + u * I) := by
        rw [logDeriv_apply, mul_comm, div_mul_cancel₀ _ hne]
      linear_combination
        (-(I * exp (-(I * ∫ v in (0 : ℝ)..u, logDeriv Gammaℝ (1 / 2 + v * I))))) * hmul
    rw [hz] at h4
    exact h4
  have hconst := is_const_of_deriv_eq_zero (fun x => (hderiv x).differentiableAt)
    (fun x => (hderiv x).deriv) t 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, intervalIntegral.integral_same, mul_zero,
    neg_zero, Complex.exp_zero, mul_one] at hconst
  have hE : exp (-(I * ∫ v in (0 : ℝ)..t, logDeriv Gammaℝ (1 / 2 + v * I)))
      * exp (I * ∫ v in (0 : ℝ)..t, logDeriv Gammaℝ (1 / 2 + v * I)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc Gammaℝ (1 / 2 + t * I)
      = Gammaℝ (1 / 2 + t * I)
          * exp (-(I * ∫ v in (0 : ℝ)..t, logDeriv Gammaℝ (1 / 2 + v * I)))
          * exp (I * ∫ v in (0 : ℝ)..t, logDeriv Gammaℝ (1 / 2 + v * I)) := by
        rw [mul_assoc, hE, mul_one]
    _ = Gammaℝ (1 / 2) * exp (I * ∫ u in (0 : ℝ)..t, logDeriv Gammaℝ (1 / 2 + u * I)) := by
        rw [hconst]

theorem gammaR_polar (t : ℝ) :
    Gammaℝ (1 / 2 + t * I)
      = (‖Gammaℝ (1 / 2 + t * I)‖ : ℂ) * exp (I * (Stage3.phaseTheta t : ℂ)) := by
  obtain ⟨c, hc, hc'⟩ := gammaR_half_pos
  obtain ⟨P, hP⟩ : ∃ P : ℂ, P = ∫ u in (0 : ℝ)..t, logDeriv Gammaℝ (1 / 2 + u * I) := ⟨_, rfl⟩
  have hre : P.re = Stage3.phaseTheta t := by
    have h := LevinsonSize.gamma_part_eq 0 t
    rw [Stage3.phaseTheta_zero, sub_zero] at h
    rw [hP]; exact h
  have hline : Gammaℝ (1 / 2 + t * I) = (c : ℂ) * exp (I * P) := by
    rw [hP, ← hc']; exact gammaR_line_eq t
  have hIP : I * P = ((-P.im : ℝ) : ℂ) + I * (P.re : ℂ) := by
    apply Complex.ext <;> simp
  have hnorm : ‖Gammaℝ (1 / 2 + t * I)‖ = c * Real.exp (-P.im) := by
    rw [hline, norm_mul, Complex.norm_exp, Complex.norm_of_nonneg hc.le]
    simp
  rw [hnorm, hline, hIP, Complex.exp_add, hre]
  push_cast
  ring

/-- **The line function is the Gamma factor's size times Hardy's function.** -/
theorem lineRe_eq (t : ℝ) :
    BandMargin.lineRe t = ‖Gammaℝ (1 / 2 + t * I)‖
      * (exp (I * (Stage3.phaseTheta t : ℂ)) * riemannZeta (1 / 2 + t * I)).re := by
  unfold BandMargin.lineRe
  rw [Stage3.completed_eq_gammaR_mul_zeta' (LevinsonLine.line_facts t).2.2]
  conv_lhs => rw [gammaR_polar t]
  rw [mul_assoc, Complex.re_ofReal_mul]

/-- **The phase at height 18.** From the tree's ball for zeta at height 18 and the sign of the completed zeta there. -/
theorem cos_theta_18 : (7 / 10 : ℝ) ≤ Real.cos (Stage3.phaseTheta 18) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Stage3.phaseTheta 18 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = riemannZeta (1 / 2 + ((18 : ℝ) : ℂ) * I) := ⟨_, rfl⟩
  have hpos := (LevinsonLine.line_facts 18).2.2
  have hg : 0 < ‖Gammaℝ (1 / 2 + ((18 : ℝ) : ℂ) * I)‖ :=
    norm_pos_iff.mpr (Gammaℝ_ne_zero_of_re_pos hpos)
  have hΛ : completedRiemannZeta (1 / 2 + ((18 : ℝ) : ℂ) * I)
      = (‖Gammaℝ (1 / 2 + ((18 : ℝ) : ℂ) * I)‖ : ℂ) * (exp (I * (θ : ℂ)) * z) := by
    rw [Stage3.completed_eq_gammaR_mul_zeta' hpos, hθ, hz]
    conv_lhs => rw [gammaR_polar 18]
    rw [mul_assoc]
  have him : (exp (I * (θ : ℂ)) * z).im = 0 := by
    have h := HardyZ.xi_line_real 18
    rw [hΛ, Complex.im_ofReal_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hg.ne'
  have hre : 0 < (exp (I * (θ : ℂ)) * z).re := by
    have h := SignData.sign_18
    have e : SignData.lineS 18 = 1 / 2 + ((18 : ℝ) : ℂ) * I := rfl
    rw [e, hΛ, Complex.re_ofReal_mul] at h
    exact (mul_pos_iff_of_pos_left hg).mp h
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (exp (I * (θ : ℂ)) * z).re := ⟨_, rfl⟩
  have hw : exp (I * (θ : ℂ)) * z = (r : ℂ) := by
    apply Complex.ext
    · simp [hr]
    · simp [him]
  have hr0 : 0 < r := by rw [hr]; exact hre
  have hE : exp (-(I * (θ : ℂ))) * exp (I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hzr : z = exp (-(I * (θ : ℂ))) * (r : ℂ) := by
    rw [← hw, ← mul_assoc, hE, one_mul]
  have hexp : -(I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
  have hzre : z.re = Real.cos θ * r := by
    rw [hzr, Complex.re_mul_ofReal, hexp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hznorm : ‖z‖ = r := by
    rw [hzr, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
  have hball := SignData.p18_zeta
  have e : SignData.lineS 18 = 1 / 2 + ((18 : ℝ) : ℂ) * I := rfl
  rw [e, ← hz] at hball
  have hRe : (2 : ℝ) ≤ z.re := by
    have h1 := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hball)).1
    rw [Complex.sub_re, SignData.cx_re] at h1
    linarith
  have hN : r ≤ 11 / 4 := by
    have hc : ‖SignData.cx (2.341386472951516414253823092853) (-0.190099253329220454011483517665)‖
        ≤ 51 / 20 := by
      refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
      rw [SignData.cx_re, SignData.cx_im, abs_of_pos (by norm_num), abs_of_neg (by norm_num)]
      norm_num
    have h2 : ‖z‖ ≤ ‖z - SignData.cx (2.341386472951516414253823092853)
        (-0.190099253329220454011483517665)‖
        + ‖SignData.cx (2.341386472951516414253823092853) (-0.190099253329220454011483517665)‖ := by
      have := norm_add_le (z - SignData.cx (2.341386472951516414253823092853)
        (-0.190099253329220454011483517665))
        (SignData.cx (2.341386472951516414253823092853) (-0.190099253329220454011483517665))
      rwa [sub_add_cancel] at this
    rw [← hznorm]
    linarith
  rw [← hθ]
  by_contra hcon
  have hlt : Real.cos θ < 7 / 10 := not_le.mp hcon
  have h3 : Real.cos θ * r ≤ 7 / 10 * r := mul_le_mul_of_nonneg_right hlt.le hr0.le
  nlinarith

/-- **The rounding term at height 18 is positive.** -/
theorem roundTerm_one_18_pos : 0 < BandTrunc.roundTerm 1 18 := by
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  have hπ0 := Real.pi_pos
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (18 / (2 * Real.pi)) := ⟨_, rfl⟩
  have hs1 : 5 / 4 < s := by
    rw [hs, Real.lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
    nlinarith
  have hs2 : s < 7 / 4 := by
    rw [hs, Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
    nlinarith
  have hden : Real.cos (2 * Real.pi * (s - 1)) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
  have hnum : Real.cos (2 * Real.pi * ((s - 1) ^ 2 - (s - 1) - 1 / 16)) < 0 := by
    have e : 2 * Real.pi * ((s - 1) ^ 2 - (s - 1) - 1 / 16)
        = -(2 * Real.pi * ((s - 1) - (s - 1) ^ 2 + 1 / 16)) := by ring
    rw [e, Real.cos_neg]
    have hq : 3 / 16 < (s - 1) - (s - 1) ^ 2 := by nlinarith
    have hq2 : (s - 1) - (s - 1) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 - 1 / 2)]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
  unfold BandTrunc.roundTerm BandTrunc.c0 BandTrunc.roundP
  rw [← hs]
  have h1 : ((-1 : ℝ)) ^ (1 + 1) = 1 := by norm_num
  have hrp : 0 < (18 / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  rw [h1, one_mul, Nat.cast_one]
  exact mul_pos hrp (div_pos_of_neg_of_neg hnum hden)

/-- **The truncation with its rounding term at height 18, in band 1, has size at least 1.** -/
theorem one_le_abs_zTrunc_one_18 : 1 ≤ |BandTrunc.zTrunc 1 18| := by
  have hc := cos_theta_18
  have hr := roundTerm_one_18_pos
  have hm : BandTrunc.mainSum 1 18 = 2 * Real.cos (Stage3.phaseTheta 18) := by
    simp [BandTrunc.mainSum]
  have h : 1 ≤ BandTrunc.zTrunc 1 18 := by
    unfold BandTrunc.zTrunc
    rw [hm]
    linarith
  exact le_trans h (le_abs_self _)

end

end BandPolar

#print axioms BandPolar.lineRe_eq
#print axioms BandPolar.one_le_abs_zTrunc_one_18
