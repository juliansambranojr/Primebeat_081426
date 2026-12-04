import Mathlib
import Stage3.BandTop
import RSCSaddle
import RSMellin

/-!
RSCPhase — stage S5 of `lean_stage3/design/rs_correction.md`: the phase of the lead.

* `theta_approx`: for `t ≥ 1`, `e^{iθ(t)} = e^{i((t/2)log(t/2π) − t/2 − π/8 + E)}` with `|E| ≤ 1/t`.
  This is the size argument of `BandTop.top_term_cos` with `t` free.
-/

namespace RSCPhase

open Complex BandTrunc SignData StirlingSeries BandTop RSCMordell RSCZeta RSCRect RSCCancel RSCSaddle

noncomputable section

/-- **The phase to `1/t`.** -/
theorem theta_approx {t : ℝ} (ht1 : 1 ≤ t) :
    ∃ E : ℝ, |E| ≤ 1 / t ∧
      exp (I * (Stage3.phaseTheta t : ℂ))
        = exp (I * ((t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + E : ℝ) : ℂ)) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨y, hyd⟩ : ∃ y : ℝ, y = 1 / (2 * t) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hyd]; positivity
  have hy1 : y ≤ 1 / 2 := by
    rw [hyd, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hLre, hLim⟩ := log_one_sub_bounds hy0 hy1
  obtain ⟨Lre, hLred⟩ : ∃ a : ℝ, a = (log (1 + cx 0 (-y))).re := ⟨_, rfl⟩
  obtain ⟨Lim, hLimd⟩ : ∃ a : ℝ, a = (log (1 + cx 0 (-y))).im := ⟨_, rfl⟩
  rw [← hLred] at hLre
  rw [← hLimd] at hLim
  have him := im_stirMain3 ht0
  rw [← hyd, ← hLred, ← hLimd] at him
  have hball := im_logG_ball (t := t) (by rw [abs_of_pos ht0]; exact ht1)
  rw [abs_of_pos ht0] at hball
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = (Stirling.logG (zz t)).im - (stirMain 3 (zz t)).im := ⟨_, rfl⟩
  rw [← hεd] at hball
  have hsig := abs_sig3_le ht1
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = t / 2 * Lre - Lim / 4 + sig3 t + ε := ⟨_, rfl⟩
  refine ⟨E, ?_, ?_⟩
  · have hy2 : y ^ 2 ≤ y / 2 := by nlinarith
    have b1 : |t / 2 * Lre| ≤ 1 / 8 / t := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t / 2)]
      have : t / 2 * y ^ 2 = 1 / 8 / t := by
        rw [hyd]; field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hLre (by positivity : (0 : ℝ) ≤ t / 2)]
    have b2 : |Lim / 4| ≤ 3 / 16 / t := by
      have hLa : |Lim| ≤ y + y ^ 2 := by
        have := abs_sub_abs_le_abs_sub Lim (-y)
        rw [sub_neg_eq_add, abs_neg, abs_of_nonneg hy0] at this
        linarith
      have h3 : y + y ^ 2 ≤ 3 / 4 / t := by
        have hyv : y = 1 / 2 / t := by rw [hyd]; field_simp
        have : y / 2 = 1 / 4 / t := by rw [hyv]; ring
        rw [hyv] at hy2 ⊢
        have : (1 : ℝ) / 2 / t + 1 / 2 / t / 2 = 3 / 4 / t := by ring
        linarith
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have : (3 : ℝ) / 16 / t = 3 / 4 / t / 4 := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (hLa.trans h3) (by norm_num)
    have b4 : |ε| ≤ 2 / 5 / t := by
      refine hball.trans ?_
      have ht3 : t ≤ t ^ 3 := by nlinarith [sq_nonneg t, mul_pos ht0 ht0]
      exact div_le_div_of_nonneg_left (by norm_num) ht0 ht3
    have hsum : |E| ≤ 1 / 8 / t + 3 / 16 / t + 1 / 4 / t + 2 / 5 / t := by
      rw [hEd]
      have t1 := abs_add_le (t / 2 * Lre - Lim / 4 + sig3 t) ε
      have t2 := abs_add_le (t / 2 * Lre - Lim / 4) (sig3 t)
      have t3 := abs_sub (t / 2 * Lre) (Lim / 4)
      linarith
    have hfin : (1 : ℝ) / 8 / t + 3 / 16 / t + 1 / 4 / t + 2 / 5 / t ≤ 1 / t := by
      have e : (1 : ℝ) / 8 / t + 3 / 16 / t + 1 / 4 / t + 2 / 5 / t = (77 / 80) / t := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (by norm_num) ht0.le
    exact hsum.trans hfin
  · have hG : (Stirling.logG (zz t)).im = (stirMain 3 (zz t)).im + ε := by rw [hεd]; ring
    have hlog : Real.log (t / (2 * Real.pi)) = Real.log (t / 2) - Real.log Real.pi := by
      rw [show t / (2 * Real.pi) = (t / 2) / Real.pi by ring,
        Real.log_div (by positivity) Real.pi_ne_zero]
    have hreal : (Stirling.logG (zz t)).im - t / 2 * Real.log Real.pi
        = t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + E := by
      rw [hG, him, hEd]
      linear_combination (-(t / 2)) * hlog
    rw [exp_phaseTheta, hreal]

#print axioms theta_approx


/-- `1/Γ(s)` on the line through the mirror factor: `e^{iθ}/Γ(s) = e^{−iθ}·2cos(πs/2)·(2π)^{−s}`. -/
theorem inv_Gamma_line (t : ℝ) :
    exp (I * (Stage3.phaseTheta t : ℂ)) / Gamma (sL t)
      = exp (-(I * (Stage3.phaseTheta t : ℂ))) * (2 * Complex.cos (Real.pi * sL t / 2))
        * (2 * Real.pi : ℂ) ^ (-sL t) := by
  have hsre : (sL t).re = 1 / 2 := by unfold sL; simp
  have hrl := RSMellin.ratio_line t
  have hs : ∀ n : ℕ, sL t ≠ -(2 * n + 1) := by
    intro n h
    have := congrArg Complex.re h
    rw [hsre] at this
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hdr := Gammaℝ_div_Gammaℝ_one_sub hs
  have h1 : Gammaℝ (sL t) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [hsre]; norm_num)
  have h2 : Gammaℝ (1 - sL t) ≠ 0 :=
    Gammaℝ_ne_zero_of_re_pos (by rw [Complex.sub_re, hsre]; norm_num)
  have hΓ : Gamma (sL t) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [hsre]; norm_num)
  have hsL : sL t = 1 / 2 + (t : ℂ) * I := rfl
  rw [← hsL] at hrl
  have key : Gammaℂ (sL t) * Complex.cos (Real.pi * sL t / 2) = exp (2 * I * (Stage3.phaseTheta t : ℂ)) := by
    rw [← hdr]
    have : Gammaℝ (sL t) / Gammaℝ (1 - sL t) = (Gammaℝ (1 - sL t) / Gammaℝ (sL t))⁻¹ := by
      rw [inv_div]
    rw [this, hrl, ← Complex.exp_neg, neg_neg]
  rw [Gammaℂ_def] at key
  rw [div_eq_iff hΓ]
  calc exp (I * (Stage3.phaseTheta t : ℂ))
      = exp (-(I * (Stage3.phaseTheta t : ℂ))) * exp (2 * I * (Stage3.phaseTheta t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
    _ = _ := by rw [← key]; ring

#print axioms inv_Gamma_line

/-- The exponent of the lead, collected. -/
theorem lead_exponent (N : ℕ) {t : ℝ} (ht : 0 < t) (E : ℝ) :
    -(I * ((t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + E : ℝ) : ℂ))
      - Real.pi * I * sL t / 2 - sL t * (Real.log (2 * Real.pi) : ℂ)
      + (sL t - 1) * log (sad t) - sad t * N - Real.pi * I * ((pof N t : ℂ) ^ 2 + 5 / 8)
    = -(Real.log (2 * Real.pi) : ℂ) - (Real.log (aof t) : ℂ) / 2
      - I * Real.pi * ((N : ℂ) ^ 2 + 1) - I * E := by
  have ha := aof_pos ht
  have hte := t_eq ht
  have hlam : Real.log (t / (2 * Real.pi)) = 2 * Real.log (aof t) := by
    have : t / (2 * Real.pi) = aof t ^ 2 := (Real.sq_sqrt (by positivity)).symm
    rw [this, Real.log_pow]; push_cast; ring
  have hL : Real.log (2 * Real.pi * aof t) = Real.log (2 * Real.pi) + Real.log (aof t) := by
    rw [Real.log_mul (by positivity) ha.ne']
  have hlamC := congrArg (fun r : ℝ => (r : ℂ)) hlam
  have hLC := congrArg (fun r : ℝ => (r : ℂ)) hL
  push_cast at hlamC hLC
  rw [log_sad ht]
  unfold sL sad pof
  push_cast
  linear_combination (I / 2) * hte - (I * t / 2) * hlamC + (I * t - 1 / 2) * hLC

#print axioms lead_exponent


theorem neg_one_pow_sq_C (N : ℕ) : (-1 : ℂ) ^ (N ^ 2) = (-1) ^ N := by
  rw [neg_one_pow_eq_pow_mod_two (n := N ^ 2), neg_one_pow_eq_pow_mod_two (n := N), Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h]

/-- **S5, the lead.** Where `cos 2πp ≠ 0` and `t ≥ 1`: `e^{iθ}·P·G/Γ(s) = roundTerm·(1 + e^{iπs})·e^{−iE}`,
`|E| ≤ 1/t`. -/
theorem lead_phase (N : ℕ) {t : ℝ} (ht1 : 1 ≤ t) (hc : Real.cos (2 * Real.pi * pof N t) ≠ 0) :
    ∃ E : ℝ, |E| ≤ 1 / t ∧
      exp (I * (Stage3.phaseTheta t : ℂ)) * (Pf N t * G (pof N t) (pof N t) (hof N t)) / Gamma (sL t)
        = (roundTerm N t : ℂ) * (1 + exp (Real.pi * I * sL t)) * exp (-(I * E)) := by
  have ht : 0 < t := by linarith
  have ha := aof_pos ht
  obtain ⟨E, hE, hθ⟩ := theta_approx ht1
  refine ⟨E, hE, ?_⟩
  have hcond := hof_cond N t
  have hG := G_eq_c0 (p := pof N t) (h := hof N t) (by rw [hcond]; exact Real.pi_pos)
    (by rw [hcond]; linarith [Real.pi_pos]) hc
  set θ0 : ℝ := t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + E with hθ0
  have hneg : exp (-(I * (Stage3.phaseTheta t : ℂ))) = exp (-(I * (θ0 : ℂ))) := by
    rw [Complex.exp_neg, hθ, ← Complex.exp_neg]
  have hcos : 2 * Complex.cos (Real.pi * sL t / 2)
      = exp (-(Real.pi * I * sL t / 2)) * (1 + exp (Real.pi * I * sL t)) := by
    rw [Complex.cos, mul_add, mul_one, ← Complex.exp_add]
    have e1 : exp (Real.pi * sL t / 2 * I) = exp (-(Real.pi * I * sL t / 2) + Real.pi * I * sL t) := by
      congr 1; ring
    have e2 : exp (-(Real.pi * sL t / 2) * I) = exp (-(Real.pi * I * sL t / 2)) := by
      congr 1; ring
    rw [e1, e2]; ring
  have h2pi : ((2 : ℂ) * Real.pi) ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hcp : (2 * Real.pi : ℂ) ^ (-sL t) = exp (-(sL t * (Real.log (2 * Real.pi) : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero h2pi,
      show ((2 : ℂ) * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by positivity)]
    congr 1; ring
  have hPf : Pf N t = exp ((sL t - 1) * log (sad t)) * exp (-(sad t * N)) := by
    unfold Pf; rw [Complex.cpow_def_of_ne_zero (sad_ne ht)]; congr 2; ring
  have hexp := lead_exponent N ht E
  rw [← hθ0] at hexp
  have hc0 : (BandTrunc.c0 (pof N t) : ℂ) = BandTrunc.c0 (roundP N t) := rfl
  -- the real factor `(t/2π)^{−1/4} = e^{−(log a)/2}`
  have hrp : ((t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) : ℝ) = Real.exp (-(Real.log (aof t) / 2)) := by
    have : t / (2 * Real.pi) = aof t ^ 2 := (Real.sq_sqrt (by positivity)).symm
    rw [Real.rpow_def_of_pos (by positivity), this, Real.log_pow]; push_cast; ring_nf
  have hsign : exp (-(I * Real.pi * ((N : ℂ) ^ 2 + 1))) = (-1 : ℂ) ^ (N + 1) := by
    have e : -(I * Real.pi * ((N : ℂ) ^ 2 + 1)) = ((N ^ 2 + 1 : ℕ) : ℂ) * (-(Real.pi * I)) := by
      push_cast; ring
    rw [e, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, pow_add,
      pow_add, neg_one_pow_sq_C]
  have hlog2 : exp (-(Real.log (2 * Real.pi) : ℂ)) * (2 * Real.pi) = 1 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (by positivity)]
    push_cast
    field_simp
  calc exp (I * (Stage3.phaseTheta t : ℂ)) * (Pf N t * G (pof N t) (pof N t) (hof N t)) / Gamma (sL t)
      = (exp (I * (Stage3.phaseTheta t : ℂ)) / Gamma (sL t)) * (Pf N t * G (pof N t) (pof N t) (hof N t)) := by
        ring
    _ = (2 * Real.pi * (BandTrunc.c0 (pof N t) : ℂ)) * (1 + exp (Real.pi * I * sL t))
          * (exp (-(I * (θ0 : ℂ))) * exp (-(Real.pi * I * sL t / 2))
            * exp (-(sL t * (Real.log (2 * Real.pi) : ℂ))) * exp ((sL t - 1) * log (sad t))
            * exp (-(sad t * N)) * exp (-(Real.pi * I * ((pof N t : ℂ) ^ 2 + 5 / 8)))) := by
        rw [inv_Gamma_line, hneg, hcos, hcp, hPf, hG]
        have e : exp (-(↑Real.pi * I * (↑(pof N t) ^ 2 + 5 / 8)))
            = exp (-(Real.pi * I * ((pof N t : ℂ) ^ 2 + 5 / 8))) := rfl
        ring
    _ = (2 * Real.pi * (BandTrunc.c0 (pof N t) : ℂ)) * (1 + exp (Real.pi * I * sL t))
          * exp (-(Real.log (2 * Real.pi) : ℂ) - (Real.log (aof t) : ℂ) / 2
              - I * Real.pi * ((N : ℂ) ^ 2 + 1) - I * E) := by
        rw [← hexp]
        simp only [← Complex.exp_add]
        congr 2
    _ = (roundTerm N t : ℂ) * (1 + exp (Real.pi * I * sL t)) * exp (-(I * E)) := by
        unfold roundTerm
        have hr : roundP N t = pof N t := rfl
        rw [hrp, hr]
        rw [show -(Real.log (2 * Real.pi) : ℂ) - (Real.log (aof t) : ℂ) / 2
              - I * Real.pi * ((N : ℂ) ^ 2 + 1) - I * E
            = -(Real.log (2 * Real.pi) : ℂ) + (-(Real.log (aof t) / 2 : ℝ) : ℂ)
              + (-(I * Real.pi * ((N : ℂ) ^ 2 + 1))) + (-(I * E)) by push_cast; ring,
          Complex.exp_add, Complex.exp_add, Complex.exp_add, hsign]
        push_cast
        linear_combination (BandTrunc.c0 (pof N t) : ℂ) * (1 + exp (Real.pi * I * sL t))
          * exp (-((Real.log (aof t) : ℂ) / 2)) * (-1 : ℂ) ^ (N + 1) * exp (-(I * E)) * hlog2

#print axioms lead_phase

end

end RSCPhase
