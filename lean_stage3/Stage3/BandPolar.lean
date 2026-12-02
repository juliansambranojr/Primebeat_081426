/-
BandPolar — the polar form of the Gamma factor on the line, and the line function as its size times Hardy's function.
Block T8 of `lean_stage3/design/table_to_proof.md`, design slug
`table_to_proof.md#t8`. 2026-12-01.

  gammaR_half_pos    ⊢ ∃ c > 0, Gammaℝ (1/2) = c
  gammaR_line_eq     ⊢ Gammaℝ (1/2 + t i) = Gammaℝ (1/2) · exp(i · ∫_0^t logDeriv Gammaℝ (1/2 + u i) du)
  gammaR_polar       ⊢ Gammaℝ (1/2 + t i) = ‖Gammaℝ (1/2 + t i)‖ · exp(i · phaseTheta t)
  lineRe_eq          ⊢ lineRe t = ‖Gammaℝ (1/2 + t i)‖ · Re(exp(i · phaseTheta t) · ζ(1/2 + t i))

The sizes. Identities for every real `t`; no bound is taken. `gammaR_line_eq` is an ODE argument: the product of
the Gamma factor on the line with the exponential of minus `i` times the integral has slope zero.

With `lineRe_eq`, the margin `|lineRe t − bandF M t| < |bandF M t|` of `BandTrunc.StmtBandMarginAt` reads
`|Z(t) − zTrunc M t| < |zTrunc M t|` with `Z(t) = Re(exp(i · phaseTheta t) · ζ(1/2 + t i))`.

What the next slice needs: a lower bound on `|zTrunc M t|` at the points of a run, for every `M`.

Pinned: gammaR_polar, lineRe_eq.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.LevinsonSize
import Stage3.BandTrunc

namespace BandPolar

open Complex

noncomputable section

/-- The Gamma factor at `1/2` is a positive real. -/
theorem gammaR_half_pos : ∃ c : ℝ, 0 < c ∧ Gammaℝ (1 / 2) = (c : ℂ) := by
  refine ⟨Real.pi ^ (-(1 / 4 : ℝ)) * Real.Gamma (1 / 4),
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by norm_num)), ?_⟩
  rw [Complex.Gammaℝ_def]
  have e1 : (-(1 / 2 : ℂ) / 2) = ((-(1 / 4 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((1 / 2 : ℂ) / 2) = (((1 / 4 : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, ← Complex.ofReal_cpow Real.pi_pos.le, Complex.Gamma_ofReal]
  push_cast
  ring

/-- **The Gamma factor along the line**: its value at `1/2` times the exponential of `i` times the integral of its
logarithmic derivative. -/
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

/-- **The polar form on the line.** The tree's phase `Stage3.phaseTheta` is the argument of the Gamma factor. -/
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

/-- info: 'BandPolar.gammaR_polar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gammaR_polar

/-- info: 'BandPolar.lineRe_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lineRe_eq

end

end BandPolar
