import Mathlib
import RSCSaddle
import RSCMoment

/-!
RSCSecond — S4 to second order (`lean_stage3/design/rs_correction.md`, § "S4, revised 2026-12-04").

* `moment_top`: the moments of the lead on the top line are `RSCMoment.Vk`.
* `top_second`: `e^{iπs/4}·∫_top q0/psi = P·(G + C1) + e4·P·(∫_{x>0}(e^Φ − 1 − Φ1)·nd − ∫_{x≤0}(1 + Φ1)·nd)`.
* `C1_eq`: `C1 = −V₁/(2·2πia) + it·V₃/(3·(2πia)³)`, exact.
-/

namespace RSCSecond

open Complex Set Filter Topology MeasureTheory RSCMordell RSCZeta RSCRect RSCCancel RSCSaddle RSCMoment
open scoped Real

noncomputable section

/-- The weighted lead on the top line, `u(x)^k·e4·nd(x)`. -/
def fk (N : ℕ) (t : ℝ) (k : ℕ) (x : ℝ) : ℂ := uof N t x ^ k * (e4 * nd N t x)

theorem hh1_top (N : ℕ) (t : ℝ) : 0 < Real.sqrt 2 * hof N t + 2 * π * pof N t := by
  rw [hof_cond]; exact Real.pi_pos

theorem hh2_top (N : ℕ) (t : ℝ) : Real.sqrt 2 * hof N t + 2 * π * pof N t < 2 * π := by
  rw [hof_cond]; linarith [Real.pi_pos]

theorem moment_top (N : ℕ) (t : ℝ) (k : ℕ) :
    Vk k (pof N t) (pof N t) (hof N t) = ∫ x : ℝ, fk N t k x := by
  unfold Vk
  rw [← integral_sub_right_eq_self _ (cH N - hof N t)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  unfold Fm fk nd
  rw [mordell_line]; ring

theorem integrable_fk (N : ℕ) (t : ℝ) (k : ℕ) : Integrable (fk N t k) := by
  have h := (integrable_Fk_line (hh1_top N t) (hh2_top N t) k (pof N t)).comp_sub_right
    (cH N - hof N t)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only
  unfold Fm fk nd
  rw [mordell_line]; ring

/-- `Φ1·e4·nd = −f₁/(2·2πia) + it·f₃/(3·(2πia)³)`. -/
theorem Phi1_nd (N : ℕ) (t x : ℝ) :
    Phi1 t (uof N t x) * (e4 * nd N t x)
      = -(1 / (2 * sad t)) * fk N t 1 x + I * t / (3 * sad t ^ 3) * fk N t 3 x := by
  unfold Phi1 zof fk; ring

theorem integrable_Phi1_nd (N : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ => Phi1 t (uof N t x) * (e4 * nd N t x)) := by
  have := ((integrable_fk N t 1).const_mul (-(1 / (2 * sad t)))).add
    ((integrable_fk N t 3).const_mul (I * t / (3 * sad t ^ 3)))
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  rw [Phi1_nd]

/-- **The second-order term, exact**: `C1 = ∫ Φ1·e4·nd = −V₁/(2·2πia) + it·V₃/(3·(2πia)³)`. -/
theorem C1_eq (N : ℕ) (t : ℝ) :
    ∫ x : ℝ, Phi1 t (uof N t x) * (e4 * nd N t x)
      = -(1 / (2 * sad t)) * Vk 1 (pof N t) (pof N t) (hof N t)
        + I * t / (3 * sad t ^ 3) * Vk 3 (pof N t) (pof N t) (hof N t) := by
  rw [moment_top, moment_top, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_fk N t 1).const_mul _) ((integrable_fk N t 3).const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun x => Phi1_nd N t x)

theorem integrableOn_expPhi_nd (N : ℕ) (hN1 : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => exp (Phi t (uof N t x)) * nd N t x) (Ioi 0) := by
  set c : ℂ := e4 ^ (-(sL t - 1)) * Pf N t with hc
  have hcne : c ≠ 0 := by
    rw [hc, e4_cpow]; exact mul_ne_zero (Complex.exp_ne_zero _) (Pf_ne N ht)
  have hQ := integrableOn_bose_top N hN1 ht
  have hfac : ∀ x ∈ Ioi (0 : ℝ),
      q0 N (sL t) ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I)
        = c * (exp (Phi t (uof N t x)) * nd N t x) := by
    intro x hx
    rw [bose_factor N ht (le_of_lt hx), hc, nd]; ring
  refine IntegrableOn.congr_fun (hQ.const_mul c⁻¹) (fun x hx => ?_) measurableSet_Ioi
  rw [hfac x hx, ← mul_assoc, inv_mul_cancel₀ hcne, one_mul]

/-- **S4 to second order, the identity.** -/
theorem top_second (N : ℕ) (hN1 : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    exp (((π / 4 : ℝ) : ℂ) * I * sL t)
        * (∫ x in Ioi (0 : ℝ), q0 N (sL t) ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I))
      - Pf N t * (G (pof N t) (pof N t) (hof N t) + ∫ x : ℝ, Phi1 t (uof N t x) * (e4 * nd N t x))
      = e4 * Pf N t * ((∫ x in Ioi (0 : ℝ), (exp (Phi t (uof N t x)) - 1 - Phi1 t (uof N t x)) * nd N t x)
          - ∫ x in Iic (0 : ℝ), (1 + Phi1 t (uof N t x)) * nd N t x) := by
  set c : ℂ := e4 ^ (-(sL t - 1)) * Pf N t with hc
  have hQ := integrableOn_bose_top N hN1 ht
  have hfac : ∀ x ∈ Ioi (0 : ℝ),
      q0 N (sL t) ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I)
        = c * (exp (Phi t (uof N t x)) * nd N t x) := by
    intro x hx
    rw [bose_factor N ht (le_of_lt hx), hc, nd]; ring
  have hEint := integrableOn_expPhi_nd N hN1 ht
  have hnd := integrable_nd N t
  have hP1 : Integrable (fun x : ℝ => Phi1 t (uof N t x) * nd N t x) := by
    have := (integrable_Phi1_nd N t).const_mul e4⁻¹
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    field_simp [e4_ne]
  have hQeq : ∫ x in Ioi (0 : ℝ), q0 N (sL t) ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I)
      = c * ∫ x in Ioi (0 : ℝ), exp (Phi t (uof N t x)) * nd N t x := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi hfac
  have he : exp (((π / 4 : ℝ) : ℂ) * I * sL t) * e4 ^ (-(sL t - 1)) = e4 := by
    rw [e4_cpow, ← Complex.exp_add, ← exp_quarter]; congr 1; ring
  have hG : G (pof N t) (pof N t) (hof N t)
      = e4 * ((∫ x in Iic (0 : ℝ), nd N t x) + ∫ x in Ioi (0 : ℝ), nd N t x) := by
    rw [G_top, integral_const_mul, intervalIntegral.integral_Iic_add_Ioi hnd.integrableOn hnd.integrableOn]
  have hC : ∫ x : ℝ, Phi1 t (uof N t x) * (e4 * nd N t x)
      = e4 * ((∫ x in Iic (0 : ℝ), Phi1 t (uof N t x) * nd N t x)
          + ∫ x in Ioi (0 : ℝ), Phi1 t (uof N t x) * nd N t x) := by
    rw [intervalIntegral.integral_Iic_add_Ioi hP1.integrableOn hP1.integrableOn, ← integral_const_mul]
    congr 1; funext x; ring
  have h1 : ∫ x in Ioi (0 : ℝ), (exp (Phi t (uof N t x)) - 1 - Phi1 t (uof N t x)) * nd N t x
      = (∫ x in Ioi (0 : ℝ), exp (Phi t (uof N t x)) * nd N t x) - (∫ x in Ioi (0 : ℝ), nd N t x)
        - ∫ x in Ioi (0 : ℝ), Phi1 t (uof N t x) * nd N t x := by
    have e1 := integral_sub hEint hnd.integrableOn
    have e2 := integral_sub (hEint.sub hnd.integrableOn) hP1.integrableOn
    simp only [Pi.sub_apply] at e2
    rw [← e1, ← e2]
    congr 1; funext x; ring
  have h2 : ∫ x in Iic (0 : ℝ), (1 + Phi1 t (uof N t x)) * nd N t x
      = (∫ x in Iic (0 : ℝ), nd N t x) + ∫ x in Iic (0 : ℝ), Phi1 t (uof N t x) * nd N t x := by
    rw [← integral_add hnd.integrableOn hP1.integrableOn]
    congr 1; funext x; ring
  rw [hQeq, hG, hC, h1, h2, hc]
  rw [show exp (((π / 4 : ℝ) : ℂ) * I * sL t) * (e4 ^ (-(sL t - 1)) * Pf N t
      * ∫ x in Ioi (0 : ℝ), exp (Phi t (uof N t x)) * nd N t x)
      = (exp (((π / 4 : ℝ) : ℂ) * I * sL t) * e4 ^ (-(sL t - 1))) * Pf N t
        * ∫ x in Ioi (0 : ℝ), exp (Phi t (uof N t x)) * nd N t x by ring, he]
  ring

/-- **S4 to second order, the bound.** -/
theorem top_second_le (N : ℕ) (hN1 : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    ‖exp (((π / 4 : ℝ) : ℂ) * I * sL t)
        * (∫ x in Ioi (0 : ℝ), q0 N (sL t) ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I))
      - Pf N t * (G (pof N t) (pof N t) (hof N t) + ∫ x : ℝ, Phi1 t (uof N t x) * (e4 * nd N t x))‖
      ≤ ‖Pf N t‖ * ((∫ x in Ioi (0 : ℝ), ‖exp (Phi t (uof N t x)) - 1 - Phi1 t (uof N t x)‖ * ‖nd N t x‖)
          + ∫ x in Iic (0 : ℝ), ‖1 + Phi1 t (uof N t x)‖ * ‖nd N t x‖) := by
  rw [top_second N hN1 ht, norm_mul, norm_mul, norm_e4, one_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext x; rw [norm_mul]
  · refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext x; rw [norm_mul]

#print axioms C1_eq
#print axioms top_second_le

end

end RSCSecond
