import Mathlib
import RSCCancel

/-!
RSCSaddle — stage S4 of `lean_stage3/design/rs_correction.md` (§ "S4, frozen 2026-12-04").

* `bose_factor` (S4.1): on the top line, `q0/psi = e4^{−(s−1)}·P·e^{Φ(u)}·num p u/den p u`.
-/

namespace RSCSaddle

open Complex Set Filter Topology MeasureTheory RSCMordell RSCZeta RSCRect RSCCancel
open scoped Real

noncomputable section

/-- `a = √(t/2π)`. -/
def aof (t : ℝ) : ℝ := Real.sqrt (t / (2 * π))

/-- The point on the line, `s = 1/2 + it`. -/
def sL (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * I

/-- The rounding `p = a − N`. -/
def pof (N : ℕ) (t : ℝ) : ℝ := aof t - N

/-- The saddle point `2πia`. -/
def sad (t : ℝ) : ℂ := 2 * π * I * (aof t : ℂ)

/-- The prefactor `P = (2πia)^{s−1}·e^{−2πiaN}`. -/
def Pf (N : ℕ) (t : ℝ) : ℂ := sad t ^ (sL t - 1) * exp (-(sad t * N))

/-- `u = e4·w − 2πia` at the top-line point `w = x + iH`. -/
def uof (N : ℕ) (t x : ℝ) : ℂ := e4 * ((x : ℂ) + (cH N : ℂ) * I) - sad t

/-- `Φ(u) = (s−1)·log(1 + u/(2πia)) − a·u − iu²/(4π)`. -/
def Phi (t : ℝ) (u : ℂ) : ℂ :=
  (sL t - 1) * log (1 + u / sad t) - (aof t : ℂ) * u - I * u ^ 2 / (4 * π)

theorem aof_pos {t : ℝ} (ht : 0 < t) : 0 < aof t := Real.sqrt_pos.mpr (by positivity)

theorem sad_ne {t : ℝ} (ht : 0 < t) : sad t ≠ 0 := by
  unfold sad
  have := aof_pos ht
  have : (aof t : ℂ) ≠ 0 := by exact_mod_cast this.ne'
  simp [Real.pi_ne_zero, Complex.I_ne_zero, this]

theorem arg_e4 : arg e4 = π / 4 := by
  rw [← Complex.log_im, log_e4]; simp

theorem im_e4_mul (w : ℂ) : (e4 * w).im = (w.re + w.im) / Real.sqrt 2 := by
  rw [Complex.mul_im, e4_re, e4_im]; ring

/-- `log w = log(e4·w) − iπ/4` for `Re w ≥ 0`, `Im w > 0`. -/
theorem log_w {w : ℂ} (hre : 0 ≤ w.re) (him : 0 < w.im) :
    log w = log (e4 * w) - ((π / 4 : ℝ) : ℂ) * I := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at him; simp at him
  have h1 : 0 ≤ arg w := Complex.arg_nonneg_iff.mpr him.le
  have h2 : arg w ≤ π / 2 := Complex.arg_le_pi_div_two_iff.mpr (Or.inl hre)
  rw [Complex.log_mul e4_ne hw0, log_e4]
  · ring
  · rw [arg_e4]; have := Real.pi_pos; constructor <;> linarith

/-- `log X = log(2πia) + log(1 + (X − 2πia)/(2πia))` for `Im X > 0`. -/
theorem log_X {t : ℝ} (ht : 0 < t) {X : ℂ} (him : 0 < X.im) :
    log X = log (sad t) + log (1 + (X - sad t) / sad t) := by
  have hs := sad_ne ht
  have ha := aof_pos ht
  have hX : X = sad t * (1 + (X - sad t) / sad t) := by field_simp; ring
  have hz : 1 + (X - sad t) / sad t = (-I * X) * ((2 * π * aof t : ℝ) : ℂ)⁻¹ := by
    unfold sad; push_cast
    have : (aof t : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    field_simp
    rw [Complex.I_sq]; ring
  have hre : 0 < (1 + (X - sad t) / sad t).re := by
    rw [hz, ← Complex.ofReal_inv, Complex.re_mul_ofReal]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im]
    have : 0 < (2 * π * aof t)⁻¹ := by positivity
    nlinarith
  have hne : 1 + (X - sad t) / sad t ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have harg1 : arg (sad t) = π / 2 := by
    unfold sad
    rw [show (2 * π * I * (aof t : ℂ)) = ((2 * π * aof t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.arg_real_mul _ (by positivity), Complex.arg_I]
  have harg2 : |arg (1 + (X - sad t) / sad t)| < π / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  conv_lhs => rw [hX]
  rw [Complex.log_mul hs hne]
  rw [harg1]
  have := abs_lt.mp harg2
  have := Real.pi_pos
  constructor <;> linarith

/-- `psi w = den p u`: `e^{e4·w} = e^{2πip}·e^u` since `e^{2πiN} = 1`. -/
theorem psi_eq_den (N : ℕ) (t x : ℝ) :
    psi ((x : ℂ) + (cH N : ℂ) * I) = den (pof N t) (uof N t x) := by
  unfold psi den uof pof sad
  congr 1
  rw [← Complex.exp_add]
  have h : exp (e4 * ((x : ℂ) + (cH N : ℂ) * I))
      = exp (e4 * ((x : ℂ) + (cH N : ℂ) * I)) * exp (-((N : ℂ) * (2 * π * I))) := by
    rw [Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one, mul_one]
  rw [h, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **S4.1.** On the top line the Bose integrand is the Mordell lead times `e^Φ`. -/
theorem bose_factor (N : ℕ) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) :
    q0 N (sL t) ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I)
      = e4 ^ (-(sL t - 1)) * Pf N t * exp (Phi t (uof N t x))
        * (num (pof N t) (uof N t x) / den (pof N t) (uof N t x)) := by
  have hp := sp_pos
  have hH0 : 0 < cH N := by unfold cH; positivity
  set w : ℂ := (x : ℂ) + (cH N : ℂ) * I with hw
  have hwre : w.re = x := by simp [hw]
  have hwim : w.im = cH N := by simp [hw]
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwim; simp at hwim; linarith
  have hXim : 0 < (e4 * w).im := by
    rw [im_e4_mul, hwre, hwim]; exact div_pos (by linarith) sqrt2_pos
  rw [psi_eq_den N t x, ← mul_div_assoc]
  congr 1
  have hlw := log_w (by rw [hwre]; exact hx) (by rw [hwim]; exact hH0)
  have hlX := log_X ht hXim
  have hu : uof N t x = e4 * w - sad t := rfl
  have hs := sad_ne ht
  unfold q0 Pf Phi num pof
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.cpow_def_of_ne_zero hs, e4_cpow, hu, hlw, hlX]
  simp only [← Complex.exp_add]
  congr 1
  unfold sad
  push_cast
  ring

#print axioms bose_factor

/-- The height of the Mordell line through the top line: `h = π(1−2p)/√2`, so `√2h + 2πp = π`. -/
def hof (N : ℕ) (t : ℝ) : ℝ := π * (1 - 2 * pof N t) / Real.sqrt 2

theorem hof_cond (N : ℕ) (t : ℝ) : Real.sqrt 2 * hof N t + 2 * π * pof N t = π := by
  unfold hof; field_simp; ring

/-- The lead integrand `num p u/den p u` at the top-line point `x`. -/
def nd (N : ℕ) (t x : ℝ) : ℂ := num (pof N t) (uof N t x) / den (pof N t) (uof N t x)

theorem cH_sub_hof (N : ℕ) (t : ℝ) : cH N - hof N t = Real.sqrt 2 * π * aof t := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  unfold cH hof pof
  field_simp
  ring_nf
  rw [hs]
  ring

/-- The Mordell line, moved onto the top line: `e4·((x − (H − h)) + h·i) = u(x)`. -/
theorem mordell_line (N : ℕ) (t x : ℝ) :
    e4 * (((x - (cH N - hof N t) : ℝ) : ℂ) + (hof N t : ℂ) * I) = uof N t x := by
  have hc : (((x - (cH N - hof N t) : ℝ) : ℂ) + (hof N t : ℂ) * I)
      = ((x : ℂ) + (cH N : ℂ) * I) - ((Real.sqrt 2 * π : ℝ) : ℂ) * (1 + I) * (aof t : ℂ) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) (cH_sub_hof N t)
    push_cast at this ⊢
    linear_combination (-(1 : ℂ) - I) * this
  rw [hc, mul_sub, ← mul_assoc, e4_mul_shift]
  unfold uof sad; ring

theorem G_top (N : ℕ) (t : ℝ) : G (pof N t) (pof N t) (hof N t) = ∫ x : ℝ, e4 * nd N t x := by
  unfold G
  rw [← integral_sub_right_eq_self _ (cH N - hof N t)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  unfold Fm nd
  rw [mul_div_assoc, mordell_line]

theorem integrable_nd (N : ℕ) (t : ℝ) : Integrable (nd N t) := by
  have hc := hof_cond N t
  have h := (integrable_Fm_line (p := pof N t) (h := hof N t) (by rw [hc]; exact Real.pi_pos)
    (by rw [hc]; linarith [Real.pi_pos]) (pof N t)).comp_sub_right (cH N - hof N t)
  refine (h.div_const e4).congr (Eventually.of_forall fun x => ?_)
  simp only
  unfold Fm nd
  rw [mordell_line]
  field_simp [e4_ne]

theorem Pf_ne (N : ℕ) {t : ℝ} (ht : 0 < t) : Pf N t ≠ 0 := by
  unfold Pf
  rw [Complex.cpow_def_of_ne_zero (sad_ne ht)]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

theorem integrableOn_bose_top (N : ℕ) (hN1 : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => q0 N (sL t) ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I))
      (Ioi 0) := by
  have hp := sp_pos
  have hH0 : 0 < cH N := by unfold cH; positivity
  have hs1 : (sL t).re ≤ 1 := by unfold sL; simp; norm_num
  have ht' : 0 ≤ (sL t).im := by unfold sL; simp; exact ht.le
  have hne : ∀ x : ℝ, ((x : ℂ) + (cH N : ℂ) * I) ≠ 0 := fun x h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hψ : ∀ x : ℝ, psi ((x : ℂ) + (cH N : ℂ) * I) ≠ 0 := fun x => psi_ne_of_im_eq (k := N) (by simp)
  refine ((integrableOn_top N hN1 hs1 ht').add (integrableOn_q0_top_div N hN1 hs1 ht')).congr_fun
    (fun x _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]
  rw [g_split N _ (hne x) (hψ x)]; ring

/-- **S4.1, integrated.** The Bose part of the top line against `P·G(p)`. -/
theorem top_lead (N : ℕ) (hN1 : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    ‖exp (((π / 4 : ℝ) : ℂ) * I * sL t)
        * (∫ x in Ioi (0 : ℝ), q0 N (sL t) ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I))
      - Pf N t * G (pof N t) (pof N t) (hof N t)‖
      ≤ ‖Pf N t‖ * ((∫ x in Ioi (0 : ℝ), ‖exp (Phi t (uof N t x)) - 1‖ * ‖nd N t x‖)
          + ∫ x in Iic (0 : ℝ), ‖nd N t x‖) := by
  set c : ℂ := e4 ^ (-(sL t - 1)) * Pf N t with hc
  have hcne : c ≠ 0 := by
    rw [hc, e4_cpow]; exact mul_ne_zero (Complex.exp_ne_zero _) (Pf_ne N ht)
  have hQ := integrableOn_bose_top N hN1 ht
  have hfac : ∀ x ∈ Ioi (0 : ℝ),
      q0 N (sL t) ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I)
        = c * (exp (Phi t (uof N t x)) * nd N t x) := by
    intro x hx
    rw [bose_factor N ht (le_of_lt hx), hc, nd]; ring
  have hEint : IntegrableOn (fun x : ℝ => exp (Phi t (uof N t x)) * nd N t x) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hQ.const_mul c⁻¹) (fun x hx => ?_) measurableSet_Ioi
    rw [hfac x hx, ← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
  have hnd := integrable_nd N t
  have hQeq : ∫ x in Ioi (0 : ℝ), q0 N (sL t) ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I)
      = c * ∫ x in Ioi (0 : ℝ), exp (Phi t (uof N t x)) * nd N t x := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi hfac
  have he : exp (((π / 4 : ℝ) : ℂ) * I * sL t) * e4 ^ (-(sL t - 1)) = e4 := by
    rw [e4_cpow, ← Complex.exp_add, ← exp_quarter]; congr 1; ring
  have hG : G (pof N t) (pof N t) (hof N t)
      = e4 * ((∫ x in Iic (0 : ℝ), nd N t x) + ∫ x in Ioi (0 : ℝ), nd N t x) := by
    rw [G_top, integral_const_mul, intervalIntegral.integral_Iic_add_Ioi hnd.integrableOn hnd.integrableOn]
  have hsub : (∫ x in Ioi (0 : ℝ), exp (Phi t (uof N t x)) * nd N t x) - ∫ x in Ioi (0 : ℝ), nd N t x
      = ∫ x in Ioi (0 : ℝ), (exp (Phi t (uof N t x)) - 1) * nd N t x := by
    rw [← integral_sub hEint hnd.integrableOn]
    congr 1; funext x; ring
  have hkey : exp (((π / 4 : ℝ) : ℂ) * I * sL t)
        * (∫ x in Ioi (0 : ℝ), q0 N (sL t) ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I))
      - Pf N t * G (pof N t) (pof N t) (hof N t)
      = e4 * Pf N t * ((∫ x in Ioi (0 : ℝ), (exp (Phi t (uof N t x)) - 1) * nd N t x)
          - ∫ x in Iic (0 : ℝ), nd N t x) := by
    rw [hQeq, hG, ← hsub, hc]
    rw [show exp (((π / 4 : ℝ) : ℂ) * I * sL t) * (e4 ^ (-(sL t - 1)) * Pf N t
        * ∫ x in Ioi (0 : ℝ), exp (Phi t (uof N t x)) * nd N t x)
        = (exp (((π / 4 : ℝ) : ℂ) * I * sL t) * e4 ^ (-(sL t - 1))) * Pf N t
          * ∫ x in Ioi (0 : ℝ), exp (Phi t (uof N t x)) * nd N t x by ring, he]
    ring
  rw [hkey, norm_mul, norm_mul, norm_e4, one_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext x; rw [norm_mul]
  · exact norm_integral_le_integral_norm _

#print axioms top_lead

/-! ### S4.2 — the Taylor bound on `Φ` -/

/-- `z = u/(2πia)`. -/
def zof (t : ℝ) (u : ℂ) : ℂ := u / sad t

/-- `t = 2π·a²`. -/
theorem t_eq {t : ℝ} (ht : 0 < t) : (t : ℂ) = 2 * π * (aof t : ℂ) ^ 2 := by
  have h : aof t ^ 2 = t / (2 * π) := Real.sq_sqrt (by positivity)
  have hc := congrArg (fun r : ℝ => (r : ℂ)) h
  push_cast at hc
  rw [hc]; field_simp

theorem Phi_taylor {t : ℝ} (ht : 0 < t) (u : ℂ) :
    Phi t u = -(1 / 2) * log (1 + zof t u)
      + I * t * (log (1 + zof t u) - (zof t u - zof t u ^ 2 / 2)) := by
  have ha : (aof t : ℂ) ≠ 0 := by exact_mod_cast (aof_pos ht).ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold Phi zof sL
  generalize log (1 + u / sad t) = L
  rw [t_eq ht]
  unfold sad
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem logTaylor_one (z : ℂ) : logTaylor 1 z = 0 := by simp [logTaylor]

theorem logTaylor_three (z : ℂ) : logTaylor 3 z = z - z ^ 2 / 2 := by
  simp [logTaylor, Finset.sum_range_succ]; ring

/-- **S4.2.** `‖Φ‖ ≤ ‖z‖/(2(1−‖z‖)) + t‖z‖³/(3(1−‖z‖))` for `‖z‖ < 1`. -/
theorem norm_Phi_le {t : ℝ} (ht : 0 < t) {u : ℂ} (hz : ‖zof t u‖ < 1) :
    ‖Phi t u‖ ≤ ‖zof t u‖ / (2 * (1 - ‖zof t u‖)) + t * ‖zof t u‖ ^ 3 / (3 * (1 - ‖zof t u‖)) := by
  have h0 := Complex.norm_log_sub_logTaylor_le 0 hz
  have h2 := Complex.norm_log_sub_logTaylor_le 2 hz
  rw [zero_add, logTaylor_one, sub_zero] at h0
  rw [show (2 + 1 : ℕ) = 3 from rfl, logTaylor_three] at h2
  have hpos : 0 < 1 - ‖zof t u‖ := by linarith
  rw [Phi_taylor ht]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    have : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    calc 1 / 2 * ‖log (1 + zof t u)‖ ≤ 1 / 2 * (‖zof t u‖ ^ (0 + 1) * (1 - ‖zof t u‖)⁻¹ / (0 + 1)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h0) (by norm_num)
      _ = _ := by field_simp; ring
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    calc t * ‖log (1 + zof t u) - (zof t u - zof t u ^ 2 / 2)‖
        ≤ t * (‖zof t u‖ ^ (2 + 1) * (1 - ‖zof t u‖)⁻¹ / (2 + 1)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h2) ht.le
      _ = _ := by field_simp; ring

/-- `‖e^Φ − 1‖ ≤ γ·e^γ` whenever `‖Φ‖ ≤ γ`. -/
theorem norm_exp_sub_one_le_of {Φ : ℂ} {γ : ℝ} (h : ‖Φ‖ ≤ γ) :
    ‖exp Φ - 1‖ ≤ γ * Real.exp γ := by
  have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp Φ 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one] at h1
  exact h1.trans (mul_le_mul h (Real.exp_le_exp.mpr h) (Real.exp_pos _).le ((norm_nonneg _).trans h))

#print axioms norm_Phi_le
#print axioms norm_exp_sub_one_le_of

/-! ### S4.3 — the envelope of the lead, exactly -/

/-- `u = e4·r + iπ(1−2p)` with `r = x − H`. -/
theorem uof_eq (N : ℕ) (t x : ℝ) :
    uof N t x = e4 * ((x - cH N : ℝ) : ℂ) + I * ((π * (1 - 2 * pof N t) : ℝ) : ℂ) := by
  have h : (x : ℂ) + (cH N : ℂ) * I
      = ((x - cH N : ℝ) : ℂ) + ((Real.sqrt 2 * π : ℝ) : ℂ) * (1 + I) * ((N : ℂ) + 1 / 2) := by
    unfold cH; push_cast; ring
  unfold uof
  rw [h, mul_add, show e4 * (((Real.sqrt 2 * π : ℝ) : ℂ) * (1 + I) * ((N : ℂ) + 1 / 2))
      = (e4 * (((Real.sqrt 2 * π : ℝ) : ℂ) * (1 + I))) * ((N : ℂ) + 1 / 2) by ring, e4_mul_shift]
  unfold sad pof; push_cast; ring

/-- `‖num p u‖ = e^{r(4p−1)/(2√2) − r²/(4π)}`. -/
theorem norm_num_top (N : ℕ) (t x : ℝ) :
    ‖num (pof N t) (uof N t x)‖
      = Real.exp ((x - cH N) * (4 * pof N t - 1) / (2 * Real.sqrt 2) - (x - cH N) ^ 2 / (4 * π)) := by
  rw [uof_eq]
  unfold num
  rw [Complex.norm_exp]
  congr 1
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := sqrt2_pos.ne'
  have hpi := Real.pi_pos
  rw [show (4 * π : ℂ) = ((4 * π : ℝ) : ℂ) by push_cast; ring, div_eq_mul_inv, ← Complex.ofReal_inv]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, pow_two, e4_re, e4_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring_nf
  rw [hs]
  ring

/-- `den p u = −(1 + e^{e4·r})`. -/
theorem den_top (N : ℕ) (t x : ℝ) :
    den (pof N t) (uof N t x) = -(1 + exp (e4 * ((x - cH N : ℝ) : ℂ))) := by
  rw [uof_eq]
  unfold den
  have h : exp (2 * π * I * (pof N t : ℂ)) * exp (I * ((π * (1 - 2 * pof N t) : ℝ) : ℂ)) = -1 := by
    rw [← Complex.exp_add,
      show 2 * π * I * (pof N t : ℂ) + I * ((π * (1 - 2 * pof N t) : ℝ) : ℂ) = π * I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  rw [Complex.exp_add]
  linear_combination exp (e4 * ((x - cH N : ℝ) : ℂ)) * h

/-- `‖1 + e^{e4·r}‖ ≥ 1 − e^{−π/2}` for every real `r`. -/
theorem norm_one_add_exp_e4 (r : ℝ) : 1 - Real.exp (-(π / 2)) ≤ ‖1 + exp (e4 * (r : ℂ))‖ := by
  have hre : (e4 * (r : ℂ)).re = r / Real.sqrt 2 := by
    rw [Complex.re_mul_ofReal, e4_re]; ring
  have him : (e4 * (r : ℂ)).im = r / Real.sqrt 2 := by
    rw [Complex.im_mul_ofReal, e4_im]; ring
  have hE : ‖exp (e4 * (r : ℂ))‖ = Real.exp (r / Real.sqrt 2) := by rw [Complex.norm_exp, hre]
  have hpi := Real.pi_pos
  have he0 := Real.exp_pos (-(π / 2))
  set θ := r / Real.sqrt 2 with hθ
  rcases le_or_gt θ (-(π / 2)) with h1 | h1
  · have := norm_sub_norm_le (1 : ℂ) (-exp (e4 * (r : ℂ)))
    rw [sub_neg_eq_add, norm_neg, hE, norm_one] at this
    have : Real.exp θ ≤ Real.exp (-(π / 2)) := Real.exp_le_exp.mpr h1
    linarith
  rcases le_or_gt (π / 2) θ with h2 | h2
  · have := norm_sub_norm_le (exp (e4 * (r : ℂ))) (-1)
    rw [sub_neg_eq_add, norm_neg, hE, norm_one, add_comm] at this
    have h3 : 1 + π / 2 ≤ Real.exp θ := by
      have := Real.add_one_le_exp θ; linarith
    have := Real.pi_gt_three
    linarith
  · have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨h1.le, h2.le⟩
    have : (1 + exp (e4 * (r : ℂ))).re = 1 + Real.exp θ * Real.cos θ := by
      rw [Complex.add_re, Complex.one_re, Complex.exp_re, hre, him]
    have h4 := Complex.re_le_norm (1 + exp (e4 * (r : ℂ)))
    have : 0 ≤ Real.exp θ * Real.cos θ := mul_nonneg (Real.exp_pos _).le hc
    linarith

/-- The lead integrand, exactly: `‖nd‖ = e^{r(4p−1)/(2√2) − r²/(4π)}/‖1 + e^{e4·r}‖`. -/
theorem norm_nd (N : ℕ) (t x : ℝ) :
    ‖nd N t x‖ = Real.exp ((x - cH N) * (4 * pof N t - 1) / (2 * Real.sqrt 2) - (x - cH N) ^ 2 / (4 * π))
      / ‖1 + exp (e4 * ((x - cH N : ℝ) : ℂ))‖ := by
  unfold nd
  rw [norm_div, norm_num_top, den_top, norm_neg]

#print axioms norm_nd
#print axioms norm_one_add_exp_e4

/-- The floor of the denominator, growing on the right: `‖1 + e^{e4·r}‖ ≥ (1 − e^{−π/2})·e^{max(0,r)/√2}`. -/
theorem norm_one_add_exp_e4' (r : ℝ) :
    (1 - Real.exp (-(π / 2))) * Real.exp (max 0 r / Real.sqrt 2) ≤ ‖1 + exp (e4 * (r : ℂ))‖ := by
  have hre : (e4 * (r : ℂ)).re = r / Real.sqrt 2 := by
    rw [Complex.re_mul_ofReal, e4_re]; ring
  have him : (e4 * (r : ℂ)).im = r / Real.sqrt 2 := by
    rw [Complex.im_mul_ofReal, e4_im]; ring
  have hE : ‖exp (e4 * (r : ℂ))‖ = Real.exp (r / Real.sqrt 2) := by rw [Complex.norm_exp, hre]
  have hpi := Real.pi_pos
  have h3 := Real.pi_gt_three
  have he0 := Real.exp_pos (-(π / 2))
  have hd0 : 0 ≤ 1 - Real.exp (-(π / 2)) := by
    have : Real.exp (-(π / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  rcases le_or_gt r 0 with hr | hr
  · rw [max_eq_left hr, zero_div, Real.exp_zero, mul_one]
    exact norm_one_add_exp_e4 r
  rw [max_eq_right hr.le]
  set θ := r / Real.sqrt 2 with hθ
  have hθ0 : 0 < θ := div_pos hr sqrt2_pos
  rcases le_or_gt (π / 2) θ with h2 | h2
  · have := norm_sub_norm_le (exp (e4 * (r : ℂ))) (-1)
    rw [sub_neg_eq_add, norm_neg, hE, norm_one, add_comm] at this
    have hx : Real.exp θ * Real.exp (-(π / 2)) ≥ 1 := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    nlinarith
  · -- rotate by `e^{−iθ}`: `Re(e^{−iθ}(1 + e^{θ+iθ})) = cos θ + e^θ`
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h2.le⟩
    have hrot : ‖1 + exp (e4 * (r : ℂ))‖ = ‖exp (-(θ * I)) * (1 + exp (e4 * (r : ℂ)))‖ := by
      rw [norm_mul, Complex.norm_exp]; simp
    have hval : (exp (-(θ * I)) * (1 + exp (e4 * (r : ℂ)))).re = Real.cos θ + Real.exp θ := by
      have he : e4 * (r : ℂ) = (θ : ℂ) + θ * I := by
        apply Complex.ext <;> simp [hre, him]
      rw [mul_add, mul_one, he, ← Complex.exp_add,
        show -(↑θ * I) + (↑θ + ↑θ * I) = (θ : ℂ) by ring, Complex.add_re, ← Complex.ofReal_exp,
        Complex.ofReal_re, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have h4 := Complex.re_le_norm (exp (-(θ * I)) * (1 + exp (e4 * (r : ℂ))))
    rw [hval, ← hrot] at h4
    have : (1 - Real.exp (-(π / 2))) * Real.exp θ ≤ Real.exp θ := by
      have := Real.exp_pos θ; nlinarith
    linarith

#print axioms norm_one_add_exp_e4'

/-! ### S4.4 — the far side: the exponent is concave, so it sits under its tangents -/

/-- The far-side exponent `f(r) = t·arctan(r/(2H + r)) − N·r/√2`. -/
def fF (N : ℕ) (t r : ℝ) : ℝ := t * Real.arctan (r / (2 * cH N + r)) - N * r / Real.sqrt 2

/-- Its slope, `t·H/((r + H)² + H²) − N/√2`. -/
def fF' (N : ℕ) (t r : ℝ) : ℝ := t * (cH N / ((r + cH N) ^ 2 + cH N ^ 2)) - N / Real.sqrt 2

theorem cH_pos (N : ℕ) : 0 < cH N := by have := sp_pos; unfold cH; positivity

theorem hasDerivAt_fF (N : ℕ) (t : ℝ) {r : ℝ} (hr : -cH N ≤ r) :
    HasDerivAt (fF N t) (fF' N t r) r := by
  have hH := cH_pos N
  have hne : 2 * cH N + r ≠ 0 := by linarith
  have h1 : HasDerivAt (fun r : ℝ => r / (2 * cH N + r))
      ((1 * (2 * cH N + r) - r * 1) / (2 * cH N + r) ^ 2) r :=
    (hasDerivAt_id r).div ((hasDerivAt_id r).const_add (2 * cH N)) hne
  have h2 := ((Real.hasDerivAt_arctan (r / (2 * cH N + r))).comp r h1).const_mul t
  have h3 := ((hasDerivAt_id r).const_mul (N : ℝ)).div_const (Real.sqrt 2)
  have h4 := h2.sub h3
  refine h4.congr_deriv ?_
  have hq : (r + cH N) ^ 2 + cH N ^ 2 ≠ 0 := by positivity
  have hk : 1 / (1 + (r / (2 * cH N + r)) ^ 2) * ((1 * (2 * cH N + r) - r * 1) / (2 * cH N + r) ^ 2)
      = cH N / ((r + cH N) ^ 2 + cH N ^ 2) := by
    field_simp
    ring
  unfold fF'
  rw [hk]; ring

theorem fF'_anti (N : ℕ) {t : ℝ} (ht : 0 ≤ t) {r r' : ℝ} (hr : -cH N ≤ r) (hrr : r ≤ r') :
    fF' N t r' ≤ fF' N t r := by
  have hH := cH_pos N
  unfold fF'
  have hq : 0 < (r + cH N) ^ 2 + cH N ^ 2 := by positivity
  have hsq : (r + cH N) ^ 2 ≤ (r' + cH N) ^ 2 := by nlinarith
  have : cH N / ((r' + cH N) ^ 2 + cH N ^ 2) ≤ cH N / ((r + cH N) ^ 2 + cH N ^ 2) :=
    div_le_div_of_nonneg_left hH.le hq (by linarith)
  nlinarith

/-- **S4.4, the tangent.** For `r, r₀ ≥ −H`: `f(r) ≤ f(r₀) + f'(r₀)·(r − r₀)`. -/
theorem fF_tangent (N : ℕ) {t : ℝ} (ht : 0 ≤ t) {r0 r : ℝ} (h0 : -cH N ≤ r0) (hr : -cH N ≤ r) :
    fF N t r ≤ fF N t r0 + fF' N t r0 * (r - r0) := by
  set g : ℝ → ℝ := fun x => fF N t x - fF' N t r0 * x with hg
  have hgd : ∀ x, -cH N ≤ x → HasDerivAt g (fF' N t x - fF' N t r0) x := fun x hx =>
    (hasDerivAt_fF N t hx).sub ((hasDerivAt_id x).const_mul _) |>.congr_deriv (by simp)
  have hcont : ContinuousOn g (Ici (-cH N)) := fun x hx => (hgd x hx).continuousAt.continuousWithinAt
  suffices g r ≤ g r0 by simp only [hg] at this; linarith
  rcases le_total r0 r with h | h
  · have hanti : AntitoneOn g (Ici r0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici r0) (hcont.mono (Ici_subset_Ici.mpr h0))
      · intro x hx; rw [interior_Ici] at hx
        exact (hgd x (by linarith [hx.out])).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Ici] at hx
        rw [(hgd x (by linarith [hx.out])).deriv]
        linarith [fF'_anti N ht h0 (le_of_lt hx.out)]
    exact hanti self_mem_Ici h h
  · have hmono : MonotoneOn g (Icc (-cH N) r0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcont.mono Icc_subset_Ici_self)
      · intro x hx; rw [interior_Icc] at hx
        exact (hgd x hx.1.le).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        rw [(hgd x hx.1.le).deriv]
        linarith [fF'_anti N ht hx.1.le hx.2.le]
    exact hmono ⟨hr, h⟩ ⟨h0, le_rfl⟩ h

#print axioms fF_tangent

/-! ### S4 second order — `e^Φ − 1 = Φ1 + R2`, `Φ1 = −z/2 + itz³/3` -/

/-- The first-order part of `Φ`. -/
def Phi1 (t : ℝ) (u : ℂ) : ℂ := -(zof t u) / 2 + I * t * zof t u ^ 3 / 3

theorem logTaylor_two (z : ℂ) : logTaylor 2 z = z := by
  simp [logTaylor, Finset.sum_range_succ]

theorem logTaylor_four (z : ℂ) : logTaylor 4 z = z - z ^ 2 / 2 + z ^ 3 / 3 := by
  simp [logTaylor, Finset.sum_range_succ]; ring

/-- `‖Φ − Φ1‖ ≤ ‖z‖²/(4(1−‖z‖)) + t‖z‖⁴/(4(1−‖z‖))` for `‖z‖ < 1`. -/
theorem norm_Phi_sub_Phi1_le {t : ℝ} (ht : 0 < t) {u : ℂ} (hz : ‖zof t u‖ < 1) :
    ‖Phi t u - Phi1 t u‖
      ≤ ‖zof t u‖ ^ 2 / (4 * (1 - ‖zof t u‖)) + t * ‖zof t u‖ ^ 4 / (4 * (1 - ‖zof t u‖)) := by
  have h1 := Complex.norm_log_sub_logTaylor_le 1 hz
  have h3 := Complex.norm_log_sub_logTaylor_le 3 hz
  rw [show (1 + 1 : ℕ) = 2 from rfl, logTaylor_two] at h1
  rw [show (3 + 1 : ℕ) = 4 from rfl, logTaylor_four] at h3
  have hpos : 0 < 1 - ‖zof t u‖ := by linarith
  have he : Phi t u - Phi1 t u = -(1 / 2) * (log (1 + zof t u) - zof t u)
      + I * t * (log (1 + zof t u) - (zof t u - zof t u ^ 2 / 2 + zof t u ^ 3 / 3)) := by
    rw [Phi_taylor ht]; unfold Phi1; ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    have : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    calc 1 / 2 * ‖log (1 + zof t u) - zof t u‖
        ≤ 1 / 2 * (‖zof t u‖ ^ (1 + 1) * (1 - ‖zof t u‖)⁻¹ / (1 + 1)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by norm_num)
      _ = _ := by field_simp; ring
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    calc t * ‖log (1 + zof t u) - (zof t u - zof t u ^ 2 / 2 + zof t u ^ 3 / 3)‖
        ≤ t * (‖zof t u‖ ^ (3 + 1) * (1 - ‖zof t u‖)⁻¹ / (3 + 1)) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h3) ht.le
      _ = _ := by field_simp; ring

/-- `e^γ − 1 − γ ≤ (γ²/2)·e^γ` for `γ ≥ 0`. -/
theorem real_exp_sub_one_sub_le {γ : ℝ} (hγ : 0 ≤ γ) :
    Real.exp γ - 1 - γ ≤ γ ^ 2 / 2 * Real.exp γ := by
  -- `H(x) = x²/2 − 1 + (1 + x)e^{−x}` is monotone on `[0, ∞)`: `H' = x(1 − e^{−x}) ≥ 0`
  set H : ℝ → ℝ := fun x => x ^ 2 / 2 - 1 + (1 + x) * Real.exp (-x) with hH
  have hd : ∀ x, HasDerivAt H (x * (1 - Real.exp (-x))) x := by
    intro x
    have h1 := ((hasDerivAt_id x).pow 2).div_const 2
    have h2 := ((hasDerivAt_id x).const_add 1).mul ((hasDerivAt_neg x).exp)
    have h3 := (h1.sub_const 1).add h2
    refine h3.congr_deriv ?_
    simp; ring
  have hmono : MonotoneOn H (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    · intro x _; exact (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.out])
      exact mul_nonneg (le_of_lt hx.out) (by linarith)
  have h0 := hmono self_mem_Ici hγ hγ
  simp only [hH] at h0
  simp at h0
  have hpos := Real.exp_pos γ
  have hinv : Real.exp (-γ) * Real.exp γ = 1 := by rw [← Real.exp_add]; simp
  nlinarith [h0, hinv]

/-- `‖e^Φ − 1 − Φ‖ ≤ (γ²/2)·e^γ` whenever `‖Φ‖ ≤ γ`. -/
theorem norm_exp_sub_one_sub_le_of {Φ : ℂ} {γ : ℝ} (h : ‖Φ‖ ≤ γ) :
    ‖exp Φ - 1 - Φ‖ ≤ γ ^ 2 / 2 * Real.exp γ := by
  have h1 := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum Φ 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add] at h1
  have h2 := real_exp_sub_one_sub_le (norm_nonneg Φ)
  have h3 : ‖Φ‖ ^ 2 / 2 * Real.exp ‖Φ‖ ≤ γ ^ 2 / 2 * Real.exp γ := by
    have := norm_nonneg Φ
    apply mul_le_mul _ (Real.exp_le_exp.mpr h) (Real.exp_pos _).le (by positivity)
    have : ‖Φ‖ ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ this h 2
    linarith
  calc ‖exp Φ - 1 - Φ‖ = ‖exp Φ - (1 + Φ)‖ := by ring_nf
    _ ≤ Real.exp ‖Φ‖ - (1 + ‖Φ‖) := h1
    _ ≤ _ := by linarith

/-- **The second-order pointwise bound.** With `γ` the S4.2 bound on `‖Φ‖` and `δ` the bound on `‖Φ − Φ1‖`:
`‖e^Φ − 1 − Φ1‖ ≤ (γ²/2)e^γ + δ`. -/
theorem norm_second_le {t : ℝ} (ht : 0 < t) {u : ℂ} (hz : ‖zof t u‖ < 1) :
    ‖exp (Phi t u) - 1 - Phi1 t u‖
      ≤ (‖zof t u‖ / (2 * (1 - ‖zof t u‖)) + t * ‖zof t u‖ ^ 3 / (3 * (1 - ‖zof t u‖))) ^ 2 / 2
          * Real.exp (‖zof t u‖ / (2 * (1 - ‖zof t u‖)) + t * ‖zof t u‖ ^ 3 / (3 * (1 - ‖zof t u‖)))
        + (‖zof t u‖ ^ 2 / (4 * (1 - ‖zof t u‖)) + t * ‖zof t u‖ ^ 4 / (4 * (1 - ‖zof t u‖))) := by
  have e : exp (Phi t u) - 1 - Phi1 t u = (exp (Phi t u) - 1 - Phi t u) + (Phi t u - Phi1 t u) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_exp_sub_one_sub_le_of (norm_Phi_le ht hz))
    (norm_Phi_sub_Phi1_le ht hz))

#print axioms norm_second_le

/-! ### S4.4 — the far side, exactly: `‖e^Φ·num‖ = √(2πa/‖w‖)·e^{f(x − H)}` -/

theorem arg_top (N : ℕ) {x : ℝ} (hx : 0 < x) :
    arg ((x : ℂ) + (cH N : ℂ) * I) = Real.arctan (cH N / x) := by
  set w : ℂ := (x : ℂ) + (cH N : ℂ) * I with hw
  have hre : w.re = x := by simp [hw]
  have him : w.im = cH N := by simp [hw]
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hre]; exact hx))
  have h1 := abs_lt.mp h
  rw [show cH N / x = Real.tan (arg w) by rw [Complex.tan_arg, hre, him]]
  exact (Real.arctan_tan h1.1 h1.2).symm

theorem quarter_sub_arg (N : ℕ) {x : ℝ} (hx : 0 < x) :
    π / 4 - arg ((x : ℂ) + (cH N : ℂ) * I)
      = Real.arctan ((x - cH N) / (2 * cH N + (x - cH N))) := by
  have hH := cH_pos N
  rw [arg_top N hx]
  have hxH : 0 < x + cH N := by linarith
  have hprod : cH N / x * ((x - cH N) / (2 * cH N + (x - cH N))) < 1 := by
    rw [show 2 * cH N + (x - cH N) = x + cH N by ring, div_mul_div_comm, div_lt_one (by positivity)]
    nlinarith
  have hadd := Real.arctan_add hprod
  have hone : (cH N / x + (x - cH N) / (2 * cH N + (x - cH N)))
      / (1 - cH N / x * ((x - cH N) / (2 * cH N + (x - cH N)))) = 1 := by
    rw [show 2 * cH N + (x - cH N) = x + cH N by ring]
    have hd : x * (x + cH N) - cH N * (x - cH N) ≠ 0 := by nlinarith
    field_simp
    ring
  rw [hone, Real.arctan_one] at hadd
  linarith

theorem expPhi_num (N : ℕ) (t : ℝ) (u : ℂ) :
    exp (Phi t u) * num (pof N t) u = exp ((sL t - 1) * log (1 + zof t u) - (N : ℂ) * u) := by
  unfold num
  rw [← Complex.exp_add]
  congr 1
  unfold Phi zof pof
  push_cast
  ring

theorem log_sad {t : ℝ} (ht : 0 < t) :
    log (sad t) = ((Real.log (2 * π * aof t) : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by
  have ha := aof_pos ht
  unfold sad
  rw [show (2 * π * I * (aof t : ℂ)) = ((2 * π * aof t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.log_ofReal_mul (by positivity) Complex.I_ne_zero, Complex.log_I]
  push_cast; ring

/-- **S4.4, exact.** On the top line (`x > 0`): `‖e^Φ·num‖ = √(2πa/‖w‖)·e^{f(x − H)}`. -/
theorem norm_expPhi_num (N : ℕ) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 < x) :
    ‖exp (Phi t (uof N t x)) * num (pof N t) (uof N t x)‖
      = Real.sqrt (2 * π * aof t / ‖(x : ℂ) + (cH N : ℂ) * I‖) * Real.exp (fF N t (x - cH N)) := by
  have hH := cH_pos N
  have ha := aof_pos ht
  set w : ℂ := (x : ℂ) + (cH N : ℂ) * I with hw
  have hwre : w.re = x := by simp [hw]
  have hwim : w.im = cH N := by simp [hw]
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwim; simp at hwim; linarith
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hXim : 0 < (e4 * w).im := by
    rw [im_e4_mul, hwre, hwim]; exact div_pos (by linarith) sqrt2_pos
  -- `log(1 + z) = log w + iπ/4 − log(2πia)`
  have hz : zof t (uof N t x) = (e4 * w - sad t) / sad t := rfl
  have hL : log (1 + zof t (uof N t x))
      = log w + ((π / 4 : ℝ) : ℂ) * I - log (sad t) := by
    have h1 := log_X ht hXim
    have h2 := log_w (by rw [hwre]; exact hx.le) (by rw [hwim]; exact hH)
    rw [hz]; linear_combination -h1 - h2
  have hLre : (log (1 + zof t (uof N t x))).re = Real.log ‖w‖ - Real.log (2 * π * aof t) := by
    rw [hL, log_sad ht]; simp [Complex.log_re]
  have hLim : (log (1 + zof t (uof N t x))).im = arg w - π / 4 := by
    rw [hL, log_sad ht]; simp [Complex.log_im]; ring
  have hure : (uof N t x).re = (x - cH N) / Real.sqrt 2 := by
    unfold uof sad
    rw [Complex.sub_re, re_e4_mul, hwre, hwim]
    simp
  rw [expPhi_num, Complex.norm_exp]
  have hre : ((sL t - 1) * log (1 + zof t (uof N t x)) - (N : ℂ) * uof N t x).re
      = -(1 / 2) * (Real.log ‖w‖ - Real.log (2 * π * aof t)) + t * (π / 4 - arg w)
        - N * ((x - cH N) / Real.sqrt 2) := by
    have hNu : ((N : ℂ) * uof N t x).re = N * (uof N t x).re := by simp
    have hs1 : (sL t - 1).re = -(1 / 2) := by unfold sL; simp; norm_num
    have hs2 : (sL t - 1).im = t := by unfold sL; simp
    rw [Complex.sub_re, Complex.mul_re, hLre, hLim, hNu, hure, hs1, hs2]
    ring
  rw [hre, quarter_sub_arg N hx]
  unfold fF
  rw [show -(1 / 2) * (Real.log ‖w‖ - Real.log (2 * π * aof t))
        + t * Real.arctan ((x - cH N) / (2 * cH N + (x - cH N))) - N * ((x - cH N) / Real.sqrt 2)
      = (Real.log (2 * π * aof t / ‖w‖)) / 2
        + (t * Real.arctan ((x - cH N) / (2 * cH N + (x - cH N))) - N * (x - cH N) / Real.sqrt 2) by
      rw [Real.log_div (by positivity) hnw.ne']; ring,
    Real.exp_add]
  congr 1
  have hv : 0 < 2 * π * aof t / ‖w‖ := by positivity
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq hv.le (Real.exp_pos _).le, ← Real.exp_add, add_halves,
    Real.exp_log hv]

#print axioms norm_expPhi_num

end

end RSCSaddle
