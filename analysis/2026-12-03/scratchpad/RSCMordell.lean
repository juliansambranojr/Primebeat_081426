import RSCLine
import Stage3.BandTrunc

/-!
RSCMordell — stage S1 of `lean_stage3/design/rs_correction.md`: the closed form of the integral that gives the
Riemann–Siegel rounding term,

  `∫ e^{pu + iu²/(4π)} / (e^{2πip}eᵘ − 1) du = 2π · c0(p) · e^{−iπ(p² + 5/8)}`

along a line at angle π/4 between the poles `−2πip` and `2πi(1−p)`.

Coordinates: `u = e4 · w`, `e4 = (1 + i)/√2`, and the line is `w = x + h·i`, `x ∈ ℝ`.
-/

namespace RSCMordell

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

/-- The unit at angle π/4. -/
def e4 : ℂ := (1 + I) / (Real.sqrt 2 : ℂ)

theorem sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem sqrt2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

theorem e4_sq : e4 ^ 2 = I := by
  unfold e4
  rw [div_pow, sqrt2_sq]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem e4_ne : e4 ≠ 0 := by
  intro h
  have := e4_sq
  rw [h] at this
  simp at this
  exact Complex.I_ne_zero this.symm

theorem I_cube : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring

theorem I_four : I ^ 4 = 1 := Complex.I_pow_four

/-- The numerator `e^{αu + iu²/(4π)}`. -/
def num (α : ℝ) (u : ℂ) : ℂ := exp (α * u + I * u ^ 2 / (4 * π))

/-- The denominator `e^{2πip}eᵘ − 1`. -/
def den (p : ℝ) (u : ℂ) : ℂ := exp (2 * π * I * p) * exp u - 1

/-- The Gaussian along the line `w = x + h·i`, in the variable `u = e4·w`. -/
theorem gauss_line (α h : ℝ) :
    ∫ x : ℝ, e4 * num α (e4 * ((x : ℂ) + h * I)) = 2 * π * e4 * exp (π * I * α ^ 2) := by
  have hb : (-(1 / (4 * π)) : ℂ).re < 0 := by
    have : (-(1 / (4 * π)) : ℂ) = ((-(1 / (4 * π)) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
    have : 0 < 1 / (4 * π) := by positivity
    linarith
  have hexp : ∀ x : ℝ, num α (e4 * ((x : ℂ) + h * I))
      = cexp (-(1 / (4 * π)) * (x : ℂ) ^ 2 + (α * e4 - h * I / (2 * π)) * x
          + (α * e4 * h * I + h ^ 2 / (4 * π))) := by
    intro x
    unfold num
    congr 1
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [mul_pow, e4_sq]
    field_simp
    ring_nf
    simp only [Complex.I_sq, I_cube, I_four]
    ring
  simp_rw [hexp]
  rw [integral_const_mul, integral_cexp_quadratic hb]
  have h4 : (π : ℂ) / -(-(1 / (4 * π))) = ((2 * π : ℝ) : ℂ) ^ 2 := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp; ring
  have hsq : (((2 * π : ℝ) : ℂ) ^ 2) ^ (1 / 2 : ℂ) = ((2 * π : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  rw [h4, hsq]
  have hd : (α * e4 * h * I + h ^ 2 / (4 * π) : ℂ) - (α * e4 - h * I / (2 * π)) ^ 2 / (4 * -(1 / (4 * π)))
      = π * I * α ^ 2 := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring_nf
    simp only [e4_sq, Complex.I_sq]
    ring_nf
  rw [hd]
  push_cast
  ring

#print axioms gauss_line

/-- The integrand in the rotated coordinate `w`, with `u = e4·w`. -/
def Fm (p α : ℝ) (w : ℂ) : ℂ := e4 * num α (e4 * w) / den p (e4 * w)

/-- The integral along the horizontal line at height `h`. -/
def G (p α h : ℝ) : ℂ := ∫ x : ℝ, Fm p α ((x : ℂ) + h * I)

theorem e4_re : e4.re = 1 / Real.sqrt 2 := by
  unfold e4
  rw [show ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) from rfl, Complex.div_ofReal_re]
  simp

theorem e4_im : e4.im = 1 / Real.sqrt 2 := by
  unfold e4
  rw [Complex.div_ofReal_im]
  simp

theorem norm_e4 : ‖e4‖ = 1 := by
  have h := e4_sq
  have : ‖e4‖ ^ 2 = 1 := by rw [← norm_pow, h, Complex.norm_I]
  have h0 : 0 ≤ ‖e4‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖e4‖ - 1), sq_nonneg (‖e4‖ + 1)]

theorem re_e4_mul (w : ℂ) : (e4 * w).re = (w.re - w.im) / Real.sqrt 2 := by
  rw [Complex.mul_re, e4_re, e4_im]; ring

theorem norm_num_e4 (α : ℝ) (w : ℂ) :
    ‖num α (e4 * w)‖ = Real.exp (α * ((w.re - w.im) / Real.sqrt 2) - (w.re ^ 2 - w.im ^ 2) / (4 * π)) := by
  unfold num
  rw [Complex.norm_exp]
  congr 1
  have hsq : I * (e4 * w) ^ 2 = -(w ^ 2) := by
    rw [mul_pow, e4_sq, ← mul_assoc, Complex.I_mul_I]; ring
  rw [mul_div_assoc', hsq, Complex.add_re, Complex.re_ofReal_mul, re_e4_mul]
  have : (-(w ^ 2) / (4 * (π : ℂ))).re = -(w.re ^ 2 - w.im ^ 2) / (4 * π) := by
    rw [show (4 * (π : ℂ)) = ((4 * π : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    simp [sq, Complex.mul_re]
  rw [this]; ring

/-- Far from the imaginary axis of `u` the denominator is at least `1/2`. -/
theorem den_ge_half (p : ℝ) {u : ℂ} (hu : 1 ≤ |u.re|) : 1 / 2 ≤ ‖den p u‖ := by
  unfold den
  have hn : ‖exp (2 * π * I * p) * exp u‖ = Real.exp u.re := by
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    simp
  have h1 := norm_sub_norm_le (exp (2 * π * I * p) * exp u) 1
  rw [hn, norm_one] at h1
  have h2 := abs_sub_abs_le_abs_sub (Real.exp u.re) 1
  rcases le_abs'.mp hu with h | h
  · have : Real.exp u.re ≤ Real.exp (-1) := Real.exp_le_exp.mpr h
    have he : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have : |Real.exp u.re - 1| = 1 - Real.exp u.re := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have h3 := norm_sub_norm_le (1 : ℂ) (exp (2 * π * I * p) * exp u)
    rw [norm_one, hn, norm_sub_rev] at h3
    linarith
  · have : Real.exp 1 ≤ Real.exp u.re := Real.exp_le_exp.mpr h
    have := Real.add_one_le_exp (1 : ℝ)
    linarith

/-- The zeros of the denominator: `e^{2πip}eᵘ = 1` exactly when `u = 2πi(k − p)`. -/
theorem den_eq_zero_iff (p : ℝ) (u : ℂ) :
    den p u = 0 ↔ ∃ k : ℤ, u = 2 * π * I * ((k : ℂ) - p) := by
  unfold den
  rw [sub_eq_zero, ← Complex.exp_add, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by linear_combination hn⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩

theorem fm_shift_num (α : ℝ) (u : ℂ) :
    num α (u + 2 * π * I) = -exp (2 * π * I * α) * num (α - 1) u := by
  unfold num
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show -exp (2 * π * I * α) = exp (-(π * I)) * exp (2 * π * I * α) by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; ring, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_sq, I_cube]
  ring

theorem den_shift (p : ℝ) (u : ℂ) : den p (u + 2 * π * I) = den p u := by
  unfold den
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem num_succ (α : ℝ) (u : ℂ) : num (α + 1) u = num α u * exp u := by
  unfold num
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Relation (i), pointwise: `e^{2πip}·F(α+1) − F(α)` is the Gaussian. -/
theorem fm_rel_i (p α : ℝ) {w : ℂ} (hw : den p (e4 * w) ≠ 0) :
    exp (2 * π * I * p) * Fm p (α + 1) w - Fm p α w = e4 * num α (e4 * w) := by
  unfold Fm
  rw [num_succ]
  field_simp
  unfold den
  ring

/-- The shift `w ↦ w + √2π(1+i)` is `u ↦ u + 2πi`. -/
theorem e4_mul_shift : e4 * ((Real.sqrt 2 * π : ℝ) * (1 + I)) = 2 * π * I := by
  unfold e4
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem fm_shift (p α : ℝ) (w : ℂ) :
    Fm p α (w + (Real.sqrt 2 * π : ℝ) * (1 + I)) = -exp (2 * π * I * α) * Fm p (α - 1) w := by
  unfold Fm
  rw [mul_add, e4_mul_shift, fm_shift_num, den_shift]
  ring

#print axioms fm_shift
#print axioms fm_rel_i
#print axioms den_ge_half

theorem sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

/-- The numerator on the line, as a Gaussian in `x`. -/
theorem num_line (α h x : ℝ) : num α (e4 * ((x : ℂ) + h * I))
    = cexp (-(1 / (4 * π)) * (x : ℂ) ^ 2 + (α * e4 - h * I / (2 * π)) * x
        + (α * e4 * h * I + h ^ 2 / (4 * π))) := by
  unfold num
  congr 1
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [mul_pow, e4_sq]
  field_simp
  ring_nf
  simp only [Complex.I_sq, I_cube, I_four]
  ring

theorem hb_neg : (-(1 / (4 * π)) : ℂ).re < 0 := by
  have : (-(1 / (4 * π)) : ℂ) = ((-(1 / (4 * π)) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]
  have : 0 < 1 / (4 * π) := by positivity
  linarith

theorem integrable_num_line (α h : ℝ) : Integrable (fun x : ℝ => num α (e4 * ((x : ℂ) + h * I))) := by
  simp_rw [num_line]
  exact integrable_cexp_quadratic' hb_neg _ _

/-- On the line, the denominator has no zero when `0 < √2·h + 2πp < 2π`. -/
theorem den_ne_line {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (x : ℝ) : den p (e4 * ((x : ℂ) + h * I)) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := (den_eq_zero_iff p _).mp h0
  have hre := congrArg Complex.re hk
  have him := congrArg Complex.im hk
  rw [re_e4_mul] at hre
  rw [Complex.mul_im, e4_re, e4_im] at him
  simp at hre him
  have hx : x = h := by linarith [hre]
  subst hx
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have him' : Real.sqrt 2 * x = 2 * π * (k - p) := by
    have e : (Real.sqrt 2)⁻¹ * x + (Real.sqrt 2)⁻¹ * x = Real.sqrt 2 * x := by
      field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
    linarith
  have hk1 : (0 : ℝ) < k := by
    have : 0 < 2 * π * (k : ℝ) := by nlinarith [Real.pi_pos]
    exact pos_of_mul_pos_right this (by positivity)
  have hk2 : (k : ℝ) < 1 := by
    have : 2 * π * (k : ℝ) < 2 * π * 1 := by nlinarith [Real.pi_pos]
    exact lt_of_mul_lt_mul_left this (by positivity)
  have : (0 : ℤ) < k := by exact_mod_cast hk1
  have : k < (1 : ℤ) := by exact_mod_cast hk2
  omega

theorem continuous_line (h : ℝ) : Continuous (fun x : ℝ => (x : ℂ) + h * I) := by fun_prop

theorem continuous_num (α : ℝ) : Continuous (num α) := by unfold num; fun_prop

theorem continuous_den (p : ℝ) : Continuous (den p) := by unfold den; fun_prop

/-- A uniform lower bound for the denominator on the line. -/
theorem den_lower_line {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) :
    ∃ δ > 0, ∀ x : ℝ, δ ≤ ‖den p (e4 * ((x : ℂ) + h * I))‖ := by
  set g : ℝ → ℝ := fun x => ‖den p (e4 * ((x : ℂ) + h * I))‖ with hg
  have gc : Continuous g := by
    have : Continuous (fun x : ℝ => den p (e4 * ((x : ℂ) + h * I))) :=
      (continuous_den p).comp (continuous_const.mul (continuous_line h))
    exact continuous_norm.comp this
  obtain ⟨x0, hx0, hmin⟩ := (isCompact_Icc (a := h - 2) (b := h + 2)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith)) gc.continuousOn
  have hm : 0 < g x0 := norm_pos_iff.mpr (den_ne_line hh1 hh2 x0)
  refine ⟨min (g x0) (1 / 2), lt_min hm (by norm_num), fun x => ?_⟩
  by_cases hx : x ∈ Icc (h - 2) (h + 2)
  · exact (min_le_left _ _).trans (hmin hx)
  · refine (min_le_right _ _).trans (den_ge_half p ?_)
    rw [re_e4_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    simp only [mem_Icc, not_and_or, not_le] at hx
    have hs2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_div, abs_of_pos sqrt2_pos, le_div_iff₀ sqrt2_pos, one_mul]
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

theorem continuous_Fm_line {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (α : ℝ) :
    Continuous (fun x : ℝ => Fm p α ((x : ℂ) + h * I)) := by
  unfold Fm
  refine Continuous.div ?_ ?_ (den_ne_line hh1 hh2)
  · exact continuous_const.mul ((continuous_num α).comp (continuous_const.mul (continuous_line h)))
  · exact (continuous_den p).comp (continuous_const.mul (continuous_line h))

theorem integrable_Fm_line {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (α : ℝ) :
    Integrable (fun x : ℝ => Fm p α ((x : ℂ) + h * I)) := by
  obtain ⟨δ, hδ, hlow⟩ := den_lower_line hh1 hh2
  refine Integrable.mono' ((integrable_num_line α h).norm.div_const δ)
    (continuous_Fm_line hh1 hh2 α).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  unfold Fm
  rw [norm_div, norm_mul, norm_e4, one_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hlow x)

/-- **Relation (i)**: `e^{2πip}·G(α+1) − G(α) = 2π·e4·e^{πiα²}`. -/
theorem G_rel_i {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (α : ℝ) :
    exp (2 * π * I * p) * G p (α + 1) h - G p α h = 2 * π * e4 * exp (π * I * α ^ 2) := by
  unfold G
  rw [← integral_const_mul, ← integral_sub ((integrable_Fm_line hh1 hh2 _).const_mul _)
    (integrable_Fm_line hh1 hh2 _), ← gauss_line α h]
  congr 1
  funext x
  exact fm_rel_i p α (den_ne_line hh1 hh2 x)

/-- **Relation (ii), the shift**: `G(α, h + √2π) = −e^{2πiα}·G(α−1, h)`. -/
theorem G_shift (p α h : ℝ) :
    G p α (h + Real.sqrt 2 * π) = -exp (2 * π * I * α) * G p (α - 1) h := by
  unfold G
  rw [← integral_const_mul, ← integral_add_right_eq_self _ (Real.sqrt 2 * π)]
  congr 1
  funext x
  rw [← fm_shift]
  congr 1
  push_cast
  ring

#print axioms G_rel_i
#print axioms G_shift

theorem differentiable_phi (α : ℝ) : Differentiable ℂ (fun w : ℂ => e4 * num α (e4 * w)) := by
  unfold num; fun_prop

theorem differentiable_psi (p : ℝ) : Differentiable ℂ (fun w : ℂ => den p (e4 * w)) := by
  unfold den; fun_prop

theorem hasDerivAt_psi (p : ℝ) (w : ℂ) :
    HasDerivAt (fun w : ℂ => den p (e4 * w)) (exp (2 * π * I * p) * exp (e4 * w) * e4) w := by
  unfold den
  have h1 : HasDerivAt (fun w : ℂ => e4 * w) e4 w := by
    simpa using (hasDerivAt_id w).const_mul e4
  have h2 := (h1.cexp).const_mul (exp (2 * π * I * p))
  have h3 := h2.sub_const 1
  rw [show cexp (2 * ↑π * I * ↑p) * cexp (e4 * w) * e4 = cexp (2 * ↑π * I * ↑p) * (cexp (e4 * w) * e4) by
    ring]
  exact h3

/-- The rectangle between heights `h` and `h + √2π`, from `−R` to `R`, has the one pole `u = 2πi(1−p)`. -/
theorem rect_value {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (α : ℝ) {R : ℝ}
    (hR : |Real.sqrt 2 * π * (1 - p)| < R) :
    RectangleIntegral (Fm p α) (-(R : ℂ) + h * I) ((R : ℂ) + (h + Real.sqrt 2 * π : ℝ) * I)
      = 2 * π * I * num α (2 * π * I * (1 - p)) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 := sqrt2_pos
  set c : ℝ := Real.sqrt 2 * π * (1 - p) with hc
  set w0 : ℂ := (c : ℂ) * (1 + I) with hw0
  have he4w0 : e4 * w0 = 2 * π * I * (1 - p) := by
    have h0 := e4_mul_shift
    rw [hw0, hc]
    push_cast at h0 ⊢
    linear_combination (1 - (p : ℂ)) * h0
  have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg _) hR
  have hsc : Real.sqrt 2 * c = 2 * π * (1 - p) := by
    rw [hc, ← mul_assoc, ← mul_assoc, hs]
  have hclo : h < c := by
    have : Real.sqrt 2 * h < Real.sqrt 2 * c := by rw [hsc]; linarith
    exact lt_of_mul_lt_mul_left this hs0.le
  have hchi : c < h + Real.sqrt 2 * π := by
    have : Real.sqrt 2 * c < Real.sqrt 2 * (h + Real.sqrt 2 * π) := by
      rw [hsc, mul_add, ← mul_assoc, hs]; linarith
    exact lt_of_mul_lt_mul_left this hs0.le
  have hzre : (-(R : ℂ) + h * I).re = -R := by simp
  have hzim : (-(R : ℂ) + h * I).im = h := by simp
  have hwre : ((R : ℂ) + (h + Real.sqrt 2 * π : ℝ) * I).re = R := by simp
  have hwim : ((R : ℂ) + (h + Real.sqrt 2 * π : ℝ) * I).im = h + Real.sqrt 2 * π := by simp
  have hle1 : (-(R : ℂ) + h * I).re ≤ ((R : ℂ) + (h + Real.sqrt 2 * π : ℝ) * I).re := by
    rw [hzre, hwre]; linarith
  have hle2 : (-(R : ℂ) + h * I).im ≤ ((R : ℂ) + (h + Real.sqrt 2 * π : ℝ) * I).im := by
    rw [hzim, hwim]; nlinarith [Real.pi_pos]
  have hmem : Rectangle (-(R : ℂ) + h * I) ((R : ℂ) + (h + Real.sqrt 2 * π : ℝ) * I) ∈ 𝓝 w0 := by
    rw [rectangle_mem_nhds_iff, hzre, hzim, hwre, hwim, Set.uIoo_of_le (by linarith),
      Set.uIoo_of_le (by nlinarith [Real.pi_pos]), mem_reProdIm]
    have hw0re : w0.re = c := by simp [hw0]
    have hw0im : w0.im = c := by simp [hw0]
    rw [hw0re, hw0im]
    exact ⟨⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩, ⟨hclo, hchi⟩⟩
  have hψ0 : den p (e4 * w0) = 0 := by
    rw [he4w0]; unfold den
    rw [← Complex.exp_add, show 2 * π * I * p + 2 * π * I * (1 - p) = 2 * π * I by ring,
      Complex.exp_two_pi_mul_I]; ring
  have hderiv : deriv (fun w : ℂ => den p (e4 * w)) w0 = e4 := by
    rw [(hasDerivAt_psi p w0).deriv, he4w0, ← Complex.exp_add,
      show 2 * π * I * p + 2 * π * I * (1 - p) = 2 * π * I by ring, Complex.exp_two_pi_mul_I, one_mul]
  have hne : ∀ s ∈ Rectangle (-(R : ℂ) + h * I) ((R : ℂ) + (h + Real.sqrt 2 * π : ℝ) * I),
      s ≠ w0 → den p (e4 * s) ≠ 0 := by
    intro s hsR hsw h0
    obtain ⟨k, hk⟩ := (den_eq_zero_iff p _).mp h0
    have hsk : s = ((Real.sqrt 2 * π * (k - p) : ℝ) : ℂ) * (1 + I) := by
      apply mul_left_cancel₀ e4_ne
      rw [hk, show ((Real.sqrt 2 * π * (k - p) : ℝ) : ℂ) * (1 + I)
          = ((k - p : ℝ) : ℂ) * (((Real.sqrt 2 * π : ℝ) : ℂ) * (1 + I)) by push_cast; ring,
        mul_left_comm, e4_mul_shift]
      push_cast; ring
    rw [mem_Rect hle1 hle2, hzim, hwim] at hsR
    have hsim : s.im = Real.sqrt 2 * π * (k - p) := by rw [hsk]; simp
    rw [hsim] at hsR
    obtain ⟨-, -, hlo, hhi⟩ := hsR
    have hpi := Real.pi_pos
    have hk1 : k = 1 := by
      by_contra hk1
      rcases lt_or_gt_of_ne hk1 with hlt | hgt
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
        have : Real.sqrt 2 * π * (k - p) ≤ c - Real.sqrt 2 * π := by
          rw [hc]; nlinarith [mul_pos hs0 hpi]
        linarith
      · have : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
        have : c + Real.sqrt 2 * π ≤ Real.sqrt 2 * π * (k - p) := by
          rw [hc]; nlinarith [mul_pos hs0 hpi]
        linarith
    apply hsw
    rw [hsk, hk1, hw0, hc]
    push_cast; ring
  have key := RSCLine.rect_one_pole (φ := fun w : ℂ => e4 * num α (e4 * w))
    (ψ := fun w : ℂ => den p (e4 * w)) hle1 hle2 hmem (differentiable_phi α).differentiableOn
    (differentiable_psi p).differentiableOn hψ0 (by rw [hderiv]; exact e4_ne) hne
  rw [hderiv] at key
  rw [he4w0, mul_div_cancel_left₀ _ e4_ne] at key
  have hF : (fun s => e4 * num α (e4 * s) / den p (e4 * s)) = Fm p α := rfl
  rw [hF] at key
  unfold RectangleIntegral' at key
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, Complex.I_ne_zero]
  rw [← key, smul_eq_mul]
  field_simp

#print axioms rect_value

/-- On a vertical side far out, the integrand is at most `2·exp(|α|(|x| + Y) − (x² − Y²)/(4π))`. -/
theorem norm_Fm_side (p α : ℝ) {x y Y : ℝ} (hy : |y| ≤ Y) (hx : Y + 2 ≤ |x|) :
    ‖Fm p α ((x : ℂ) + y * I)‖ ≤ 2 * Real.exp (|α| * (|x| + Y) - (x ^ 2 - Y ^ 2) / (4 * π)) := by
  have hs0 := sqrt2_pos
  have hs1 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  have hxy : 2 ≤ |x - y| := by
    have := abs_sub_abs_le_abs_sub x y; linarith
  have hden : 1 / 2 ≤ ‖den p (e4 * ((x : ℂ) + y * I))‖ := by
    apply den_ge_half
    rw [re_e4_mul, hre, him, abs_div, abs_of_pos hs0, le_div_iff₀ hs0, one_mul]
    linarith
  unfold Fm
  rw [norm_div, norm_mul, norm_e4, one_mul, norm_num_e4, hre, him, div_le_iff₀ (by linarith)]
  have e1 : α * ((x - y) / Real.sqrt 2) ≤ |α| * (|x| + Y) := by
    have : |α * ((x - y) / Real.sqrt 2)| ≤ |α| * (|x| + Y) := by
      rw [abs_mul, abs_div, abs_of_pos hs0]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg α)
      rw [div_le_iff₀ hs0]
      have := abs_sub x y
      nlinarith [abs_nonneg x, abs_nonneg y]
    exact (le_abs_self _).trans this
  have e2 : y ^ 2 ≤ Y ^ 2 := by
    rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hπ := Real.pi_pos
  have e3 : -(x ^ 2 - y ^ 2) / (4 * π) ≤ -(x ^ 2 - Y ^ 2) / (4 * π) := by
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have hexp : Real.exp (α * ((x - y) / Real.sqrt 2) - (x ^ 2 - y ^ 2) / (4 * π))
      ≤ Real.exp (|α| * (|x| + Y) - (x ^ 2 - Y ^ 2) / (4 * π)) := by
    apply Real.exp_le_exp.mpr
    have := e3; rw [neg_div, neg_div] at this; linarith
  nlinarith [Real.exp_pos (|α| * (|x| + Y) - (x ^ 2 - Y ^ 2) / (4 * π))]

theorem tendsto_side_bound (α Y : ℝ) :
    Tendsto (fun R : ℝ => 2 * Real.exp (|α| * (R + Y) - (R ^ 2 - Y ^ 2) / (4 * π))) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  have h1 : Tendsto (fun R : ℝ => R / (4 * π) * (R - 4 * π * |α|)) atTop atTop := by
    apply Tendsto.atTop_mul_atTop₀
    · exact tendsto_id.atTop_div_const (by positivity)
    · exact tendsto_atTop_add_const_right _ _ tendsto_id
  have h2 : Tendsto (fun R : ℝ => |α| * (R + Y) - (R ^ 2 - Y ^ 2) / (4 * π)) atTop atBot := by
    have h3 := tendsto_atBot_add_const_right _ (|α| * Y + Y ^ 2 / (4 * π)) (tendsto_neg_atTop_atBot.comp h1)
    refine h3.congr fun R => ?_
    simp only [Function.comp]
    field_simp
    ring
  simpa using (Real.tendsto_exp_atBot.comp h2).const_mul 2

theorem integrable_Fm_shifted {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (α : ℝ) :
    Integrable (fun x : ℝ => Fm p α ((x : ℂ) + (h + Real.sqrt 2 * π : ℝ) * I)) := by
  have hi := ((integrable_Fm_line hh1 hh2 (α - 1)).const_mul (-exp (2 * π * I * α))).comp_sub_right
    (Real.sqrt 2 * π)
  refine hi.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [← fm_shift]
  congr 1
  push_cast
  ring

/-- **Relation (ii), the strip**: the lines at heights `h` and `h + √2π` differ by `2πi` times the residue at
`u = 2πi(1−p)`. -/
theorem G_strip {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (α : ℝ) :
    G p α h - G p α (h + Real.sqrt 2 * π) = 2 * π * I * num α (2 * π * I * (1 - p)) := by
  set h' : ℝ := h + Real.sqrt 2 * π with hh'
  set Y : ℝ := |h| + |h'| with hY
  have hyY : ∀ y ∈ Set.uIoc h h', |y| ≤ Y := by
    intro y hy
    rw [Set.uIoc_of_le (by rw [hh']; nlinarith [Real.pi_pos, sqrt2_pos])] at hy
    rw [abs_le]; constructor
    · have := neg_abs_le h; have := abs_nonneg h'; linarith [hy.1]
    · have := le_abs_self h'; have := abs_nonneg h; linarith [hy.2]
  set V : ℝ → ℂ := fun x => VIntegral (Fm p α) x h h' with hV
  have hVbound : ∀ x : ℝ, Y + 2 ≤ |x| →
      ‖V x‖ ≤ 2 * Real.exp (|α| * (|x| + Y) - (x ^ 2 - Y ^ 2) / (4 * π)) * |h' - h| := by
    intro x hx
    simp only [hV, VIntegral, norm_smul, Complex.norm_I, one_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    exact norm_Fm_side p α (hyY y hy) hx
  have hVlim : ∀ (sgn : ℝ), |sgn| = 1 → Tendsto (fun R : ℝ => V (sgn * R)) atTop (𝓝 0) := by
    intro sgn hsgn
    apply squeeze_zero_norm' _ (by simpa using (tendsto_side_bound α Y).mul_const |h' - h|)
    filter_upwards [eventually_ge_atTop (Y + 2), eventually_ge_atTop 0] with R hR hR0
    have hx : |sgn * R| = R := by rw [abs_mul, hsgn, one_mul, abs_of_nonneg hR0]
    have := hVbound (sgn * R) (by rw [hx]; exact hR)
    rw [hx, mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul] at this
    exact this
  have hH : ∀ hh : ℝ, Integrable (fun x : ℝ => Fm p α ((x : ℂ) + hh * I)) →
      Tendsto (fun R : ℝ => HIntegral (Fm p α) (-R) R hh) atTop (𝓝 (G p α hh)) := by
    intro hh hi
    exact intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto (fun R : ℝ => RectangleIntegral (Fm p α) (-(R : ℂ) + h * I) ((R : ℂ) + h' * I))
      atTop (𝓝 (G p α h - G p α h' + 0 - 0)) := by
    have e : (fun R : ℝ => RectangleIntegral (Fm p α) (-(R : ℂ) + h * I) ((R : ℂ) + h' * I))
        = fun R => HIntegral (Fm p α) (-R) R h - HIntegral (Fm p α) (-R) R h' + V (1 * R) - V (-1 * R) := by
      funext R
      simp only [RectangleIntegral, hV, one_mul, neg_one_mul]
      congr 1 <;> simp
    rw [e]
    exact (((hH h (integrable_Fm_line hh1 hh2 α)).sub (hH h' (integrable_Fm_shifted hh1 hh2 α))).add
      (hVlim 1 (by simp))).sub (hVlim (-1) (by simp))
  have hconst : Tendsto (fun R : ℝ => RectangleIntegral (Fm p α) (-(R : ℂ) + h * I) ((R : ℂ) + h' * I))
      atTop (𝓝 (2 * π * I * num α (2 * π * I * (1 - p)))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop |Real.sqrt 2 * π * (1 - p)|] with R hR
    exact (rect_value hh1 hh2 α hR).symm
  have := tendsto_nhds_unique hlim hconst
  rw [← this]; ring

#print axioms G_strip

theorem exp_quarter : exp (((π / 4 : ℝ) : ℂ) * I) = e4 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  unfold e4
  have hs := sqrt2_ne
  field_simp
  push_cast
  linear_combination ((1 + I) / 2) * sqrt2_sq

theorem exp_half : exp (((π / 2 : ℝ) : ℂ) * I) = I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- The three relations combined: `G(p)·(1 + e^{4πip}) = 2πi·Res + e^{2πip}·2π·e4·e^{πi(p−1)²}`. -/
theorem G_combined {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) :
    G p p h * (1 + exp (2 * π * I * p) ^ 2)
      = 2 * π * I * num p (2 * π * I * (1 - p))
        + exp (2 * π * I * p) * (2 * π * e4 * exp (π * I * ((p - 1 : ℝ) : ℂ) ^ 2)) := by
  have hi := G_rel_i hh1 hh2 (p - 1)
  rw [sub_add_cancel] at hi
  have hs := G_shift p p h
  have hst := G_strip hh1 hh2 p
  linear_combination hst + hs + exp (2 * π * I * p) * hi

/-- **The closed form (S1)**, in the form free of division:
`G(p)·cos(2πp) = 2π·cos(2π(p² − p − 1/16))·e^{−iπ(p² + 5/8)}`. -/
theorem G_closed {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) :
    G p p h * Complex.cos (2 * π * p)
      = 2 * π * Complex.cos (2 * π * (p ^ 2 - p - 1 / 16)) * exp (-(π * I * (p ^ 2 + 5 / 8))) := by
  have hc := G_combined hh1 hh2
  set q := exp (2 * π * I * p) with hq
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hcos : Complex.cos (2 * π * p) = (q + q⁻¹) / 2 := by
    rw [← mul_div_cancel_left₀ (Complex.cos _) (two_ne_zero' ℂ), Complex.two_cos, hq,
      ← Complex.exp_neg]
    congr 2 <;> ring_nf
  have hcos2 : 2 * Complex.cos (2 * π * (p ^ 2 - p - 1 / 16))
      = exp (2 * π * (p ^ 2 - p - 1 / 16) * I) + exp (-(2 * π * (p ^ 2 - p - 1 / 16)) * I) :=
    Complex.two_cos _
  -- the two exponential identities
  have E1 : exp (2 * π * (p ^ 2 - p - 1 / 16) * I) * exp (-(π * I * (p ^ 2 + 5 / 8))) * q
      = q * (e4 * exp (π * I * ((p - 1 : ℝ) : ℂ) ^ 2)) := by
    rw [← exp_quarter, hq, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    rw [show 2 * π * (p ^ 2 - p - 1 / 16) * I + -(π * I * (p ^ 2 + 5 / 8)) + 2 * π * I * p
        = (2 * π * I * p + (((π / 4 : ℝ) : ℂ) * I + π * I * ((p - 1 : ℝ) : ℂ) ^ 2)) + (-1 : ℤ) * (2 * π * I) by
      push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have E2 : exp (-(2 * π * (p ^ 2 - p - 1 / 16)) * I) * exp (-(π * I * (p ^ 2 + 5 / 8))) * q
      = I * num p (2 * π * I * (1 - p)) := by
    have hr : I * num p (2 * π * I * (1 - p)) = exp (((π / 2 : ℝ) : ℂ) * I
        + (p * (2 * π * I * (1 - p)) + I * (2 * π * I * (1 - p)) ^ 2 / (4 * π))) := by
      rw [Complex.exp_add, exp_half]; rfl
    rw [hr, hq, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsq : ((2 : ℂ) * π * I * (1 - p)) ^ 2 = -(4 * π ^ 2 * (1 - p) ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, Complex.I_sq]; ring
    rw [hsq]
    push_cast
    field_simp
    ring
  have hG : G p p h * (q + q⁻¹) * q = G p p h * (1 + q ^ 2) := by field_simp; ring
  have key : G p p h * Complex.cos (2 * π * p) * (2 * q)
      = 2 * π * Complex.cos (2 * π * (p ^ 2 - p - 1 / 16)) * exp (-(π * I * (p ^ 2 + 5 / 8))) * (2 * q) := by
    rw [hcos]
    have : G p p h * ((q + q⁻¹) / 2) * (2 * q) = G p p h * (q + q⁻¹) * q := by field_simp
    rw [this, hG, hc]
    have : 2 * π * Complex.cos (2 * π * (p ^ 2 - p - 1 / 16)) * exp (-(π * I * (p ^ 2 + 5 / 8))) * (2 * q)
        = 2 * π * ((2 * Complex.cos (2 * π * (p ^ 2 - p - 1 / 16))) * exp (-(π * I * (p ^ 2 + 5 / 8))) * q) := by
      ring
    rw [this, hcos2, add_mul, add_mul, E1, E2]
    ring
  exact mul_right_cancel₀ (mul_ne_zero two_ne_zero hq0) key

/-- **The closed form (S1) with the tree's `c0`**: where `cos(2πp) ≠ 0`,
`G(p) = 2π·c0(p)·e^{−iπ(p² + 5/8)}`. -/
theorem G_eq_c0 {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (hc : Real.cos (2 * π * p) ≠ 0) :
    G p p h = 2 * π * (BandTrunc.c0 p : ℂ) * exp (-(π * I * (p ^ 2 + 5 / 8))) := by
  have hG := G_closed hh1 hh2
  have hc' : Complex.cos (2 * π * p) ≠ 0 := by
    rw [show (2 * π * p : ℂ) = ((2 * π * p : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos]
    exact_mod_cast hc
  rw [BandTrunc.c0]
  push_cast
  have e : G p p h = 2 * π * Complex.cos (2 * π * (p ^ 2 - p - 1 / 16)) * exp (-(π * I * (p ^ 2 + 5 / 8)))
      / Complex.cos (2 * π * p) := by
    rw [← hG]; field_simp
  rw [e]
  ring

#print axioms G_closed
#print axioms G_eq_c0

end

end RSCMordell
