import Mathlib
import RSCMordell

/-!
RSCMoment — the moments of the Mordell integral of `RSCMordell`: the same chain with the extra weight `u^k`,
`u = e4·w`, along the line `w = x + h·i`.

* `gauss_moment`: the Gaussian moments `∫ e4·u^k·num α u = gk k α`.
* `rel_i_k`: `e^{2πip}·Vk(α+1) − Vk(α) = gk k α`.
* `strip_k`: the lines at heights `h` and `h + √2π` differ by `2πi·ρ^k·num α ρ`, `ρ = 2πi(1−p)`.
* `shift_k`: `u ↦ u + 2πi` and the binomial theorem.
* `combined_k`: the three relations at `α = p`.
-/

namespace RSCMoment

open Complex Set Filter Topology MeasureTheory RSCMordell
open scoped Real

noncomputable section

/-- The `k`-th moment of the integrand along the line at height `h`. -/
def Vk (k : ℕ) (p α h : ℝ) : ℂ := ∫ x : ℝ, (e4 * ((x : ℂ) + h * I)) ^ k * Fm p α ((x : ℂ) + h * I)

/-- The polynomial factor of the Gaussian moments. -/
def Pk : ℕ → ℝ → ℂ
  | 0, _ => 1
  | 1, α => 2 * π * I * α
  | (k + 2), α => 2 * π * I * ((k + 1 : ℂ) * Pk k α + α * Pk (k + 1) α)

/-- The Gaussian moments. -/
def gk (k : ℕ) (α : ℝ) : ℂ := Pk k α * (2 * π * e4 * exp (π * I * α ^ 2))

theorem Vk_zero (p α h : ℝ) : Vk 0 p α h = G p α h := by simp [Vk, G]

/-- The weighted integrand. -/
def Fk (k : ℕ) (p α : ℝ) (w : ℂ) : ℂ := (e4 * w) ^ k * Fm p α w

/-! ### Polynomial times Gaussian -/

theorem norm_line_le (x h : ℝ) : ‖e4 * ((x : ℂ) + h * I)‖ ≤ |x| + |h| := by
  rw [norm_mul, norm_e4, one_mul]
  calc ‖(x : ℂ) + h * I‖ ≤ ‖(x : ℂ)‖ + ‖(h : ℂ) * I‖ := norm_add_le _ _
    _ = |x| + |h| := by simp

/-- A function bounded by a polynomial times the Gaussian `num` on the line is integrable. -/
theorem integrable_of_le_poly {α h c C : ℝ} (k : ℕ) (hc : 0 ≤ c) (hC : 0 ≤ C) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f)
    (hb : ∀ x : ℝ, ‖f x‖ ≤ C * (|x| + c) ^ k * ‖num α (e4 * ((x : ℂ) + h * I))‖) :
    Integrable f := by
  set L : ℂ := α * e4 - h * I / (2 * π) with hL
  set D : ℂ := α * e4 * h * I + h ^ 2 / (4 * π) with hD
  have i1 := integrable_cexp_quadratic' hb_neg (L + 1) D
  have i2 := integrable_cexp_quadratic' hb_neg (L - 1) D
  have hg : Integrable (fun x : ℝ => (C * (k.factorial : ℝ) * Real.exp c) *
      (‖cexp (-(1 / (4 * π)) * (x : ℂ) ^ 2 + (L + 1) * x + D)‖
        + ‖cexp (-(1 / (4 * π)) * (x : ℂ) ^ 2 + (L - 1) * x + D)‖)) :=
    (i1.norm.add i2.norm).const_mul _
  refine Integrable.mono' hg hf (Eventually.of_forall fun x => (hb x).trans ?_)
  have e1 : ‖cexp (-(1 / (4 * π)) * (x : ℂ) ^ 2 + (L + 1) * x + D)‖
      = ‖num α (e4 * ((x : ℂ) + h * I))‖ * Real.exp x := by
    rw [num_line, ← Complex.norm_exp_ofReal x, ← norm_mul, ← Complex.exp_add]
    congr 2
    rw [hL, hD]; ring
  have e2 : ‖cexp (-(1 / (4 * π)) * (x : ℂ) ^ 2 + (L - 1) * x + D)‖
      = ‖num α (e4 * ((x : ℂ) + h * I))‖ * Real.exp (-x) := by
    rw [num_line, ← Complex.norm_exp_ofReal (-x), ← norm_mul, ← Complex.exp_add]
    congr 2
    rw [hL, hD]; push_cast; ring
  have hp : (|x| + c) ^ k ≤ (k.factorial : ℝ) * Real.exp c * (Real.exp x + Real.exp (-x)) := by
    have h1 := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ |x| + c) k
    rw [div_le_iff₀ (by positivity), Real.exp_add] at h1
    have h2 := Real.exp_abs_le x
    calc (|x| + c) ^ k ≤ Real.exp |x| * Real.exp c * k.factorial := h1
      _ ≤ (Real.exp x + Real.exp (-x)) * Real.exp c * k.factorial := by gcongr
      _ = _ := by ring
  rw [e1, e2]
  have hN := norm_nonneg (num α (e4 * ((x : ℂ) + h * I)))
  calc C * (|x| + c) ^ k * ‖num α (e4 * ((x : ℂ) + h * I))‖
      ≤ C * ((k.factorial : ℝ) * Real.exp c * (Real.exp x + Real.exp (-x)))
          * ‖num α (e4 * ((x : ℂ) + h * I))‖ := by gcongr
    _ = _ := by ring

/-! ### The Gaussian moments -/

/-- The `j`-th Gaussian moment along the line. -/
def Mk (j : ℕ) (α h : ℝ) : ℂ :=
  ∫ x : ℝ, e4 * (e4 * ((x : ℂ) + h * I)) ^ j * num α (e4 * ((x : ℂ) + h * I))

theorem integrable_moment (j : ℕ) (α h : ℝ) :
    Integrable (fun x : ℝ => e4 * (e4 * ((x : ℂ) + h * I)) ^ j * num α (e4 * ((x : ℂ) + h * I))) := by
  refine integrable_of_le_poly (α := α) (h := h) j (abs_nonneg h) zero_le_one ?_ (fun x => ?_)
  · have := continuous_num α
    exact (continuous_const.mul ((continuous_const.mul (continuous_line h)).pow j)).mul
      (this.comp (continuous_const.mul (continuous_line h))) |>.aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_e4, one_mul, one_mul, norm_pow]
    gcongr
    exact norm_line_le x h

theorem hasDerivAt_num (α : ℝ) (u : ℂ) :
    HasDerivAt (num α) ((α + I * u / (2 * π)) * num α u) u := by
  unfold num
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : HasDerivAt (fun u : ℂ => (α : ℂ) * u + I * u ^ 2 / (4 * π)) (α + I * u / (2 * π)) u := by
    have := ((hasDerivAt_id u).const_mul (α : ℂ)).add (((hasDerivAt_pow 2 u).const_mul I).div_const
      (4 * π))
    refine this.congr_deriv ?_
    norm_num
    field_simp
    ring
  exact h1.cexp.congr_deriv (by ring)

/-- The integral of the derivative of `2π·u^n·num α u` vanishes. -/
theorem moment_rel (n : ℕ) (α h : ℝ) :
    2 * π * (n : ℂ) * Mk (n - 1) α h + 2 * π * α * Mk n α h + I * Mk (n + 1) α h = 0 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set f : ℝ → ℂ := fun x => 2 * π * (e4 * ((x : ℂ) + h * I)) ^ n * num α (e4 * ((x : ℂ) + h * I))
    with hf
  set f' : ℝ → ℂ := fun x =>
    (2 * π * n) * (e4 * (e4 * ((x : ℂ) + h * I)) ^ (n - 1) * num α (e4 * ((x : ℂ) + h * I)))
    + (2 * π * α) * (e4 * (e4 * ((x : ℂ) + h * I)) ^ n * num α (e4 * ((x : ℂ) + h * I)))
    + I * (e4 * (e4 * ((x : ℂ) + h * I)) ^ (n + 1) * num α (e4 * ((x : ℂ) + h * I))) with hf'
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have hv : HasDerivAt (fun w : ℂ => e4 * (w + h * I)) e4 (x : ℂ) := by
      simpa using ((hasDerivAt_id (x : ℂ)).add_const ((h : ℂ) * I)).const_mul e4
    have hn := (hasDerivAt_num α (e4 * ((x : ℂ) + h * I))).comp (x : ℂ) hv
    have hp := hv.fun_pow n
    have hprod := (hp.mul hn).const_mul (2 * π : ℂ)
    have hr := hprod.comp_ofReal
    convert hr using 1
    · funext y; simp only [hf, Pi.mul_apply, Function.comp_apply]; try ring
    · simp only [hf', Function.comp_apply]
      rw [pow_succ]
      field_simp
      ring
  have hint : ∀ j : ℕ, Integrable
      (fun x : ℝ => e4 * (e4 * ((x : ℂ) + h * I)) ^ j * num α (e4 * ((x : ℂ) + h * I))) := fun j =>
    integrable_moment j α h
  have hf'i : Integrable f' :=
    (((hint (n - 1)).const_mul _).add ((hint n).const_mul _)).add ((hint (n + 1)).const_mul _)
  have hfi : Integrable f := by
    refine integrable_of_le_poly (α := α) (h := h) n (abs_nonneg h) (by positivity : (0 : ℝ) ≤ 2 * π) ?_
      (fun x => ?_)
    · have := continuous_num α
      exact (continuous_const.mul ((continuous_const.mul (continuous_line h)).pow n)).mul
        (this.comp (continuous_const.mul (continuous_line h))) |>.aestronglyMeasurable
    · simp only [hf]
      rw [norm_mul, norm_mul, norm_pow]
      have : ‖(2 * π : ℂ)‖ = 2 * π := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num
      rw [this]
      gcongr
      exact norm_line_le x h
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf'i hfi
  have i1 : Integrable (fun x : ℝ => (2 * π * n : ℂ)
      * (e4 * (e4 * ((x : ℂ) + h * I)) ^ (n - 1) * num α (e4 * ((x : ℂ) + h * I)))) :=
    (hint (n - 1)).const_mul _
  have i2 : Integrable (fun x : ℝ => (2 * π * α : ℂ)
      * (e4 * (e4 * ((x : ℂ) + h * I)) ^ n * num α (e4 * ((x : ℂ) + h * I)))) :=
    (hint n).const_mul _
  have i3 : Integrable (fun x : ℝ => I
      * (e4 * (e4 * ((x : ℂ) + h * I)) ^ (n + 1) * num α (e4 * ((x : ℂ) + h * I)))) :=
    (hint (n + 1)).const_mul _
  have i12 : Integrable (fun x : ℝ => (2 * π * n : ℂ)
      * (e4 * (e4 * ((x : ℂ) + h * I)) ^ (n - 1) * num α (e4 * ((x : ℂ) + h * I)))
      + (2 * π * α : ℂ) * (e4 * (e4 * ((x : ℂ) + h * I)) ^ n * num α (e4 * ((x : ℂ) + h * I)))) :=
    i1.add i2
  have hI : ∫ x, f' x = 2 * π * n * Mk (n - 1) α h + 2 * π * α * Mk n α h + I * Mk (n + 1) α h := by
    simp only [hf', Mk]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  rw [hI] at h0
  linear_combination h0

theorem gk_succ_succ (k : ℕ) (α : ℝ) :
    gk (k + 2) α = 2 * π * I * ((k + 1 : ℂ) * gk k α + α * gk (k + 1) α) := by
  simp only [gk, Pk]; ring

/-- **The Gaussian moments**: `∫ e4·u^k·num α u = gk k α`. -/
theorem gauss_moment (k : ℕ) (α h : ℝ) :
    ∫ x : ℝ, e4 * (e4 * ((x : ℂ) + h * I)) ^ k * num α (e4 * ((x : ℂ) + h * I)) = gk k α := by
  have key : ∀ k : ℕ, Mk k α h = gk k α ∧ Mk (k + 1) α h = gk (k + 1) α := by
    intro k
    induction k with
    | zero =>
      have h0 : Mk 0 α h = gk 0 α := by
        simp only [Mk, pow_zero, mul_one]
        rw [gauss_line]; simp [gk, Pk]
      refine ⟨h0, ?_⟩
      have hr := moment_rel 0 α h
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add] at hr
      rw [h0] at hr
      have : gk 1 α = 2 * π * I * α * gk 0 α := by simp only [gk, Pk]; ring
      rw [this]
      linear_combination (-I) * hr + Mk 1 α h * Complex.I_sq
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hr := moment_rel (k + 1) α h
      simp only [Nat.add_sub_cancel] at hr
      rw [ih.1, ih.2] at hr
      rw [gk_succ_succ]
      push_cast at hr
      linear_combination (-I) * hr + Mk (k + 1 + 1) α h * Complex.I_sq
  exact (key k).1

#print axioms gauss_moment

/-! ### Integrability on the lines -/

theorem integrable_Fk_line {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (k : ℕ) (α : ℝ) :
    Integrable (fun x : ℝ => (e4 * ((x : ℂ) + h * I)) ^ k * Fm p α ((x : ℂ) + h * I)) := by
  obtain ⟨δ, hδ, hlow⟩ := den_lower_line hh1 hh2
  refine integrable_of_le_poly (α := α) (h := h) k (abs_nonneg h) (by positivity : (0 : ℝ) ≤ 1 / δ) ?_
    (fun x => ?_)
  · exact (((continuous_const.mul (continuous_line h)).pow k).mul
      (continuous_Fm_line hh1 hh2 α)).aestronglyMeasurable
  · rw [norm_mul]
    unfold Fm
    rw [norm_div, norm_mul, norm_e4, one_mul, norm_pow]
    have h1 : ‖e4 * ((x : ℂ) + h * I)‖ ^ k ≤ (|x| + |h|) ^ k := by
      gcongr; exact norm_line_le x h
    have hn := norm_nonneg (num α (e4 * ((x : ℂ) + h * I)))
    have h2 : ‖num α (e4 * ((x : ℂ) + h * I))‖ / ‖den p (e4 * ((x : ℂ) + h * I))‖
        ≤ ‖num α (e4 * ((x : ℂ) + h * I))‖ / δ := div_le_div_of_nonneg_left hn hδ (hlow x)
    calc ‖e4 * ((x : ℂ) + h * I)‖ ^ k * (‖num α (e4 * ((x : ℂ) + h * I))‖
          / ‖den p (e4 * ((x : ℂ) + h * I))‖)
        ≤ (|x| + |h|) ^ k * (‖num α (e4 * ((x : ℂ) + h * I))‖ / δ) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 / δ * (|x| + |h|) ^ k * ‖num α (e4 * ((x : ℂ) + h * I))‖ := by ring

theorem Fk_shift (k : ℕ) (p α : ℝ) (w : ℂ) :
    Fk k p α (w + (Real.sqrt 2 * π : ℝ) * (1 + I))
      = (e4 * w + 2 * π * I) ^ k * (-exp (2 * π * I * α) * Fm p (α - 1) w) := by
  unfold Fk
  rw [fm_shift]
  congr 2
  rw [← e4_mul_shift]; ring

theorem integrable_Fk_shifted {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (k : ℕ) (α : ℝ) :
    Integrable (fun x : ℝ => Fk k p α ((x : ℂ) + (h + Real.sqrt 2 * π : ℝ) * I)) := by
  obtain ⟨δ, hδ, hlow⟩ := den_lower_line hh1 hh2
  have hg : Integrable (fun y : ℝ => (e4 * ((y : ℂ) + h * I) + 2 * π * I) ^ k
      * (-exp (2 * π * I * α) * Fm p (α - 1) ((y : ℂ) + h * I))) := by
    refine integrable_of_le_poly (α := α - 1) (h := h) k (c := |h| + 2 * π)
      (C := ‖exp (2 * π * I * α)‖ / δ) (by positivity) (by positivity) ?_ (fun y => ?_)
    · exact ((((continuous_const.mul (continuous_line h)).add continuous_const).pow k).mul
        (continuous_const.mul (continuous_Fm_line hh1 hh2 (α - 1)))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_neg]
      unfold Fm
      rw [norm_div, norm_mul, norm_e4, one_mul, norm_pow]
      have h2pi : ‖(2 * π * I : ℂ)‖ = 2 * π := by
        rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos]; norm_num
      have h1 : ‖e4 * ((y : ℂ) + h * I) + 2 * π * I‖ ^ k ≤ (|y| + (|h| + 2 * π)) ^ k := by
        gcongr
        calc ‖e4 * ((y : ℂ) + h * I) + 2 * π * I‖ ≤ ‖e4 * ((y : ℂ) + h * I)‖ + ‖(2 * π * I : ℂ)‖ :=
              norm_add_le _ _
          _ ≤ |y| + |h| + 2 * π := by rw [h2pi]; linarith [norm_line_le y h]
          _ = _ := by ring
      have hn := norm_nonneg (num (α - 1) (e4 * ((y : ℂ) + h * I)))
      have h2 : ‖num (α - 1) (e4 * ((y : ℂ) + h * I))‖ / ‖den p (e4 * ((y : ℂ) + h * I))‖
          ≤ ‖num (α - 1) (e4 * ((y : ℂ) + h * I))‖ / δ := div_le_div_of_nonneg_left hn hδ (hlow y)
      have hE := norm_nonneg (exp (2 * π * I * α))
      calc ‖e4 * ((y : ℂ) + h * I) + 2 * π * I‖ ^ k * (‖exp (2 * π * I * α)‖
            * (‖num (α - 1) (e4 * ((y : ℂ) + h * I))‖ / ‖den p (e4 * ((y : ℂ) + h * I))‖))
          ≤ (|y| + (|h| + 2 * π)) ^ k * (‖exp (2 * π * I * α)‖
            * (‖num (α - 1) (e4 * ((y : ℂ) + h * I))‖ / δ)) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hE) (by positivity) (by positivity)
        _ = _ := by ring
  refine (hg.comp_sub_right (Real.sqrt 2 * π)).congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [← Fk_shift]
  congr 1
  push_cast
  ring

/-! ### Relation (i) -/

/-- **Relation (i) with the weight**: `e^{2πip}·Vk(α+1) − Vk(α) = gk k α`. -/
theorem rel_i_k {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (k : ℕ) (α : ℝ) :
    exp (2 * π * I * p) * Vk k p (α + 1) h - Vk k p α h = gk k α := by
  rw [← gauss_moment k α h]
  unfold Vk
  rw [← integral_const_mul, ← integral_sub ((integrable_Fk_line hh1 hh2 k _).const_mul _)
    (integrable_Fk_line hh1 hh2 k _)]
  congr 1
  funext x
  linear_combination (e4 * ((x : ℂ) + h * I)) ^ k * fm_rel_i p α (den_ne_line hh1 hh2 x)

#print axioms rel_i_k

/-! ### The shift -/

/-- **The shift with the weight**: `u ↦ u + 2πi` and the binomial theorem. -/
theorem shift_k {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (k : ℕ) (α : ℝ) :
    Vk k p α (h + Real.sqrt 2 * π) = -exp (2 * π * I * α) * ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℂ) * (2 * π * I) ^ (k - j) * Vk j p (α - 1) h := by
  have e1 : Vk k p α (h + Real.sqrt 2 * π) = ∫ x : ℝ, ∑ j ∈ Finset.range (k + 1),
      (-exp (2 * π * I * α) * ((k.choose j : ℂ) * (2 * π * I) ^ (k - j)))
        * ((e4 * ((x : ℂ) + h * I)) ^ j * Fm p (α - 1) ((x : ℂ) + h * I)) := by
    have hs := integral_add_right_eq_self (μ := volume)
      (fun x : ℝ => Fk k p α ((x : ℂ) + ((h + Real.sqrt 2 * π : ℝ) : ℂ) * I)) (Real.sqrt 2 * π)
    unfold Vk
    rw [show (∫ x : ℝ, (e4 * ((x : ℂ) + ((h + Real.sqrt 2 * π : ℝ) : ℂ) * I)) ^ k
        * Fm p α ((x : ℂ) + ((h + Real.sqrt 2 * π : ℝ) : ℂ) * I))
        = ∫ x : ℝ, Fk k p α ((x : ℂ) + ((h + Real.sqrt 2 * π : ℝ) : ℂ) * I) from rfl, ← hs]
    congr 1
    funext x
    have hw : ((x + Real.sqrt 2 * π : ℝ) : ℂ) + ((h + Real.sqrt 2 * π : ℝ) : ℂ) * I
        = ((x : ℂ) + h * I) + ((Real.sqrt 2 * π : ℝ) : ℂ) * (1 + I) := by push_cast; ring
    rw [hw, Fk_shift, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [e1, integral_finsetSum _ (fun j _ => (integrable_Fk_line hh1 hh2 j (α - 1)).const_mul _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_const_mul]
  unfold Vk
  ring

#print axioms shift_k

/-! ### The strip -/

/-- The rectangle between heights `h` and `h + √2π` with the weight: the residue gains `ρ^k`. -/
theorem rect_value_k {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (k : ℕ) (α : ℝ) {R : ℝ}
    (hR : |Real.sqrt 2 * π * (1 - p)| < R) :
    RectangleIntegral (Fk k p α) (-(R : ℂ) + h * I) ((R : ℂ) + (h + Real.sqrt 2 * π : ℝ) * I)
      = 2 * π * I * (2 * π * I * (1 - p)) ^ k * num α (2 * π * I * (1 - p)) := by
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
  have hφ : Differentiable ℂ (fun w : ℂ => (e4 * w) ^ k * (e4 * num α (e4 * w))) := by
    unfold num; fun_prop
  have key := RSCLine.rect_one_pole (φ := fun w : ℂ => (e4 * w) ^ k * (e4 * num α (e4 * w)))
    (ψ := fun w : ℂ => den p (e4 * w)) hle1 hle2 hmem hφ.differentiableOn
    (differentiable_psi p).differentiableOn hψ0 (by rw [hderiv]; exact e4_ne) hne
  rw [hderiv, he4w0] at key
  have hF : (fun s => (e4 * s) ^ k * (e4 * num α (e4 * s)) / den p (e4 * s)) = Fk k p α := by
    funext s; unfold Fk Fm; ring
  rw [hF] at key
  unfold RectangleIntegral' at key
  have hc' : (2 * π * I * (1 - p)) ^ k * (e4 * num α (2 * π * I * (1 - p))) / e4
      = (2 * π * I * (1 - p)) ^ k * num α (2 * π * I * (1 - p)) := by
    field_simp [e4_ne]
  rw [hc', smul_eq_mul] at key
  have h2pi : (2 * π * I : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, Complex.I_ne_zero]
  rw [mul_assoc, ← key]
  field_simp

/-- On a vertical side far out, the weighted integrand is at most `k!·2·exp((|α|+1)(|x|+Y) − (x²−Y²)/(4π))`. -/
theorem norm_Fk_side (k : ℕ) (p α : ℝ) {x y Y : ℝ} (hy : |y| ≤ Y) (hx : Y + 2 ≤ |x|) :
    ‖Fk k p α ((x : ℂ) + y * I)‖
      ≤ (k.factorial : ℝ) * (2 * Real.exp (|(|α| + 1)| * (|x| + Y) - (x ^ 2 - Y ^ 2) / (4 * π))) := by
  have hF := norm_Fm_side p α hy hx
  have hY : 0 ≤ Y := (abs_nonneg y).trans hy
  have hw : ‖(e4 * ((x : ℂ) + y * I)) ^ k‖ ≤ (|x| + Y) ^ k := by
    rw [norm_pow]
    gcongr
    exact (norm_line_le x y).trans (by linarith)
  have hp : (|x| + Y) ^ k ≤ (k.factorial : ℝ) * Real.exp (|x| + Y) := by
    have h1 := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ |x| + Y) k
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  have habs : |(|α| + 1)| = |α| + 1 := abs_of_pos (by positivity)
  rw [habs]
  have he : Real.exp (|x| + Y) * Real.exp (|α| * (|x| + Y) - (x ^ 2 - Y ^ 2) / (4 * π))
      = Real.exp ((|α| + 1) * (|x| + Y) - (x ^ 2 - Y ^ 2) / (4 * π)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold Fk
  rw [norm_mul]
  calc _ ≤ ((k.factorial : ℝ) * Real.exp (|x| + Y))
        * (2 * Real.exp (|α| * (|x| + Y) - (x ^ 2 - Y ^ 2) / (4 * π))) :=
        mul_le_mul (hw.trans hp) hF (norm_nonneg _) (by positivity)
    _ = _ := by rw [← he]; ring

/-- **Relation (ii), the strip, with the weight**: the residue at `ρ = 2πi(1−p)` gains `ρ^k`. -/
theorem strip_k {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (k : ℕ) (α : ℝ) :
    Vk k p α h - Vk k p α (h + Real.sqrt 2 * π)
      = 2 * π * I * (2 * π * I * (1 - p)) ^ k * num α (2 * π * I * (1 - p)) := by
  set h' : ℝ := h + Real.sqrt 2 * π with hh'
  set Y : ℝ := |h| + |h'| with hY
  have hyY : ∀ y ∈ Set.uIoc h h', |y| ≤ Y := by
    intro y hy
    rw [Set.uIoc_of_le (by rw [hh']; nlinarith [Real.pi_pos, sqrt2_pos])] at hy
    rw [abs_le]; constructor
    · have := neg_abs_le h; have := abs_nonneg h'; linarith [hy.1]
    · have := le_abs_self h'; have := abs_nonneg h; linarith [hy.2]
  set V : ℝ → ℂ := fun x => VIntegral (Fk k p α) x h h' with hV
  have hVbound : ∀ x : ℝ, Y + 2 ≤ |x| →
      ‖V x‖ ≤ (k.factorial : ℝ) * (2 * Real.exp (|(|α| + 1)| * (|x| + Y) - (x ^ 2 - Y ^ 2) / (4 * π)))
        * |h' - h| := by
    intro x hx
    simp only [hV, VIntegral, norm_smul, Complex.norm_I, one_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    exact norm_Fk_side k p α (hyY y hy) hx
  have hVlim : ∀ (sgn : ℝ), |sgn| = 1 → Tendsto (fun R : ℝ => V (sgn * R)) atTop (𝓝 0) := by
    intro sgn hsgn
    apply squeeze_zero_norm' _ (by simpa using
      (((tendsto_side_bound (|α| + 1) Y).const_mul (k.factorial : ℝ)).mul_const |h' - h|))
    filter_upwards [eventually_ge_atTop (Y + 2), eventually_ge_atTop 0] with R hR hR0
    have hx : |sgn * R| = R := by rw [abs_mul, hsgn, one_mul, abs_of_nonneg hR0]
    have := hVbound (sgn * R) (by rw [hx]; exact hR)
    rw [hx, mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul] at this
    exact this
  have hH : ∀ hh : ℝ, Integrable (fun x : ℝ => Fk k p α ((x : ℂ) + hh * I)) →
      Tendsto (fun R : ℝ => HIntegral (Fk k p α) (-R) R hh) atTop (𝓝 (Vk k p α hh)) := by
    intro hh hi
    exact intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto (fun R : ℝ => RectangleIntegral (Fk k p α) (-(R : ℂ) + h * I) ((R : ℂ) + h' * I))
      atTop (𝓝 (Vk k p α h - Vk k p α h' + 0 - 0)) := by
    have e : (fun R : ℝ => RectangleIntegral (Fk k p α) (-(R : ℂ) + h * I) ((R : ℂ) + h' * I))
        = fun R => HIntegral (Fk k p α) (-R) R h - HIntegral (Fk k p α) (-R) R h' + V (1 * R)
          - V (-1 * R) := by
      funext R
      simp only [RectangleIntegral, hV, one_mul, neg_one_mul]
      congr 1 <;> simp
    rw [e]
    exact (((hH h (integrable_Fk_line hh1 hh2 k α)).sub
      (hH h' (integrable_Fk_shifted hh1 hh2 k α))).add (hVlim 1 (by simp))).sub (hVlim (-1) (by simp))
  have hconst : Tendsto (fun R : ℝ => RectangleIntegral (Fk k p α) (-(R : ℂ) + h * I) ((R : ℂ) + h' * I))
      atTop (𝓝 (2 * π * I * (2 * π * I * (1 - p)) ^ k * num α (2 * π * I * (1 - p)))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop |Real.sqrt 2 * π * (1 - p)|] with R hR
    exact (rect_value_k hh1 hh2 k α hR).symm
  have := tendsto_nhds_unique hlim hconst
  rw [← this]; ring

#print axioms strip_k

/-! ### The three relations combined -/

/-- **The three relations combined, with the weight `u^k`**, `q = e^{2πip}`. -/
theorem combined_k {p h : ℝ} (hh1 : 0 < Real.sqrt 2 * h + 2 * π * p)
    (hh2 : Real.sqrt 2 * h + 2 * π * p < 2 * π) (k : ℕ) :
    Vk k p p h * (1 + exp (2 * π * I * p) ^ 2) + exp (2 * π * I * p) ^ 2
        * ∑ j ∈ Finset.range k, (k.choose j : ℂ) * (2 * π * I) ^ (k - j) * Vk j p p h
      = 2 * π * I * (2 * π * I * (1 - p)) ^ k * num p (2 * π * I * (1 - p))
        + exp (2 * π * I * p) * ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℂ) * (2 * π * I) ^ (k - j) * gk j (p - 1) := by
  set q := exp (2 * π * I * p) with hq
  have hst := strip_k hh1 hh2 k p
  have hs := shift_k hh1 hh2 k p
  have hrel : ∀ j : ℕ, Vk j p (p - 1) h = q * Vk j p p h - gk j (p - 1) := by
    intro j
    have := rel_i_k hh1 hh2 j (p - 1)
    rw [sub_add_cancel] at this
    linear_combination -this
  have hsum : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (2 * π * I) ^ (k - j) * Vk j p (p - 1) h
      = q * (∑ j ∈ Finset.range k, (k.choose j : ℂ) * (2 * π * I) ^ (k - j) * Vk j p p h + Vk k p p h)
        - ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (2 * π * I) ^ (k - j) * gk j (p - 1) := by
    have e2 : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (2 * π * I) ^ (k - j) * Vk j p p h
        = ∑ j ∈ Finset.range k, (k.choose j : ℂ) * (2 * π * I) ^ (k - j) * Vk j p p h + Vk k p p h := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero]; push_cast; ring
    rw [← e2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hrel]; ring
  linear_combination hst + hs - q * hsum

#print axioms combined_k

end

end RSCMoment
