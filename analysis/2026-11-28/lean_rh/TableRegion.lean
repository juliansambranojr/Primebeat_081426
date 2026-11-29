/- B11.1–B11.3 of `lean_stage3/design/table_side.md`: the nonprincipal characters' region from the
twisted table's weights. B11.1: `exp L(χ·lz, s) = L(s, χ)` on `re s > 1`, the B7.2.3 identity
twisted by `χ`. B11.2: the 3-4-1 product `|L(σ,χ₀)³ L(σ+it,χ)⁴ L(σ+2it,χ²)| ≥ 1` from B11.1 and
`lz ≥ 0`, the statement of Mathlib's `norm_LSeries_product_ge_one`. B11.3: the RH proof's region
(`New.eventually_norm_logDeriv_entireL_le`) with B11.2 in place of Mathlib's product. -/
import New.Main
import Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion
import Stage3.TableLogZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing

open Complex Filter Topology DirichletCharacter
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

namespace TableRegion

noncomputable section

variable {N : ℕ}

/-- The twisted table's weights, `χ(n)·lz(n)`. -/
def w (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ := χ n * (TablePiR.lz n : ℂ)

lemma logMul_w (χ : DirichletCharacter ℂ N) :
    LSeries.logMul (w χ) = fun n : ℕ => χ n * (Λ n : ℂ) := by
  funext n
  have h := congrFun TableLogZeta.logMul_lz n
  simp only [LSeries.logMul] at h ⊢
  simp only [w]
  rw [← h]
  ring

lemma norm_w_le (χ : DirichletCharacter ℂ N) (n : ℕ) : ‖w χ n‖ ≤ 1 := by
  simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (TablePiR.lz_nonneg n)]
  calc ‖χ n‖ * TablePiR.lz n ≤ 1 * 1 :=
        mul_le_mul (χ.norm_le_one _) (TablePiR.lz_le_one n) (TablePiR.lz_nonneg n) zero_le_one
    _ = 1 := one_mul 1

lemma abscissa_w_le (χ : DirichletCharacter ℂ N) : LSeries.abscissaOfAbsConv (w χ) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => norm_w_le χ n⟩

lemma abscissa_char_le (χ : DirichletCharacter ℂ N) :
    LSeries.abscissaOfAbsConv (fun n : ℕ => χ n) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => χ.norm_le_one _⟩

/-- `L(z, χ)·exp(−L(χ·lz, z))` has derivative `0` on `re z > 1`. -/
theorem deriv_L_mul_exp (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (fun z => LSeries (fun n : ℕ => χ n) z * Complex.exp (-LSeries (w χ) z)) 0 s := by
  have hw : LSeries.abscissaOfAbsConv (w χ) < s.re :=
    lt_of_le_of_lt (abscissa_w_le χ) (by exact_mod_cast hs)
  have hc : LSeries.abscissaOfAbsConv (fun n : ℕ => χ n) < s.re :=
    lt_of_le_of_lt (abscissa_char_le χ) (by exact_mod_cast hs)
  have hL := LSeries_hasDerivAt hw
  have hχ := LSeries_hasDerivAt hc
  have h2 := hχ.mul hL.neg.cexp
  refine h2.congr_deriv ?_
  have hne : LSeries (fun n : ℕ => χ n) s ≠ 0 := LSeries_ne_zero_of_one_lt_re χ hs
  have heq : LSeries (fun n : ℕ => χ n * (Λ n : ℂ)) s =
      -deriv (LSeries (fun n : ℕ => χ n)) s / LSeries (fun n : ℕ => χ n) s :=
    χ.LSeries_twist_vonMangoldt_eq hs
  have hd : deriv (LSeries (fun n : ℕ => χ n)) s =
      -LSeries (LSeries.logMul (fun n : ℕ => χ n)) s := hχ.deriv
  rw [logMul_w, heq, hd]
  field_simp
  ring

/-- `L(s, χ)·exp(−L(χ·lz, s)) = 1` on `re s > 1`. -/
theorem L_mul_exp_eq_one (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => χ n) s * Complex.exp (-LSeries (w χ) s) = 1 := by
  let F : ℂ → ℂ := fun z => LSeries (fun n : ℕ => χ n) z * Complex.exp (-LSeries (w χ) z)
  have hU : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ F {z : ℂ | 1 < z.re} := fun z hz =>
    (deriv_L_mul_exp χ hz).differentiableAt.differentiableWithinAt
  have hderiv : Set.EqOn (deriv F) 0 {z : ℂ | 1 < z.re} := fun z hz =>
    (deriv_L_mul_exp χ hz).deriv
  obtain ⟨c, hc⟩ := hU.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_re_gt 1).isPreconnected hdiff hderiv
  have hwTop : LSeries.abscissaOfAbsConv (w χ) < ⊤ :=
    lt_of_le_of_lt (abscissa_w_le χ) (EReal.coe_lt_top 1)
  have hcTop : LSeries.abscissaOfAbsConv (fun n : ℕ => χ n) < ⊤ :=
    lt_of_le_of_lt (abscissa_char_le χ) (EReal.coe_lt_top 1)
  have hL := LSeries.tendsto_atTop hwTop
  have hw1 : w χ 1 = 0 := by simp [w, TablePiR.lz]
  rw [hw1] at hL
  have h1 := LSeries.tendsto_atTop hcTop
  have hχ1 : χ ((1 : ℕ) : ZMod N) = 1 := by simp
  rw [hχ1] at h1
  have hF1 : Tendsto (fun x : ℝ => F x) atTop (𝓝 1) := by
    have h := h1.mul hL.neg.cexp
    rw [neg_zero, Complex.exp_zero, one_mul] at h
    exact h
  have hFc : Tendsto (fun x : ℝ => F x) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 1).mono fun x hx =>
      (hc x (by show 1 < (x : ℂ).re; rw [Complex.ofReal_re]; exact hx)).symm)
  have hc1 : c = 1 := tendsto_nhds_unique hFc hF1
  exact (hc s hs).trans hc1

/-- **B11.1.** `exp L(χ·lz, s) = L(s, χ)` on `re s > 1`. -/
theorem exp_LSeries_w (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries (w χ) s) = LSeries (fun n : ℕ => χ n) s := by
  have h := L_mul_exp_eq_one χ hs
  generalize LSeries (w χ) s = Ls at h ⊢
  have h2 : Complex.exp Ls * Complex.exp (-Ls) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  linear_combination (-Complex.exp Ls) * h + LSeries (fun n : ℕ => χ n) s * h2

/-- `re(3 + 4z + z²) = 2(1 + re z)² ≥ 0` on the unit circle. -/
lemma re_comb_nonneg {z : ℂ} (hz : ‖z‖ = 1) : 0 ≤ (3 + 4 * z + z ^ 2).re := by
  have h : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  simp only [add_re, mul_re, pow_two, re_ofNat, im_ofNat]
  norm_num
  nlinarith [sq_nonneg (1 + z.re)]

/-- One term of the three series' combination has nonnegative real part. -/
lemma re_term_nonneg (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 < x) (y : ℝ) (n : ℕ) :
    0 ≤ (3 * LSeries.term (w (1 : DirichletCharacter ℂ N)) (1 + x) n
      + 4 * LSeries.term (w χ) (1 + x + I * y) n
      + LSeries.term (w (χ ^ 2)) (1 + x + 2 * I * y) n).re := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : n ≠ 0 := hn.ne'
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  simp only [LSeries.term_of_ne_zero hn0, w]
  set r : ℝ := TablePiR.lz n / (n : ℝ) ^ (1 + x) with hr_def
  have hr : 0 ≤ r := div_nonneg (TablePiR.lz_nonneg n) (by positivity)
  set v : ℂ := (n : ℂ) ^ (I * y) with hv_def
  have hv : ‖v‖ = 1 := by
    rw [hv_def, Complex.norm_natCast_cpow_of_pos hn]
    simp
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hreal : (n : ℂ) ^ (1 + x : ℂ) = ((n : ℝ) ^ (1 + x) : ℝ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rfl
  have e1 : (n : ℂ) ^ (1 + x + I * y : ℂ) = ((n : ℝ) ^ (1 + x) : ℝ) * v := by
    rw [Complex.cpow_add (x := (n : ℂ)) (1 + x) (I * y) hnC, ← hreal]
  have e2 : (n : ℂ) ^ (1 + x + 2 * I * y : ℂ) = ((n : ℝ) ^ (1 + x) : ℝ) * v ^ 2 := by
    rw [show (1 + x + 2 * I * y : ℂ) = (1 + x) + (I * y + I * y) by ring,
      Complex.cpow_add (x := (n : ℂ)) (1 + x) (I * y + I * y) hnC,
      Complex.cpow_add (x := (n : ℂ)) (I * y) (I * y) hnC, ← hreal, ← hv_def, pow_two]
  have hden : (((n : ℝ) ^ (1 + x) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) ^ (1 + x) := by positivity
    exact_mod_cast this.ne'
  have hχsq : (χ ^ 2) (n : ZMod N) = χ n ^ 2 := by simp [pow_two]
  rw [e1, e2, hχsq, hreal]
  by_cases hu : IsUnit (n : ZMod N)
  · have h1 : (1 : DirichletCharacter ℂ N) (n : ZMod N) = 1 := by
      rw [← hu.unit_spec]; exact MulChar.one_apply_coe _
    have hχn : ‖χ n‖ = 1 := by rw [← hu.unit_spec]; exact χ.unit_norm_eq_one _
    set z : ℂ := χ n / v with hz_def
    have hz : ‖z‖ = 1 := by rw [hz_def, norm_div, hχn, hv, div_one]
    have hform : 3 * ((1 : DirichletCharacter ℂ N) n * (TablePiR.lz n : ℂ) /
          ((n : ℝ) ^ (1 + x) : ℝ))
        + 4 * (χ n * (TablePiR.lz n : ℂ) / (((n : ℝ) ^ (1 + x) : ℝ) * v))
        + χ n ^ 2 * (TablePiR.lz n : ℂ) / (((n : ℝ) ^ (1 + x) : ℝ) * v ^ 2)
        = (r : ℂ) * (3 + 4 * z + z ^ 2) := by
      rw [h1, hz_def, hr_def]
      push_cast
      field_simp
    rw [hform, Complex.re_ofReal_mul]
    exact mul_nonneg hr (re_comb_nonneg hz)
  · have h1 : (1 : DirichletCharacter ℂ N) (n : ZMod N) = 0 := MulChar.map_nonunit _ hu
    have hχn : χ n = 0 := χ.map_nonunit hu
    simp [h1, hχn]

/-- **B11.2: the 3-4-1 product from the table's weights.** The statement of Mathlib's
`DirichletCharacter.norm_LSeries_product_ge_one`. -/
theorem product_ge_one (χ : DirichletCharacter ℂ N) [NeZero N] {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ‖L ↗(1 : DirichletCharacter ℂ N) (1 + x) ^ 3 * L ↗χ (1 + x + I * y) ^ 4 *
      L ↗(χ ^ 2 :) (1 + x + 2 * I * y)‖ ≥ 1 := by
  have hre0 : 1 < (1 + x : ℂ).re := by simp; linarith
  have hre1 : 1 < (1 + x + I * y : ℂ).re := by simp; linarith
  have hre2 : 1 < (1 + x + 2 * I * y : ℂ).re := by simp; linarith
  have hs (ψ : DirichletCharacter ℂ N) {s : ℂ} (h : 1 < s.re) : LSeriesSummable (w ψ) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      (lt_of_le_of_lt (abscissa_w_le ψ) (by exact_mod_cast h))
  rw [← exp_LSeries_w 1 hre0, ← exp_LSeries_w χ hre1, ← exp_LSeries_w (χ ^ 2) hre2,
    ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add,
    Complex.norm_exp, ge_iff_le, Real.one_le_exp_iff]
  have hsum := (((hs 1 hre0).mul_left 3).add ((hs χ hre1).mul_left 4)).add (hs (χ ^ 2) hre2)
  have heq : ((3 : ℕ) : ℂ) * LSeries (w (1 : DirichletCharacter ℂ N)) (1 + x) + ((4 : ℕ) : ℂ) * LSeries (w χ) (1 + x + I * y)
      + LSeries (w (χ ^ 2)) (1 + x + 2 * I * y) = ∑' n,
        (3 * LSeries.term (w (1 : DirichletCharacter ℂ N)) (1 + x) n
          + 4 * LSeries.term (w χ) (1 + x + I * y) n
          + LSeries.term (w (χ ^ 2)) (1 + x + 2 * I * y) n) := by
    rw [Summable.tsum_add (((hs 1 hre0).mul_left 3).add ((hs χ hre1).mul_left 4)) (hs (χ ^ 2) hre2),
      Summable.tsum_add ((hs 1 hre0).mul_left 3) ((hs χ hre1).mul_left 4),
      tsum_mul_left, tsum_mul_left]
    simp [LSeries]
  rw [heq, Complex.re_tsum hsum]
  exact tsum_nonneg fun n => re_term_nonneg χ hx y n

end

end TableRegion

/-! ## B11.3: the RH proof's region with the table's product

The five lemmas of the RH proof's `Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion.lean` from
`pow_three_le_mul_norm_regularL_pow` on, copied. The one change is the 3-4-1 product:
`TableRegion.product_ge_one` (B11.2) in place of `DirichletCharacter.norm_LSeries_product_ge_one`.
`region` is the statement of `New.eventually_norm_logDeriv_entireL_le`. -/

namespace TableRegion.Copy

open Complex Real Filter Topology Metric New

variable {N : ℕ} [NeZero N]

/-- The RH proof's `pow_three_le_mul_norm_regularL_pow`, with the table's product. -/
lemma pow_three_le_mul_norm_regularL_pow (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1)
    (h_far : χ ^ 2 = 1 → 1 / l ≤ ‖s - 1‖) (h_re : 1 + η ≤ s.re)
    (h_norm : ‖s‖ ≤ 3 / 2 * rexp l) :
    η ^ 3 ≤ 256 * l ^ 7 * ‖regularL χ s‖ ^ 4 := by
  have hl_one : 1 ≤ l := by linarith
  let s₂ : ℂ := s + s.im * I
  have re_s₂ : s₂.re = s.re := by simp [s₂]
  have norm_s₂ : ‖s₂‖ ≤ 3 * rexp l := by
    have h_im : ‖s.im * I‖ ≤ ‖s‖ := by simpa using abs_im_le_norm s
    linarith [norm_add_le s (s.im * I)]
  have dist_s₂ : ‖s - 1‖ ≤ ‖s₂ - 1‖ := by
    have h_sq : ‖s₂ - 1‖ ^ 2 = ‖s - 1‖ ^ 2 + 3 * s.im ^ 2 := by
      have im_s₂ : s₂.im = 2 * s.im := by simp [s₂, two_mul]
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, re_s₂, im_s₂, one_im]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [sq_nonneg s.im])
  have product : 1 ≤ ‖LSeries ((1 : DirichletCharacter ℂ N) ·) s.re‖ ^ 3 * ‖LSeries (χ ·) s‖ ^ 4 *
      ‖LSeries ((χ ^ 2) ·) s₂‖ := by
    have at_re : (1 : ℂ) + (s.re - 1 : ℝ) = s.re := by simp
    have at_s : s.re + I * s.im = s := by rw [mul_comm, re_add_im]
    have at_s₂ : s.re + 2 * I * s.im = s₂ := by linear_combination at_s
    -- The one changed call: the table's 3-4-1 product in place of Mathlib's.
    simpa only [at_re, at_s, at_s₂, norm_mul, norm_pow] using
      TableRegion.product_ge_one χ (by linarith : 0 < s.re - 1) s.im
  have trivial_char_le : ‖LSeries ((1 : DirichletCharacter ℂ N) ·) s.re‖ ≤ 2 / η := calc
    _ ≤ 1 + 1 / η := norm_LSeries_char_le 1 (one_div_pos.2 hη) (by simpa using h_re)
    _ ≤ 1 / η + 1 / η := by linarith [one_le_one_div hη hη_le]
    _ = 2 / η := by ring
  have char_le : ‖LSeries (χ ·) s‖ ≤ 2 * l * ‖regularL χ s‖ :=
    norm_LSeries_le_mul_norm_regularL χ (by linarith) hl_one fun hχ ↦ h_far (by simp [hχ])
  have sq_char_le : ‖LSeries ((χ ^ 2) ·) s₂‖ ≤ 2 * l * l ^ 2 := by
    have h_far₂ : χ ^ 2 = 1 → 1 / l ≤ ‖s₂ - 1‖ := fun hχ ↦ (h_far hχ).trans dist_s₂
    have re_s₂_ge : 1 - 1 / l ≤ s₂.re := by linarith [one_div_pos.2 (one_pos.trans_le hl_one)]
    grw [norm_LSeries_le_mul_norm_regularL (χ ^ 2) (by linarith) hl_one h_far₂,
      norm_regularL_le_sq (χ ^ 2) hl hN re_s₂_ge norm_s₂]
  calc η ^ 3 ≤ η ^ 3 * ((2 / η) ^ 3 * (2 * l * ‖regularL χ s‖) ^ 4 * (2 * l * l ^ 2)) := by
        grw [← trivial_char_le, ← char_le, ← sq_char_le, ← product, mul_one]
    _ = 256 * l ^ 7 * ‖regularL χ s‖ ^ 4 := by field

/-- The RH proof's `div_pow_le_norm_regularL`, through the copy above. -/
lemma div_pow_le_norm_regularL (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (h_re : 1 + 1 / l ^ 25 ≤ s.re) (h_norm : ‖s‖ ≤ 3 / 2 * rexp l) :
    12 / l ^ 22 ≤ ‖regularL χ s‖ := by
  have hl_one : 1 ≤ l := by linarith
  by_cases! h_far : χ ^ 2 = 1 → 1 / l ≤ ‖s - 1‖
  · have hη_le : 1 / l ^ 25 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hl_one) (by positivity)
    have h_const : 256 * 12 ^ 4 ≤ l ^ 6 := by linarith [le_self_pow₀ hl_one (by norm_num : 6 ≠ 0)]
    have h_mul : 256 * l ^ 7 * (12 / l ^ 22) ^ 4 ≤ 256 * l ^ 7 * ‖regularL χ s‖ ^ 4 := calc
      _ = 256 * 12 ^ 4 / l ^ 81 := by field
      _ ≤ l ^ 6 / l ^ 81 := by gcongr
      _ = (1 / l ^ 25) ^ 3 := by field
      _ ≤ _ := pow_three_le_mul_norm_regularL_pow χ hl hN (by positivity) hη_le h_far h_re h_norm
    exact le_of_pow_le_pow_left₀ four_ne_zero (norm_nonneg _)
      (le_of_mul_le_mul_left h_mul (by positivity))
  · obtain ⟨hχ, h_close⟩ : χ ^ 2 = 1 ∧ ‖s - 1‖ < 1 / l := h_far
    calc 12 / l ^ 22 ≤ l / l ^ 2 := by gcongr <;> linarith
      _ = 1 / l := by field
      _ ≤ ‖regularL χ s‖ := h_near hχ s h_close.le

/-- The RH proof's `norm_logDeriv_regularL_le`, through the copies above. -/
lemma norm_logDeriv_regularL_le (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (h_re : 1 - 1 / l ^ 25 ≤ s.re) (h_norm : ‖s‖ ≤ rexp l) :
    regularL χ s ≠ 0 ∧ ‖logDeriv (regularL χ) s‖ ≤ l ^ 25 := by
  have exp_ge : l + 1 ≤ rexp l := add_one_le_exp l
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let η : ℝ := 1 / l ^ 25
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / l / 6 := calc
    1 / l ^ 25 ≤ 1 / l ^ 2 := by gcongr <;> linarith
    _ = 1 / l * (1 / l) := by ring
    _ ≤ 1 / l / 6 := by grw [div_eq_mul_one_div (1 / l) 6, ← inv_le]
  have bounds (z : ℂ) (hz : z ∈ closedBall s (2 * η)) :
      1 - 1 / l / 2 ≤ z.re ∧ ‖z‖ ≤ 2 * rexp l := by
    rw [mem_closedBall_iff_norm] at hz
    have h_dist : |z.re - s.re| ≤ ‖z - s‖ := by simpa using abs_re_le_norm (z - s)
    exact ⟨by linarith [(abs_le.1 h_dist).1], by linarith [norm_le_norm_sub_add z s]⟩
  have deriv_le (z : ℂ) (hz : z ∈ closedBall s (2 * η)) : ‖deriv (regularL χ) z‖ ≤ 2 * l ^ 3 :=
    norm_deriv_regularL_le χ hl hN (bounds z hz).1 (bounds z hz).2
  have hs_mem : s ∈ closedBall s (2 * η) := mem_closedBall_self (by positivity)
  let v : ℂ := s + (2 * η : ℝ)
  have dist_v : ‖v - s‖ = 2 * η := by simp [v, hη_pos.le]
  have re_v : v.re = s.re + 2 * η := by simp [v]
  have change_le : ‖regularL χ v - regularL χ s‖ ≤ 4 / l ^ 22 := calc
    _ ≤ 2 * l ^ 3 * ‖v - s‖ :=
      (convex_closedBall s (2 * η)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ differentiableAt_regularL χ (by linarith [(bounds z hz).1])) deriv_le hs_mem
        (mem_closedBall_iff_norm.2 dist_v.le)
    _ = 4 / l ^ 22 := by
      rw [dist_v]
      field
  have large_v : 12 / l ^ 22 ≤ ‖regularL χ v‖ :=
    div_pow_le_norm_regularL χ hl hN h_near (by linarith) (by linarith [norm_le_norm_sub_add v s])
  have large_s : 8 / l ^ 22 ≤ ‖regularL χ s‖ := calc
    _ = 12 / l ^ 22 - 4 / l ^ 22 := by ring
    _ ≤ ‖regularL χ s‖ := by linarith [norm_sub_norm_le (regularL χ v) (regularL χ s)]
  refine ⟨norm_pos_iff.1 (lt_of_lt_of_le (by positivity) large_s), ?_⟩
  calc ‖logDeriv (regularL χ) s‖ ≤ 2 * l ^ 3 / (8 / l ^ 22) := by
        grw [logDeriv_apply, norm_div, deriv_le s hs_mem, ← large_s]
    _ = l ^ 25 / 4 := by field
    _ ≤ l ^ 25 := div_le_self (by positivity) (by norm_num)

/-- The RH proof's `norm_logDeriv_entireL_le`, through the copies above. -/
lemma norm_logDeriv_entireL_le (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (h_re : 1 - 1 / l ^ 25 ≤ s.re) (h_norm : ‖s‖ ≤ rexp l) :
    entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * l ^ 25 := by
  have two_le : 2 ≤ l ^ 25 := by
    linarith [le_self_pow₀ (by linarith : 1 ≤ l) (by norm_num : 25 ≠ 0)]
  obtain ⟨h_ne, h_bound⟩ := norm_logDeriv_regularL_le χ hl hN h_near h_re h_norm
  let u (z : ℂ) : ℂ := if χ = 1 then z else 1
  have h_eq : regularL χ = fun z : ℂ ↦ entireL χ z / u z := by
    ext z
    by_cases hχ : χ = 1 <;> simp [regularL, u, hχ]
  obtain ⟨h_entire, hu⟩ : entireL χ s ≠ 0 ∧ u s ≠ 0 := by rwa [h_eq, div_ne_zero_iff] at h_ne
  have u_diff : DifferentiableAt ℂ u s := by by_cases hχ : χ = 1 <;> simp [u, hχ]
  have h_split : logDeriv (entireL χ) s = logDeriv (regularL χ) s + logDeriv u s := by
    have h_div : logDeriv (fun z : ℂ ↦ entireL χ z / u z) s =
        logDeriv (entireL χ) s - logDeriv u s :=
      logDeriv_div s h_entire hu (analyticAt_entireL χ s).differentiableAt u_diff
    rw [h_eq, h_div, sub_add_cancel]
  have u_bound : ‖logDeriv u s‖ ≤ 2 := by
    have hs_norm : 1 / 2 ≤ ‖s‖ := by
      linarith [re_le_norm s, one_div_le_one_div_of_le two_pos two_le]
    by_cases hχ : χ = 1
    · simpa [u, hχ] using (one_div_le (by linarith) two_pos).2 hs_norm
    · simp [u, hχ]
  refine ⟨h_entire, ?_⟩
  rw [h_split]
  linarith [norm_add_le (logDeriv (regularL χ) s) (logDeriv u s)]

/-- **B11.3: the zero-free region, with the table's 3-4-1 product.** The statement of
`New.eventually_norm_logDeriv_entireL_le`. -/
theorem region (χ : DirichletCharacter ℂ N) :
    ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
      entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * l ^ 25 := by
  have inv_tendsto : Tendsto (fun l : ℝ ↦ 1 / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (10 ^ 10), eventually_ge_atTop (N : ℝ),
    inv_tendsto.eventually (New.eventually_le_norm_regularL χ)] with l hl hN h_near s
  exact norm_logDeriv_entireL_le χ hl (by linarith [add_one_le_exp l]) fun _ ↦ h_near

end TableRegion.Copy

#print axioms TableRegion.exp_LSeries_w
#print axioms TableRegion.product_ge_one
#print axioms TableRegion.Copy.region
