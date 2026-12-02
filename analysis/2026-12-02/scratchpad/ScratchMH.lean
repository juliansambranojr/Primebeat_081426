import Mathlib
open MeasureTheory Set

example {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx hε
example {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) : x ^ (y * z) = (x ^ y) ^ z := Real.rpow_mul hx y z
example (x : ℝ) (n : ℕ) : x ^ (n : ℝ) = x ^ n := Real.rpow_natCast x n
example {x : ℝ} (hx : 0 < x) (y z : ℝ) : x ^ (y + z) = x ^ y * x ^ z := Real.rpow_add hx y z
example {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := pow_le_pow_left₀ ha hab n
example {x z : ℝ} (hx : 1 ≤ x) (hz : z ≤ 0) : x ^ z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx hz
example {x : ℝ} (hx : 0 < x) (y : ℂ) : ‖(x : ℂ) ^ y‖ = x ^ y.re := Complex.norm_cpow_eq_rpow_re_of_pos hx y
example {y a b : ℝ} (hy : 1 ≤ y) (h : a ≤ b) : y ^ a ≤ y ^ b := Real.rpow_le_rpow_of_exponent_le hy h
-- casts at the module's types
example {y : ℝ} (z : ℂ) (hy0 : 0 < y) : ‖(y : ℂ) ^ (-z - 1)‖ = y ^ (-z.re - 1) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]; simp
example {y : ℝ} (hy : 1 ≤ y) (k : ℕ) : ‖(-(Real.log y : ℂ)) ^ k‖ = Real.log y ^ k := by
  rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hy)]
example (r : ℝ) : ‖(r : ℂ)‖ = |r| := by rw [Complex.norm_real, Real.norm_eq_abs]
example {y σ₀ : ℝ} (hy0 : 0 < y) (H : ℝ) : ‖H * y ^ (-σ₀ - 1)‖ = |H| * y ^ (-σ₀ - 1) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
example {y σ₀ : ℝ} (hy0 : 0 < y) (z : ℂ) :
    y ^ (-z.re - 1) = y ^ (-σ₀ - 1) * y ^ (-(z.re - σ₀)) := by
  rw [← Real.rpow_add hy0]; ring_nf
example {y σ : ℝ} (hy0 : 0 ≤ y) : ((y ^ (-σ - 1) : ℝ) : ℂ) = (y : ℂ) ^ (-(σ : ℂ) - 1) := by
  rw [Complex.ofReal_cpow hy0]; push_cast; rfl
example {k : ℕ} {δ y : ℝ} (hk : 0 < k) (hδ : 0 < δ) :
    ((k : ℝ) / δ) * y ^ (δ / k) = y ^ (δ / k) / (δ / k) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp
example {k : ℕ} {δ y : ℝ} (hk : 0 < k) (hy : 1 ≤ y) : (y ^ (δ / k)) ^ k = y ^ δ := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), div_mul_cancel₀ δ hkR.ne']
example {δ y : ℝ} (hy0 : 0 < y) : y ^ δ * y ^ (-δ) = 1 := by
  rw [← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero]
example {H : ℝ → ℝ} {X : ℝ} (k : ℕ) (s : ℂ)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X))) :
    AEStronglyMeasurable (fun y : ℝ => (H y : ℂ) * (-(Real.log y : ℂ)) ^ k * (y : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi X)) :=
  (hm.mul ((Complex.measurable_ofReal.comp Real.measurable_log).neg.pow_const k).aestronglyMeasurable).mul
    (Complex.measurable_ofReal.pow_const (-s - 1)).aestronglyMeasurable
example {H : ℝ → ℝ} {X σ₀ c : ℝ} (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Set.Ioi X)) :
    Integrable (fun y => c * ‖H y * y ^ (-σ₀ - 1)‖) (volume.restrict (Set.Ioi X)) :=
  hint.norm.const_mul c
example (k : ℕ) (δ : ℝ) : ((((0 : ℕ) : ℝ) / δ) ^ 0 + 1 : ℝ) = 2 := by norm_num
