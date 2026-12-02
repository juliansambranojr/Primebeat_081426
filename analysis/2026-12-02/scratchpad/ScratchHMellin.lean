import Stage3.TablePiR
import Stage3.TableLiMellin
import Stage3.TableLiPart

open Complex MeasureTheory Set Filter Topology

-- names
example : Measurable (Nat.floor : ℝ → ℕ) := Nat.measurable_floor
example {f : ℕ → ℝ} : Measurable f := measurable_from_nat
example {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : ((x ^ y : ℝ) : ℂ) = (x : ℂ) ^ (y : ℂ) :=
  Complex.ofReal_cpow hx y
example {x : ℂ} (y z : ℂ) (hx : x ≠ 0) : x ^ (y + z) = x ^ y * x ^ z := Complex.cpow_add y z hx
example {a b : ℝ} (h : a ≤ b) : Ioc a b ∪ Ioi b = Ioi a := Set.Ioc_union_Ioi_eq_Ioi h
example {a : ℂ} (ha : a.re < -1) {c : ℝ} (hc : 0 < c) :
    (∫ t : ℝ in Ioi c, (t : ℂ) ^ a) = -(c : ℂ) ^ (a + 1) / (a + 1) := integral_Ioi_cpow_of_lt ha hc
example {a : ℂ} (ha : a.re < -1) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ a) (Ioi c) := integrableOn_Ioi_cpow_of_lt ha hc
example {a c : ℝ} (ha : a < -1) (hc : 0 < c) : IntegrableOn (fun t : ℝ ↦ t ^ a) (Ioi c) :=
  integrableOn_Ioi_rpow_of_lt ha hc
example {x : ℝ} (hx : 0 < x) (y : ℂ) : ‖(x : ℂ) ^ y‖ = x ^ y.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx y
example {y : ℝ} (hy : 0 ≤ y) : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
-- composed
example (n : ℕ) : 0 ≤ TablePiR.lz n := TablePiR.lz_nonneg n
example (n : ℕ) : TablePiR.lz n ≤ 1 := TablePiR.lz_le_one n
example {s : ℂ} (hs : 1 < s.re) :
    ∫ y in Set.Ioi (1 : ℝ), (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1)
      = LSeries (fun n => (TablePiR.lz n : ℂ)) s / s := TablePiR.mellin_PiR hs
example {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (-s) / (Real.log y : ℂ)) (Set.Ioi 2) :=
  TableLiMellin.J_integrable hs
example (s : ℂ) : TableLiMellin.J s = ∫ y in Set.Ioi (2 : ℝ), (y : ℂ) ^ (-s) / (Real.log y : ℂ) :=
  rfl
example {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => (Stage3.Li y : ℂ) * (y : ℂ) ^ (-s - 1)) (Set.Ioi x₀) :=
  TableLiPart.Li_mellin_integrable hx₀ hs
example {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s : ℂ} (hs : 1 < s.re) :
    ∫ y in Set.Ioi x₀, (Stage3.Li y : ℂ) * (y : ℂ) ^ (-s - 1)
      = ((Stage3.Li x₀ : ℂ) * (x₀ : ℂ) ^ (-s)
          + ∫ y in Set.Ioi x₀, (y : ℂ) ^ (-s) / (Real.log y : ℂ)) / s :=
  TableLiPart.mellin_Li hx₀ hs
example (x : ℝ) : TablePiR.PiR x = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), TablePiR.lz n := rfl
example {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (h1 : IntegrableOn f (Ioc a b))
    (h2 : IntegrableOn f (Ioi b)) :
    ∫ y in Ioi a, f y = (∫ y in Ioc a b, f y) + ∫ y in Ioi b, f y := by
  rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2,
    Set.Ioc_union_Ioi_eq_Ioi hab]
example {f : ℝ → ℂ} (c : ℂ) (X : ℝ) : ∫ y in Ioi X, c * f y = c * ∫ y in Ioi X, f y :=
  integral_const_mul c _
example (s : ℂ) : Measurable (fun y : ℝ => (y : ℂ) ^ (-s - 1)) :=
  Complex.measurable_ofReal.pow_const _
example (f : ℝ → ℝ) (hf : Measurable f) (s : ℂ) :
    AEStronglyMeasurable (fun y : ℝ => (f y : ℂ) * (y : ℂ) ^ (-s - 1)) (volume.restrict (Ioi 1)) :=
  ((Complex.measurable_ofReal.comp hf).mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
-- casts
example (P L C t : ℝ) (k : ℂ) :
    ((P - L + C * t : ℝ) : ℂ) * k = (P : ℂ) * k - (L : ℂ) * k + (C : ℂ) * ((t : ℂ) * k) := by
  push_cast; ring
example (y : ℝ) (s : ℂ) :
    ((Real.log y)⁻¹ : ℂ) * (y : ℂ) ^ (-s) = (y : ℂ) ^ (-s) / (Real.log y : ℂ) := by
  rw [div_eq_inv_mul]
example {y : ℝ} (hy : 0 < y) (θ : ℝ) (s : ℂ) :
    ((y ^ θ : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1) = (y : ℂ) ^ ((θ : ℂ) - s - 1) := by
  rw [Complex.ofReal_cpow hy.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne')]
  ring_nf
example (X θ : ℝ) (s : ℂ) :
    -(X : ℂ) ^ ((θ : ℂ) - s - 1 + 1) / ((θ : ℂ) - s - 1 + 1) = (X : ℂ) ^ ((θ : ℂ) - s) / (s - θ) := by
  rw [show (θ : ℂ) - s - 1 + 1 = (θ : ℂ) - s by ring, neg_div, ← div_neg, neg_sub]
example (s : ℂ) : (-s - 1).re = -s.re - 1 := by simp
example (θ : ℝ) (s : ℂ) : ((θ : ℂ) - s - 1).re = θ - s.re - 1 := by simp
example {y : ℝ} (hy : 0 < y) (P : ℝ) (hP : 0 ≤ P) (s : ℂ) :
    ‖(P : ℂ) * (y : ℂ) ^ (-s - 1)‖ = P * y ^ (-s.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP,
    Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp
example {y : ℝ} (hy : 0 < y) (σ : ℝ) : y * y ^ (-σ - 1) = y ^ (-σ) := by
  rw [show -σ = 1 + (-σ - 1) by ring, Real.rpow_add hy, Real.rpow_one]
  ring_nf
example {θ : ℝ} {s : ℂ} (h : θ < s.re) : s - θ ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp at this
  linarith
example {s : ℂ} (hs : 1 < s.re) : s ≠ 0 := by
  intro h; rw [h, Complex.zero_re] at hs; linarith
