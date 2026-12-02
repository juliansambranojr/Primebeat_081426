import Stage3.HalfClean

open Complex MeasureTheory Set Filter Topology

example {s : ℂ} (hs : 1 < s.re) : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
example {s : ℂ} (hs0 : s ≠ 0) : -s - 1 ≠ -1 := fun h => hs0 (by linear_combination -h)
example {y σ : ℝ} (hy : 0 < y) : y * y ^ (-σ - 1) = y ^ (-σ) := by
  have h := Real.rpow_add hy 1 (-σ - 1)
  rw [Real.rpow_one] at h
  rw [← h]; congr 1; ring
example (L a I s : ℂ) : 0 - L * (a / -s) - (-s)⁻¹ * I = (L * a + I) / s := by ring
example (L y a s : ℂ) : (-s)⁻¹ * (a / L) = 1 / L * (a / -s) := by ring
example (x₀ : ℝ) (c : ℂ) (f : ℝ → ℂ) : ∫ y in Set.Ioi x₀, c * f y = c * ∫ y in Set.Ioi x₀, f y :=
  integral_const_mul c f
example (x₀ : ℝ) (f g : ℝ → ℂ) (h : EqOn f g (Set.Ioi x₀)) :
    ∫ y in Set.Ioi x₀, f y = ∫ y in Set.Ioi x₀, g y := setIntegral_congr_fun measurableSet_Ioi h
example (y : ℝ) : (((1 / Real.log y : ℝ)) : ℂ) = 1 / (Real.log y : ℂ) := by
  rw [Complex.ofReal_div, Complex.ofReal_one]
example {x₀ : ℝ} (hx₀ : 2 ≤ x₀) : ContinuousOn (fun y : ℝ => (Stage3.Li y : ℂ)) (Set.Ioi x₀) :=
  fun y hy => ((Stage3.hasDerivAt_Li (by have : x₀ < y := hy; linarith)).ofReal_comp).continuousAt.continuousWithinAt
example (w : ℂ) : Measurable (fun y : ℝ => (y : ℂ) ^ w) := Complex.measurable_ofReal.pow_const w
