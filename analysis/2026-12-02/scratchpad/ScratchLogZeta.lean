import Stage3.TablePiR

open Complex Filter Topology
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

example (n : ℕ) : TablePiR.lz n ≤ 1 := TablePiR.lz_le_one n
example (n : ℕ) : 0 ≤ TablePiR.lz n := TablePiR.lz_nonneg n
example (n : ℕ) : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
example (n : ℕ) : Λ n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
example (n : ℕ) : Real.log n = Complex.log n := Complex.natCast_log
example (n : ℕ) : LSeries.logMul (fun n => (TablePiR.lz n : ℂ)) n
    = Complex.log n * (TablePiR.lz n : ℂ) := rfl
example {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (Λ n : ℂ)) s = - deriv riemannZeta s / riemannZeta s :=
  ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
example {f : ℕ → ℂ} {s : ℂ} (h : LSeries.abscissaOfAbsConv f < s.re) :
    HasDerivAt (LSeries f) (-LSeries (LSeries.logMul f) s) s := LSeries_hasDerivAt h
example {f : ℕ → ℂ} (ha : LSeries.abscissaOfAbsConv f < ⊤) :
    Tendsto (fun x : ℝ ↦ LSeries f x) atTop (nhds (f 1)) := LSeries.tendsto_atTop ha
example {f : ℕ → ℂ} (h : ∃ C, ∀ n ≠ 0, ‖f n‖ ≤ C) : LSeries.abscissaOfAbsConv f ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const h
example {s : ℂ} (hs : 1 < s.re) : LSeries 1 s = riemannZeta s := LSeries_one_eq_riemannZeta hs
example {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ riemannZeta s :=
  differentiableAt_riemannZeta hs
example {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs
example : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
example : IsPreconnected {s : ℂ | 1 < s.re} := (convex_halfSpace_re_gt 1).isPreconnected
example (F : ℂ → ℂ) (hd : DifferentiableOn ℂ F {s : ℂ | 1 < s.re})
    (h0 : Set.EqOn (deriv F) 0 {s : ℂ | 1 < s.re}) : ∃ a, ∀ x ∈ {s : ℂ | 1 < s.re}, F x = a :=
  IsOpen.exists_is_const_of_deriv_eq_zero (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt 1).isPreconnected hd h0
example (x : ℝ) (h : LSeries.abscissaOfAbsConv (fun n => (TablePiR.lz n : ℂ)) ≤ 1) (hx : 1 < x) :
    LSeries.abscissaOfAbsConv (fun n => (TablePiR.lz n : ℂ)) < ((x : ℂ).re : EReal) := by
  rw [Complex.ofReal_re]; exact lt_of_le_of_lt h (by exact_mod_cast hx)
example (n : ℕ) : ‖(TablePiR.lz n : ℂ)‖ = |TablePiR.lz n| := by
  rw [Complex.norm_real, Real.norm_eq_abs]
example : TablePiR.lz 1 = 0 := by simp [TablePiR.lz]
example (a b : ℂ) (h : b ≠ 0) : b * (a / b) = a := mul_div_cancel₀ a h
example : LSeries.abscissaOfAbsConv (fun n => (TablePiR.lz n : ℂ)) < ⊤ :=
  lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (TablePiR.lz_nonneg n)]
    exact TablePiR.lz_le_one n⟩) (EReal.coe_lt_top 1)
example : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => by simp⟩
example {s : ℂ} (hs : 1 < s.re) : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < s.re :=
  lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => by simp⟩)
    (by exact_mod_cast hs)
example (g : ℝ → ℂ) (a : ℂ) (h : Tendsto g atTop (𝓝 a)) :
    Tendsto (fun x => Complex.exp (-g x)) atTop (𝓝 (Complex.exp (-a))) := h.neg.cexp
