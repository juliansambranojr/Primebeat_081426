import Stage3.PsiTail
import Stage3.TargetTransfer

open scoped ArithmeticFunction.vonMangoldt Chebyshev
open Finset MeasureTheory Filter Topology

example {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun u : ℝ => -(1 + Real.log u)⁻¹) (1 / (t * (1 + Real.log t) ^ 2)) t := by
  have ht0 : 0 < t := by linarith
  have hL : 0 ≤ Real.log t := Real.log_nonneg ht
  have hpos : 0 < 1 + Real.log t := by linarith
  have h1 : HasDerivAt (fun u => 1 + Real.log u) (t⁻¹) t :=
    (Real.hasDerivAt_log (ne_of_gt ht0)).const_add 1
  have h2 := (h1.inv (ne_of_gt hpos)).neg
  refine h2.congr_deriv ?_
  field_simp

example : Tendsto (fun u : ℝ => -(1 + Real.log u)⁻¹) atTop (𝓝 0) := by
  have := (tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left _ 1 Real.tendsto_log_atTop)).neg
  simpa [neg_zero] using this

example {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : x ^ (-y) = (x ^ y)⁻¹ := Real.rpow_neg hx y
example (x : ℝ) : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_two x
example {x y z : ℝ} (hx : 1 ≤ x) (hyz : y ≤ z) : x ^ y ≤ x ^ z :=
  Real.rpow_le_rpow_of_exponent_le hx hyz
example {x y : ℝ} (hy : 0 < y) : x ≤ Real.log y ↔ Real.exp x ≤ y := Real.le_log_iff_exp_le hy

example (t : ℝ) : WindowsOfRH.E t = ψ t - t := rfl
example : ℝ := WindowsOfRH.c0
example (y : ℝ) : WindowsOfRH.r y = -y * ∫ t in Set.Ioi y, WindowsOfRH.E t / t ^ 2 := rfl
example (h : PsiLogSaving.StmtPsiLogSaving) : ∃ y₀ : ℝ, 1 < y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
    |WindowsOfRH.r y| ≤ y * (Real.log y ^ (-(2 : ℝ)) / 2) := PsiTail.r_le_of_saving h two_pos
example : PsiLogSaving.StmtPsiLogSaving := PsiLogSaving.psiLogSaving
example (hT : TargetTransfer.StmtTransfer) (hL : TargetTransfer.StmtGLogSaving) :
    RiemannHypothesis := TargetTransfer.rh_of_transfer hT hL
example (σ : ℝ) : ℂ := LandauMellinG.Phi σ
example {y : ℝ} (hy : 0 < y) (σ : ℝ) :
    (y : ℂ) * (y : ℂ) ^ (-(σ : ℂ) - 1) = (y : ℂ) ^ (-(σ : ℂ)) := WindowsOfRH.mul_cpow_eq hy σ
example (hint : IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1)) {y : ℝ}
    (hy : 1 < y) : |WindowsOfRH.r y| ≤ y * ∫ t in Set.Ioi 1, |WindowsOfRH.E t / t ^ 2| := by
  have hy0 : 0 < y := by linarith
  simp only [WindowsOfRH.r]
  rw [abs_mul, abs_neg, abs_of_pos hy0]
  refine mul_le_mul_of_nonneg_left ?_ hy0.le
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact setIntegral_mono_set hint.abs (ae_of_all _ fun _ => abs_nonneg _)
    (Set.Ioi_subset_Ioi hy.le).eventuallyLE
