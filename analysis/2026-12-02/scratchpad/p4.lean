import Mathlib
open Set MeasureTheory
#check @Filter.EventuallyEqSet.inter
#check @MeasureTheory.Ioi_ae_eq_Ici
example (n : ℝ) : (Ioi (1 : ℝ) ∩ Ioi n : Set ℝ) =ᵐ[volume] (Ioi 1 ∩ Ici n : Set ℝ) := by
  exact (Filter.EventuallyEq.refl _ _).inter Ioi_ae_eq_Ici
example (n : ℝ) : (Ioi (1 : ℝ) ∩ Ici n : Set ℝ) =ᵐ[volume] (Ioi 1 ∩ Ioi n : Set ℝ) := by
  exact Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ _) Ioi_ae_eq_Ici.symm
example (n : ℝ) : (Ioi (1 : ℝ) ∩ Ici n : Set ℝ) =ᵐ[volume] (Ioi 1 ∩ Ioi n : Set ℝ) := by
  exact (Filter.EventuallyEq.refl _ _).inter Ioi_ae_eq_Ici.symm
