import Mathlib

open Finset

theorem padicValNat_prod_of_ne_zero (p : ℕ) [hp : Fact p.Prime] (T : Finset ℕ)
    (hT : ∀ n ∈ T, n ≠ 0) : padicValNat p (∏ n ∈ T, n) = ∑ n ∈ T, padicValNat p n := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    have hx0 : x ≠ 0 := hT x (mem_insert_self x T)
    have hT' : ∀ n ∈ T, n ≠ 0 := fun n hn => hT n (mem_insert_of_mem hn)
    have hprod : ∏ n ∈ T, n ≠ 0 := Finset.prod_ne_zero_iff.mpr hT'
    rw [prod_insert hx, sum_insert hx, padicValNat.mul hx0 hprod, ih hT']

/-- Every product of at least `a - w` distinct numbers from `1..a` is divisible by `p` to the
ramp exponent `∑ h, (a / p ^ h - w)`. -/
theorem ramp_le_padicValNat_prod (p a w b : ℕ) [hp : Fact p.Prime] (S : Finset ℕ)
    (hS : S ⊆ Ioc 0 a) (hc : a ≤ S.card + w) :
    ∑ h ∈ Ico 1 b, (a / p ^ h - w) ≤ padicValNat p (∏ n ∈ S, n) := by
  classical
  have hpos : ∀ n ∈ S, n ≠ 0 := fun n hn => by
    have := (mem_Ioc.mp (hS hn)).1; omega
  have hcount : ∀ n ∈ S, ((Ico 1 b).filter (fun h => p ^ h ∣ n)).card ≤ padicValNat p n := by
    intro n hn
    have hsub : (Ico 1 b).filter (fun h => p ^ h ∣ n) ⊆ Ioc 0 (padicValNat p n) := by
      intro h hh
      simp only [mem_filter, mem_Ico] at hh
      have := (padicValNat_dvd_iff_le (hpos n hn)).mp hh.2
      simp only [mem_Ioc]; omega
    calc _ ≤ (Ioc 0 (padicValNat p n)).card := card_le_card hsub
      _ = _ := by simp
  have hdiv : ∀ h ∈ Ico 1 b, a / p ^ h - w ≤ (S.filter (fun n => p ^ h ∣ n)).card := by
    intro h _
    have h1 : ((Ioc 0 a).filter (fun n => p ^ h ∣ n)).card = a / p ^ h :=
      Nat.Ioc_filter_dvd_card_eq_div a (p ^ h)
    have h2 : (Ioc 0 a).filter (fun n => p ^ h ∣ n)
        ⊆ S.filter (fun n => p ^ h ∣ n) ∪ (Ioc 0 a \ S) := by
      intro n hn
      simp only [mem_filter, mem_union, mem_sdiff] at hn ⊢
      by_cases hns : n ∈ S
      · exact Or.inl ⟨hns, hn.2⟩
      · exact Or.inr ⟨hn.1, hns⟩
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 : (Ioc 0 a \ S).card = a - S.card := by
      rw [card_sdiff_of_subset hS]; simp
    omega
  calc ∑ h ∈ Ico 1 b, (a / p ^ h - w)
      ≤ ∑ h ∈ Ico 1 b, (S.filter (fun n => p ^ h ∣ n)).card := sum_le_sum hdiv
    _ = ∑ n ∈ S, ((Ico 1 b).filter (fun h => p ^ h ∣ n)).card := by
        simp only [card_filter]; exact sum_comm
    _ ≤ ∑ n ∈ S, padicValNat p n := sum_le_sum hcount
    _ = _ := (padicValNat_prod_of_ne_zero p S hpos).symm

#print axioms ramp_le_padicValNat_prod
