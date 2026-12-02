import Mathlib
import Stage3.SelfBound

open Finset

namespace TableGcd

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


theorem ramp_eq (w : ℕ → ℝ) (j k : ℕ) :
    ∑ p ∈ Icc 1 j, w p * ((j / p - k : ℕ) : ℝ)
      = ∑ p ∈ Icc 1 j, w p * ((j / p : ℕ) : ℝ)
        - ∑ i ∈ Icc 1 k, ∑ p ∈ Icc 1 (j / i), w p := by
  have key : ∑ i ∈ Icc 1 k, ∑ p ∈ Icc 1 (j / i), w p
      = ∑ p ∈ Icc 1 j, w p * ((min k (j / p) : ℕ) : ℝ) := by
    have h1 : ∀ i ∈ Icc 1 k, ∑ p ∈ Icc 1 (j / i), w p
        = ∑ p ∈ Icc 1 j, if p ≤ j / i then w p else 0 := by
      intro i _
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext p
      simp only [mem_filter, mem_Icc]
      have := Nat.div_le_self j i
      constructor
      · rintro ⟨hp, hle⟩
        exact ⟨⟨hp, le_trans hle this⟩, hle⟩
      · rintro ⟨⟨hp, _⟩, hle⟩
        exact ⟨hp, hle⟩
    rw [sum_congr rfl h1, sum_comm]
    apply sum_congr rfl
    intro p hp
    have hpp : 0 < p := (mem_Icc.mp hp).1
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have : (Icc 1 k).filter (fun i => p ≤ j / i) = Icc 1 (min k (j / p)) := by
      ext i
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h1, hk⟩, h⟩
        refine ⟨h1, le_min hk ?_⟩
        rw [Nat.le_div_iff_mul_le hpp]
        have := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mp h
        linarith [mul_comm i p]
      · rintro ⟨h1, h⟩
        refine ⟨⟨h1, le_trans h (min_le_left _ _)⟩, ?_⟩
        rw [Nat.le_div_iff_mul_le (by omega)]
        have := (Nat.le_div_iff_mul_le hpp).mp (le_trans h (min_le_right _ _))
        linarith [mul_comm i p]
    rw [this, Nat.card_Icc]; simp
  rw [key, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [← mul_sub]
  congr 1
  have h : (j / p - k) + min k (j / p) = j / p := by omega
  have h2 : ((j / p - k : ℕ) : ℝ) + ((min k (j / p) : ℕ) : ℝ) = ((j / p : ℕ) : ℝ) := by
    exact_mod_cast h
  linarith



open ArithmeticFunction

/-- The prime under a prime power, `1` elsewhere: `log (g n) = Λ n`. -/
def g (n : ℕ) : ℕ := if IsPrimePow n then n.minFac else 1

/-- The table's integer at order `a` and cut `w`. -/
def G (a w : ℕ) : ℕ := ∏ n ∈ Icc 1 a, g n ^ (a / n - w)

theorem g_pos (n : ℕ) : 0 < g n := by
  unfold g; split_ifs
  · exact Nat.minFac_pos n
  · exact Nat.one_pos

theorem G_pos (a w : ℕ) : 0 < G a w := Finset.prod_pos fun n _ => pow_pos (g_pos n) _

theorem log_g (n : ℕ) : Real.log (g n) = vonMangoldt n := by
  unfold g; rw [vonMangoldt_apply]; split_ifs <;> simp

theorem log_G (a w : ℕ) :
    Real.log (G a w) = ∑ n ∈ Icc 1 a, vonMangoldt n * ((a / n - w : ℕ) : ℝ) := by
  unfold G
  push_cast
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Real.log_pow, log_g, mul_comm]
  · intro n _
    have := g_pos n
    positivity

theorem padicValNat_prod_fn (p : ℕ) [hp : Fact p.Prime] (T : Finset ℕ) (f : ℕ → ℕ)
    (hT : ∀ n ∈ T, f n ≠ 0) : padicValNat p (∏ n ∈ T, f n) = ∑ n ∈ T, padicValNat p (f n) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    have hx0 : f x ≠ 0 := hT x (mem_insert_self x T)
    have hT' : ∀ n ∈ T, f n ≠ 0 := fun n hn => hT n (mem_insert_of_mem hn)
    have hprod : ∏ n ∈ T, f n ≠ 0 := Finset.prod_ne_zero_iff.mpr hT'
    rw [prod_insert hx, sum_insert hx, padicValNat.mul hx0 hprod, ih hT']

theorem padic_g (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    padicValNat p (g n) = if IsPrimePow n ∧ n.minFac = p then 1 else 0 := by
  unfold g
  by_cases h : IsPrimePow n
  · rw [if_pos h]
    by_cases hq : n.minFac = p
    · rw [if_pos ⟨h, hq⟩, hq, padicValNat_self]
    · rw [if_neg (fun hh => hq hh.2)]
      haveI : Fact n.minFac.Prime := ⟨Nat.minFac_prime h.ne_one⟩
      exact padicValNat_primes (fun e => hq e.symm)
  · rw [if_neg h, if_neg (fun hh => h hh.1)]; simp

theorem padic_G_le (p : ℕ) [hp : Fact p.Prime] (a w : ℕ) :
    padicValNat p (G a w) ≤ ∑ h ∈ Ico 1 (a + 1), (a / p ^ h - w) := by
  classical
  unfold G
  rw [padicValNat_prod_fn p _ _ (fun n _ => (pow_pos (g_pos n) _).ne')]
  have h1 : ∀ n ∈ Icc 1 a, padicValNat p (g n ^ (a / n - w))
      = if IsPrimePow n ∧ n.minFac = p then (a / n - w) else 0 := by
    intro n _
    rw [padicValNat.pow, padic_g]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have hsub : (Icc 1 a).filter (fun n => IsPrimePow n ∧ n.minFac = p)
      ⊆ (Ico 1 (a + 1)).image (fun h => p ^ h) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨_, hna⟩, hpp, hmin⟩ := hn
    obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hqp : q = p := by rw [← hmin, hq.pow_minFac hk.ne']
    subst hqp
    have hlt : k < q ^ k := Nat.lt_pow_self hq.one_lt
    simp only [mem_image, mem_Ico]
    exact ⟨k, ⟨hk, by omega⟩, rfl⟩
  calc _ ≤ ∑ n ∈ (Ico 1 (a + 1)).image (fun h => p ^ h), (a / n - w) :=
        Finset.sum_le_sum_of_subset hsub
    _ = _ := Finset.sum_image fun x _ y _ hxy => Nat.pow_right_injective hp.out.two_le hxy

/-- **The table's integer divides every product of all but `w` of the numbers up to `a`.** -/
theorem G_dvd_prod (a w : ℕ) (S : Finset ℕ) (hS : S ⊆ Ioc 0 a) (hc : a ≤ S.card + w) :
    G a w ∣ ∏ n ∈ S, n := by
  have hP0 : ∏ n ∈ S, n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n hn => by
    have := (mem_Ioc.mp (hS hn)).1; omega
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 := (padicValNat_dvd_iff_le (G_pos a w).ne').mp hk
  have h2 := padic_G_le p a w
  have h3 := ramp_le_padicValNat_prod p a w (a + 1) S hS hc
  exact (padicValNat_dvd_iff_le hP0).mpr (by omega)

/-- **The size of the table's integer is the rows.** `log G = log a! − ∑_{i ≤ w} ψ(a / i)`. -/
theorem log_G_eq_rows (a w : ℕ) :
    Real.log (G a w) = ∑ n ∈ Icc 1 a, Real.log (n : ℝ)
      - ∑ i ∈ Icc 1 w, ∑ n ∈ Icc 1 (a / i), vonMangoldt n := by
  rw [log_G, ramp_eq, SelfBound.log_sum_eq]

/-- **A floor on `w` rows from one nonzero integer.** Let `D ≠ 0` be an integer combination of
products, each of all but at most `w` of the numbers `1, …, a`. Then
`∑_{i ≤ w} ψ(a / i) ≥ log a! − log |D|`. -/
theorem rows_floor_of_combination (a w : ℕ) {ι : Type*} (J : Finset ι) (c : ι → ℤ)
    (S : ι → Finset ℕ) (hS : ∀ j ∈ J, S j ⊆ Ioc 0 a ∧ a ≤ (S j).card + w)
    (hD : ∑ j ∈ J, c j * ((∏ n ∈ S j, n : ℕ) : ℤ) ≠ 0) :
    ∑ n ∈ Icc 1 a, Real.log (n : ℝ) - Real.log |((∑ j ∈ J, c j * ((∏ n ∈ S j, n : ℕ) : ℤ) : ℤ) : ℝ)|
      ≤ ∑ i ∈ Icc 1 w, ∑ n ∈ Icc 1 (a / i), vonMangoldt n := by
  set D : ℤ := ∑ j ∈ J, c j * ((∏ n ∈ S j, n : ℕ) : ℤ) with hDdef
  have hdvd : ((G a w : ℕ) : ℤ) ∣ D := by
    refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right ?_ _
    exact Int.natCast_dvd_natCast.mpr (G_dvd_prod a w (S j) (hS j hj).1 (hS j hj).2)
  have hle : G a w ≤ D.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    rw [Int.natAbs_natCast] at this
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hD) this
  have hcast : ((D.natAbs : ℕ) : ℝ) = |(D : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hGpos : (0 : ℝ) < G a w := by exact_mod_cast G_pos a w
  have hlog : Real.log (G a w) ≤ Real.log |(D : ℝ)| := by
    rw [← hcast]; exact Real.log_le_log hGpos (by exact_mod_cast hle)
  rw [log_G_eq_rows] at hlog
  linarith

end TableGcd

#print axioms TableGcd.G_dvd_prod
#print axioms TableGcd.log_G_eq_rows
#print axioms TableGcd.rows_floor_of_combination

