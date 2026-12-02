import Mathlib

open Finset

def dsign (n : ℕ) : ℤ := (-1) ^ (Nat.digits 2 n).sum

theorem dsign_even (m : ℕ) : dsign (2 * m) = dsign m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; rfl
  · unfold dsign
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp

theorem dsign_odd (m : ℕ) : dsign (2 * m + 1) = -dsign m := by
  unfold dsign
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2, List.sum_cons, pow_add]; simp

theorem sum_range_two_mul (f : ℕ → ℤ) (N : ℕ) :
    ∑ n ∈ range (2 * N), f n = ∑ m ∈ range N, (f (2 * m) + f (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]; ring

/-- The digit sign against powers of `a`, below `2 ^ j`, is the product of `1 - a ^ (2 ^ i)`. -/
theorem dsign_gen (j : ℕ) : ∀ a : ℤ,
    ∑ n ∈ range (2 ^ j), dsign n * a ^ n = ∏ i ∈ range j, (1 - a ^ 2 ^ i) := by
  induction j with
  | zero => intro a; simp [dsign]
  | succ j ih =>
    intro a
    rw [pow_succ, mul_comm, sum_range_two_mul, prod_range_succ']
    have h : ∀ m ∈ range (2 ^ j),
        dsign (2 * m) * a ^ (2 * m) + dsign (2 * m + 1) * a ^ (2 * m + 1)
          = (dsign m * (a ^ 2) ^ m) * (1 - a) := by
      intro m _
      rw [dsign_even, dsign_odd, pow_succ, pow_mul]; ring
    rw [sum_congr rfl h, ← sum_mul, ih (a ^ 2)]
    congr 1
    · refine prod_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_succ']
    · simp

/-- An odd prime that divides `a ^ (2 ^ t) + 1` is `1` modulo `2 ^ (t + 1)`. -/
theorem class_of_dvd (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) (t : ℕ)
    (h : (p : ℤ) ∣ a ^ 2 ^ t + 1) : 2 ^ (t + 1) ∣ p - 1 := by
  have hx : ((a : ZMod p)) ^ 2 ^ t = -1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 ^ t + 1) p).mpr h
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have hne : (-1 : ZMod p) ≠ 1 := by
    haveI : Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)⟩
    exact ZMod.neg_one_ne_one
  have h0 : (a : ZMod p) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by positivity)] at hx
    exact neg_ne_zero.mpr one_ne_zero hx.symm
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : orderOf (a : ZMod p) = 2 ^ (t + 1) :=
    orderOf_eq_prime_pow (by rw [hx]; exact hne) (by rw [pow_succ, pow_mul, hx]; norm_num)
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one h0

/-- An odd prime that divides the digit-sign sum against powers of `a`, and does not divide
`a - 1`, lies in the class `1` modulo `2 ^ i` for some `1 ≤ i < j`. -/
theorem class_of_dvd_dsign_gen (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a : ℤ) (j : ℕ)
    (h1 : ¬ (p : ℤ) ∣ a - 1)
    (h : (p : ℤ) ∣ ∑ n ∈ range (2 ^ j), dsign n * a ^ n) :
    ∃ i, 1 ≤ i ∧ i < j ∧ 2 ^ i ∣ p - 1 := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  rw [dsign_gen] at h
  obtain ⟨i, hi, hd⟩ := (Prime.dvd_finset_prod_iff hpz _).mp h
  have key : ∀ i, (p : ℤ) ∣ 1 - a ^ 2 ^ i → ∃ k, 1 ≤ k ∧ k ≤ i ∧ 2 ^ k ∣ p - 1 := by
    intro i
    induction i with
    | zero =>
      intro hd; exfalso; apply h1
      have : a - 1 = -(1 - a ^ 2 ^ 0) := by ring
      rw [this]; exact (dvd_neg).mpr hd
    | succ i ih =>
      intro hd
      have hf : (1 : ℤ) - a ^ 2 ^ (i + 1) = (1 - a ^ 2 ^ i) * (a ^ 2 ^ i + 1) := by
        rw [pow_succ, pow_mul]; ring
      rw [hf] at hd
      rcases hpz.dvd_or_dvd hd with h' | h'
      · obtain ⟨k, hk1, hk2, hk3⟩ := ih h'
        exact ⟨k, hk1, by omega, hk3⟩
      · exact ⟨i + 1, by omega, le_refl _, class_of_dvd p hp2 a i h'⟩
  obtain ⟨k, hk1, hk2, hk3⟩ := key i hd
  exact ⟨k, hk1, lt_of_le_of_lt hk2 (mem_range.mp hi), hk3⟩

#print axioms dsign_gen
#print axioms class_of_dvd_dsign_gen
