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

/-- The digit sign splits over the low `s` digits `c` and the rest `m`. -/
theorem dsign_split (s : ℕ) : ∀ c m : ℕ, c < 2 ^ s → dsign (2 ^ s * m + c) = dsign c * dsign m := by
  induction s with
  | zero => intro c m hc; simp at hc; subst hc; simp [dsign]
  | succ s ih =>
    intro c m hc
    obtain ⟨c', b, hb, rfl⟩ : ∃ c' b, b < 2 ∧ c = 2 * c' + b := ⟨c / 2, c % 2, by omega, by omega⟩
    have hc' : c' < 2 ^ s := by rw [pow_succ] at hc; omega
    have e : 2 ^ (s + 1) * m + (2 * c' + b) = 2 * (2 ^ s * m + c') + b := by rw [pow_succ]; ring
    rw [e]
    interval_cases b
    · rw [add_zero, add_zero, dsign_even, dsign_even]; exact ih c' m hc'
    · rw [dsign_odd, dsign_odd, ih c' m hc']; ring

/-- One cell of the table of classes: column `c` modulo `2 ^ s`, row `a` modulo 3. The digit sign
summed over the cell, below `2 ^ s * N`, is the digit sign of the column times a sum over one row. -/
theorem dsign_cell (s N c a : ℕ) (hc : c < 2 ^ s) :
    ∑ n ∈ (range (2 ^ s * N)).filter (fun n => n % 2 ^ s = c ∧ n % 3 = a), dsign n
      = dsign c * ∑ m ∈ (range N).filter (fun m => (2 ^ s * m + c) % 3 = a), dsign m := by
  rw [mul_sum]
  have hpos : 0 < 2 ^ s := by positivity
  refine sum_nbij' (fun n => n / 2 ^ s) (fun m => 2 ^ s * m + c) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_range] at hn ⊢
    obtain ⟨hn1, hn2, hn3⟩ := hn
    refine ⟨Nat.div_lt_of_lt_mul hn1, ?_⟩
    have := Nat.div_add_mod n (2 ^ s)
    rw [hn2] at this; rw [this]; exact hn3
  · intro m hm
    simp only [mem_filter, mem_range] at hm ⊢
    refine ⟨?_, ?_, hm.2⟩
    · calc 2 ^ s * m + c < 2 ^ s * m + 2 ^ s := by omega
        _ = 2 ^ s * (m + 1) := by ring
        _ ≤ 2 ^ s * N := Nat.mul_le_mul_left _ hm.1
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    have := Nat.div_add_mod n (2 ^ s)
    rw [hn.2.1] at this; exact this
  · intro m _
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hc, add_zero]
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    have := Nat.div_add_mod n (2 ^ s)
    rw [hn.2.1] at this
    rw [← dsign_split s c (n / 2 ^ s) hc, this]

#print axioms dsign_cell
