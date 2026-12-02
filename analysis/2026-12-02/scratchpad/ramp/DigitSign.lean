import Mathlib

open Finset

/-- The digit sign: `+1` when `n` has an even number of binary ones, `-1` when odd. -/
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

/-- The digit sign summed over the class `a` mod 3, below `2 ^ j`. -/
def B (a j : ℕ) : ℤ := ∑ n ∈ range (2 ^ j), if n % 3 = a then dsign n else 0

theorem sum_range_two_mul (f : ℕ → ℤ) (N : ℕ) :
    ∑ n ∈ range (2 * N), f n = ∑ m ∈ range N, (f (2 * m) + f (2 * m + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]; ring

theorem B_step (a a0 a1 j : ℕ) (h0 : ∀ m, (2 * m) % 3 = a ↔ m % 3 = a0)
    (h1 : ∀ m, (2 * m + 1) % 3 = a ↔ m % 3 = a1) :
    B a (j + 1) = B a0 j - B a1 j := by
  unfold B
  rw [pow_succ, mul_comm, sum_range_two_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [dsign_even, dsign_odd]
  simp only [h0 m, h1 m]
  split_ifs <;> ring

theorem B0_step (j : ℕ) : B 0 (j + 1) = B 0 j - B 1 j :=
  B_step 0 0 1 j (fun m => by omega) (fun m => by omega)
theorem B1_step (j : ℕ) : B 1 (j + 1) = B 2 j - B 0 j :=
  B_step 1 2 0 j (fun m => by omega) (fun m => by omega)
theorem B2_step (j : ℕ) : B 2 (j + 1) = B 1 j - B 2 j :=
  B_step 2 1 2 j (fun m => by omega) (fun m => by omega)

/-- Odd length `2k+1`: multiples of 3 carry `3^k`, the class `6k+1` side carries `-3^k`,
the other class carries `0`. -/
theorem B_odd (k : ℕ) : B 0 (2 * k + 1) = 3 ^ k ∧ B 1 (2 * k + 1) = -3 ^ k ∧ B 2 (2 * k + 1) = 0 := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [B0_step]; simp [B, dsign]
    · rw [B1_step]; simp [B, dsign]
    · rw [B2_step]; simp [B, dsign]
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring]
    have a0 := B0_step (2 * k + 1)
    have a1 := B1_step (2 * k + 1)
    have a2 := B2_step (2 * k + 1)
    have b0 := B0_step (2 * k + 1 + 1)
    have b1 := B1_step (2 * k + 1 + 1)
    have b2 := B2_step (2 * k + 1 + 1)
    rw [pow_succ]
    refine ⟨by linarith, by linarith, by linarith⟩

/-- Even length `2k+2`, that is below `4^(k+1)`: multiples of 3 carry `2·3^k`,
each of the two classes coprime to 3 carries `-3^k`. -/
theorem B_even (k : ℕ) :
    B 0 (2 * k + 2) = 2 * 3 ^ k ∧ B 1 (2 * k + 2) = -3 ^ k ∧ B 2 (2 * k + 2) = -3 ^ k := by
  obtain ⟨h0, h1, h2⟩ := B_odd k
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring]
  refine ⟨?_, ?_, ?_⟩
  · rw [B0_step, h0, h1]; ring
  · rw [B1_step, h0, h2]; ring
  · rw [B2_step, h1, h2]; ring

#print axioms B_odd
#print axioms B_even
