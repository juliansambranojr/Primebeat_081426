import Mathlib

open Finset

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


/-- The ramp at order `j` and cut `k`. -/
noncomputable def ramp (w : ℕ → ℝ) (j k : ℕ) : ℝ :=
  ∑ p ∈ Icc 1 j, w p * ((j / p - k : ℕ) : ℝ)

/-- One row from two ramps: the sum of `w` up to `x`, from the orders `i * x` at cuts `i - 1`, `i`. -/
theorem ramp_row (w : ℕ → ℝ) (x i : ℕ) (hi : 1 ≤ i) :
    ramp w (i * x) (i - 1) - ramp w (i * x) i = ∑ p ∈ Icc 1 x, w p := by
  unfold ramp
  rw [ramp_eq, ramp_eq]
  have h : Icc 1 i = insert i (Icc 1 (i - 1)) := by
    ext a; simp only [mem_Icc, mem_insert]; omega
  rw [h, sum_insert (by simp only [mem_Icc]; omega), Nat.mul_div_cancel_left x (by omega)]
  ring

/-- `m` copies of one row: the row sum at `x`, `m` times, from the ramps at orders `x, 2x, …, m x`. -/
theorem ramp_copies (w : ℕ → ℝ) (x m : ℕ) :
    ∑ i ∈ Icc 1 m, (ramp w (i * x) (i - 1) - ramp w (i * x) i) = m * ∑ p ∈ Icc 1 x, w p := by
  rw [sum_congr rfl (fun i hi => ramp_row w x i (mem_Icc.mp hi).1), sum_const, Nat.card_Icc]
  simp

#print axioms ramp_copies
