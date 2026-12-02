import Mathlib

open Complex

/-- One prime moved from `p` up to `p'`: its term changes by at most `‖s‖ · p^(−σ−1) · (p' − p)`. -/
theorem move_bound (s : ℂ) (hs : s ≠ 0) (hre : 0 ≤ s.re) (p p' : ℝ) (hp : 1 ≤ p) (hpp : p ≤ p') :
    ‖(p' : ℂ) ^ (-s) - (p : ℂ) ^ (-s)‖ ≤ ‖s‖ * p ^ (-s.re - 1) * (p' - p) := by
  have hs' : (-s) ≠ 0 := neg_ne_zero.mpr hs
  have hd : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t :=
    fun t ht => hasDerivAt_ofReal_cpow_const ht.ne' hs'
  have bound : ∀ t ∈ Set.Icc p p', ‖-s * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * p ^ (-s.re - 1) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have : (-s - 1).re = -s.re - 1 := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) ht.1 (by linarith)) (norm_nonneg _)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y : ℝ => (y : ℂ) ^ (-s)) (f' := fun t : ℝ => -s * (t : ℂ) ^ (-s - 1))
    (s := Set.Icc p p') (C := ‖s‖ * p ^ (-s.re - 1))
    (fun t ht => (hd t (by linarith [ht.1])).hasDerivWithinAt) bound (convex_Icc p p')
    (Set.left_mem_Icc.mpr hpp) (Set.right_mem_Icc.mpr hpp)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hpp)] using this

/-- Unit 0684 in Lean: primes moved inside square-root windows change the prime sum by a series
that converges wherever `∑ p^(−σ−1/2)` does. -/
theorem window_summable (s : ℂ) (hs : s ≠ 0) (hre : 0 ≤ s.re) (p p' : ℕ → ℝ)
    (h1 : ∀ k, 1 ≤ p k) (h2 : ∀ k, p k ≤ p' k) (h3 : ∀ k, p' k - p k ≤ Real.sqrt (p k))
    (hsum : Summable fun k => p k ^ (-s.re - 1 / 2)) :
    Summable fun k => ‖(p' k : ℂ) ^ (-s) - (p k : ℂ) ^ (-s)‖ := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) (hsum.mul_left ‖s‖)
  have hpos : 0 < p k := by linarith [h1 k]
  have hnn : 0 ≤ ‖s‖ * p k ^ (-s.re - 1) :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hpos.le _)
  calc ‖(p' k : ℂ) ^ (-s) - (p k : ℂ) ^ (-s)‖
      ≤ ‖s‖ * p k ^ (-s.re - 1) * (p' k - p k) := move_bound s hs hre _ _ (h1 k) (h2 k)
    _ ≤ ‖s‖ * p k ^ (-s.re - 1) * Real.sqrt (p k) := mul_le_mul_of_nonneg_left (h3 k) hnn
    _ = ‖s‖ * p k ^ (-s.re - 1 / 2) := by
        rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hpos]; ring_nf


/-- Two places in one window `[L, L + √L]`: the terms differ by at most `‖s‖ · L^(−σ−1/2)`. -/
theorem window_pair_bound (s : ℂ) (hs : s ≠ 0) (hre : 0 ≤ s.re) (L p p' : ℝ) (hL : 1 ≤ L)
    (hp : L ≤ p ∧ p ≤ L + Real.sqrt L) (hp' : L ≤ p' ∧ p' ≤ L + Real.sqrt L) :
    ‖(p' : ℂ) ^ (-s) - (p : ℂ) ^ (-s)‖ ≤ ‖s‖ * L ^ (-s.re - 1 / 2) := by
  have hLpos : 0 < L := by linarith
  have key : ∀ a b : ℝ, L ≤ a → a ≤ b → b ≤ L + Real.sqrt L →
      ‖(b : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ ≤ ‖s‖ * L ^ (-s.re - 1 / 2) := by
    intro a b ha hab hb
    have h1 := move_bound s hs hre a b (by linarith) hab
    have h2 : a ^ (-s.re - 1) ≤ L ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hLpos ha (by linarith)
    have h3 : b - a ≤ Real.sqrt L := by linarith
    have h4 : ‖s‖ * a ^ (-s.re - 1) * (b - a) ≤ ‖s‖ * L ^ (-s.re - 1) * Real.sqrt L :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) h3 (by linarith)
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hLpos.le _))
    have h5 : ‖s‖ * L ^ (-s.re - 1) * Real.sqrt L = ‖s‖ * L ^ (-s.re - 1 / 2) := by
      rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hLpos]; ring_nf
    linarith
  rcases le_total p p' with h | h
  · exact key p p' hp.1 h hp'.2
  · rw [norm_sub_rev]; exact key p' p hp'.1 h hp.2

/-- Unit 0684 in Lean, both directions, no summability hypothesis: two placements of the primes
inside the same square-root windows give prime sums that differ by a convergent series on `σ > 1/2`.
The `k`-th window starts at or above `k + 1`. -/
theorem window_summable_of_count (s : ℂ) (hσ : 1 / 2 < s.re) (L p p' : ℕ → ℝ)
    (hL : ∀ k : ℕ, (k : ℝ) + 1 ≤ L k)
    (hp : ∀ k, L k ≤ p k ∧ p k ≤ L k + Real.sqrt (L k))
    (hp' : ∀ k, L k ≤ p' k ∧ p' k ≤ L k + Real.sqrt (L k)) :
    Summable fun k => ‖(p' k : ℂ) ^ (-s) - (p k : ℂ) ^ (-s)‖ := by
  have hs : s ≠ 0 := by
    intro h; rw [h] at hσ; simp at hσ; linarith
  have hbase : Summable fun n : ℕ => (n : ℝ) ^ (-s.re - 1 / 2) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hshift : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-s.re - 1 / 2) :=
    (summable_nat_add_iff 1).mpr hbase
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) (hshift.mul_left ‖s‖)
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hLk : ((k + 1 : ℕ) : ℝ) ≤ L k := by push_cast; exact hL k
  have h1 : (1 : ℝ) ≤ L k := by
    have ha := hL k
    have hb : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  calc ‖(p' k : ℂ) ^ (-s) - (p k : ℂ) ^ (-s)‖
      ≤ ‖s‖ * L k ^ (-s.re - 1 / 2) :=
        window_pair_bound s hs (by linarith) (L k) (p k) (p' k) h1 (hp k) (hp' k)
    _ ≤ ‖s‖ * ((k + 1 : ℕ) : ℝ) ^ (-s.re - 1 / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hk hLk (by linarith)) (norm_nonneg _)

#print axioms window_summable_of_count
