/-
BandPoints — three steps on the points of a run, for every M: sums over equally spaced heights, the weights of the
reflected terms, and the extrema between zeros.
Block T12 of `lean_stage3/design/table_to_proof.md`, design slug
`table_to_proof.md#t12`. 2026-12-01.

  two_sin_mul_sum_cos         ⊢ 2·sin(x/2)·Σ_{j<J} cos(a + j·x) = sin(a + J·x − x/2) − sin(a − x/2)
  abs_sum_cos_le              sin(x/2) ≠ 0 ⊢ |Σ_{j<J} cos(a + j·x)| ≤ 1/|sin(x/2)|
  abs_sum_points_pairs_le     every pair's sin(δ·(log m − log n)/2) ≠ 0 ⊢ the pair sum added over the J heights
                                t₀ + j·δ ≤ Σ over pairs of the weight / |sin(δ·(log m − log n)/2)|
  weight_reflected_lt         1 ≤ n ≤ M, bandLo M < t, 1/2 < σ ⊢ n^(σ−1)·(t/2π)^(1/2−σ) < n^(−σ)
  extremum_between_zeros      a < b, zTrunc M continuous on [a, b], zero at both ⊢ a point of zero slope between

The sizes. `abs_sum_points_pairs_le` does not grow with `J`: the terms with `m ≠ n` cancel from point to point.
It uses equally spaced heights; a run's points have no such spacing, and the statement to prove speaks of one height.
`weight_reflected_lt` uses `n² ≤ M² < t/2π`.

OPEN, stated and stopped after one step: for `Re s > 1/2` and `Im s` in band `M`,
`Σ_{n ≤ M} n^(−s) + Gammaℝ (1 − s) / Gammaℝ s · Σ_{n ≤ M} n^(s−1) ≠ 0`. The one step is `weight_reflected_lt`.
The goal still holds both sums with their phases and the size of the Gamma quotient.

What the next slice needs: the main sum at the two ends of a band, `BandEnds`.

Pinned: abs_sum_points_pairs_le, weight_reflected_lt, extremum_between_zeros.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.BandExtrema

namespace BandPoints

open Finset BandTrunc Complex

noncomputable section

/-! ## Choice 1: sums over points -/

/-- A cosine added over points in arithmetic progression telescopes. -/
theorem two_sin_mul_sum_cos (a x : ℝ) (J : ℕ) :
    2 * Real.sin (x / 2) * ∑ j ∈ range J, Real.cos (a + j * x)
      = Real.sin (a + J * x - x / 2) - Real.sin (a - x / 2) := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h := Real.sin_sub_sin (a + ((k + 1 : ℕ) : ℝ) * x - x / 2) (a + k * x - x / 2)
    have e1 : (a + ((k + 1 : ℕ) : ℝ) * x - x / 2 - (a + k * x - x / 2)) / 2 = x / 2 := by
      push_cast; ring
    have e2 : (a + ((k + 1 : ℕ) : ℝ) * x - x / 2 + (a + k * x - x / 2)) / 2 = a + k * x := by
      push_cast; ring
    rw [e1, e2] at h
    linarith

/-- So the sum over `J` points has size at most `1 / |sin (x/2)|`, whatever `J` is. -/
theorem abs_sum_cos_le (a x : ℝ) (J : ℕ) (hx : Real.sin (x / 2) ≠ 0) :
    |∑ j ∈ range J, Real.cos (a + j * x)| ≤ 1 / |Real.sin (x / 2)| := by
  have h := two_sin_mul_sum_cos a x J
  have hs : 0 < |Real.sin (x / 2)| := abs_pos.mpr hx
  have h2 : |2 * Real.sin (x / 2) * ∑ j ∈ range J, Real.cos (a + j * x)| ≤ 2 := by
    rw [h]
    have := abs_sub (Real.sin (a + J * x - x / 2)) (Real.sin (a - x / 2))
    linarith [Real.abs_sin_le_one (a + J * x - x / 2), Real.abs_sin_le_one (a - x / 2)]
  rw [abs_mul, abs_mul, abs_two] at h2
  rw [le_div_iff₀ hs]
  nlinarith [abs_nonneg (∑ j ∈ range J, Real.cos (a + j * x))]

/-- **Choice 1, with `M` free.** The pair sum added over `J` heights `t₀ + j·δ`: each pair `m ≠ n` adds up to at
most its weight over `|sin (δ·(log m − log n)/2)|`, whatever `J` is. -/
theorem abs_sum_points_pairs_le (M J : ℕ) (t₀ δ : ℝ)
    (hs : ∀ m ∈ Icc 1 M, ∀ n ∈ (Icc 1 M).erase m, Real.sin (δ * (Real.log m - Real.log n) / 2) ≠ 0) :
    |∑ j ∈ range J, ∑ m ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).erase m,
        (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          * Real.cos ((t₀ + j * δ) * (Real.log m - Real.log n))|
      ≤ ∑ m ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).erase m,
        (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          * (1 / |Real.sin (δ * (Real.log m - Real.log n) / 2)|) := by
  rw [Finset.sum_comm]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun m hm => ?_))
  rw [Finset.sum_comm]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun n hn => ?_))
  have hw : 0 ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [← Finset.mul_sum, abs_mul, abs_of_nonneg hw]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have e : ∀ j : ℕ, (t₀ + j * δ) * (Real.log m - Real.log n)
      = t₀ * (Real.log m - Real.log n) + j * (δ * (Real.log m - Real.log n)) := fun j => by ring
  simp only [e]
  exact abs_sum_cos_le _ _ J (hs m hm n hn)

/-! ## Choice 2: the function off the line -/

/-- For `n ≤ M`, a height above `bandLo M` and `σ > 1/2`, the reflected term's weight is below the direct term's.
This uses `n² ≤ M² < t / 2π`. -/
theorem weight_reflected_lt (M : ℕ) {n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) {t σ : ℝ}
    (ht : bandLo M < t) (hσ : 1 / 2 < σ) :
    (n : ℝ) ^ (σ - 1) * (t / (2 * Real.pi)) ^ (1 / 2 - σ) < (n : ℝ) ^ (-σ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hu : (n : ℝ) ^ 2 < t / (2 * Real.pi) := by
    rw [lt_div_iff₀ hπ]
    unfold bandLo at ht
    have hnM' : (n : ℝ) ≤ M := by exact_mod_cast hnM
    have : (n : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h1 : (t / (2 * Real.pi)) ^ (1 / 2 - σ) < ((n : ℝ) ^ 2) ^ (1 / 2 - σ) :=
    Real.rpow_lt_rpow_of_neg (by positivity) hu (by linarith)
  have h2 : ((n : ℝ) ^ 2) ^ (1 / 2 - σ) = (n : ℝ) ^ (1 - 2 * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1
    push_cast; ring
  have h3 : (n : ℝ) ^ (σ - 1) * (n : ℝ) ^ (1 - 2 * σ) = (n : ℝ) ^ (-σ) := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  rw [h2] at h1
  rw [← h3]
  exact mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos hn0 _)

/-! ## Choice 3: the count -/

/-- **The extrema as a rule, counted.** Between two zeros of `zTrunc M` there is a point where its slope is zero.
So `k` zeros give at least `k − 1` such points. -/
theorem extremum_between_zeros (M : ℕ) {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn (zTrunc M) (Set.Icc a b)) (ha : zTrunc M a = 0) (hb : zTrunc M b = 0) :
    ∃ c ∈ Set.Ioo a b, deriv (zTrunc M) c = 0 :=
  exists_deriv_eq_zero hab hc (ha.trans hb.symm)

/-- info: 'BandPoints.abs_sum_points_pairs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_sum_points_pairs_le

/-- info: 'BandPoints.weight_reflected_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weight_reflected_lt

/-- info: 'BandPoints.extremum_between_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extremum_between_zeros

end

end BandPoints
