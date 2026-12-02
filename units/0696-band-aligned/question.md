> Source: session transcript, 2026-12-01, session 7d67eb5d

Julian's target:

> Show that |zTrunc M t| stays away from zero at each of those points.

On the open goal:

> ok, take the steps and fix the error

And the step he then set:

> Take a step that uses a property of the integers n.

On moving the work into the tree:

> Move the scratch work into the tree

From `lean_stage3/Stage3/BandAligned.lean`, the pinned statements:

```
theorem sq_add_sq (M : ℕ) (t : ℝ) :
    (∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta t - t * Real.log n)) ^ 2
      + (∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (Stage3.phaseTheta t - t * Real.log n)) ^ 2
      = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
          (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n)) := by
```

```
theorem abs_integral_pairs_le (M : ℕ) :
    |∫ t in bandLo M..bandHi M, ∑ m ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).erase m,
        (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n))|
      ≤ ∑ m ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).erase m,
        (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * (max m n : ℕ) / |(m : ℝ) - n|) := by
```

```
theorem zTrunc_pos_of_pairs (M : ℕ) {t : ℝ}
    (hI : ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (Stage3.phaseTheta t - t * Real.log n) = 0)
    (hgoal : (roundTerm M t) ^ 2 / 4 - ∑ m ∈ Icc 1 M, (m : ℝ)⁻¹
      < ∑ m ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).erase m,
          (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n))) :
    0 < |zTrunc M t| := by
```

