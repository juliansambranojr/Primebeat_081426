> Source: session transcript, 2026-12-03

Julian:

> Ok go

then, on moving the work into the tree:

> Move all the files  out of scratch and then write the units

From `lean_stage3/Stage3/PrimeFloor.lean`, the pinned theorems:

```
theorem term_norm_le (n : ℕ) (t : ℝ) :
    ‖(vonMangoldt n : ℂ) / ((n : ℂ) ^ ((1 / 2 : ℂ) + t * I) * (Real.log n : ℂ))‖
      ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
```

```
theorem sum_rpow_le (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt X := by
```

```
theorem norm_PX_ge (X : ℕ) (t : ℝ) :
    Real.exp (-(2 * Real.sqrt X)) ≤ ‖PX X ((1 / 2 : ℂ) + t * I)‖ := by
```
