> Source: session transcript, 2026-12-01, session 7d67eb5d

Julian listed four choices not yet tried, and after the first:

> try all three

On moving the work into the tree:

> Move the scratch work into the tree

From `lean_stage3/Stage3/BandPoints.lean`, the pinned statements:

```
theorem abs_sum_points_pairs_le (M J : ℕ) (t₀ δ : ℝ)
    (hs : ∀ m ∈ Icc 1 M, ∀ n ∈ (Icc 1 M).erase m, Real.sin (δ * (Real.log m - Real.log n) / 2) ≠ 0) :
    |∑ j ∈ range J, ∑ m ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).erase m,
        (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          * Real.cos ((t₀ + j * δ) * (Real.log m - Real.log n))|
      ≤ ∑ m ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).erase m,
        (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))
          * (1 / |Real.sin (δ * (Real.log m - Real.log n) / 2)|) := by
```

```
theorem weight_reflected_lt (M : ℕ) {n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) {t σ : ℝ}
    (ht : bandLo M < t) (hσ : 1 / 2 < σ) :
    (n : ℝ) ^ (σ - 1) * (t / (2 * Real.pi)) ^ (1 / 2 - σ) < (n : ℝ) ^ (-σ) := by
```

```
theorem extremum_between_zeros (M : ℕ) {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn (zTrunc M) (Set.Icc a b)) (ha : zTrunc M a = 0) (hb : zTrunc M b = 0) :
    ∃ c ∈ Set.Ioo a b, deriv (zTrunc M) c = 0 :=
```

