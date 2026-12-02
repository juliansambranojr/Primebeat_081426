> Source: session transcript, 2026-12-01, session 7d67eb5d

Julian's target:

> A lower bound on |zTrunc M t| at the points of a run in band M.

And, after a reply that proved less:

> You keep choosing the lesser goals that passes.

On moving the work into the tree:

> Take evrything out the scratch it should be in the tree cause all the mistakes should be accounted for

From `lean_stage3/Stage3/BandExtrema.lean`, the pinned statements:

```
theorem extremum_eq (M : ℕ) {t : ℝ} (ht : 0 < t)
    (hc : Real.cos (2 * Real.pi * roundP M t) ≠ 0) (hd : deriv (zTrunc M) t = 0) :
    2 * ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
        * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
          * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))
      = deriv (roundTerm M) t := by
```

```
theorem extremum_identity (M : ℕ) (hM : 1 ≤ M) {t : ℝ} (ht : 0 < t)
    (hc : Real.cos (2 * Real.pi * roundP M t) ≠ 0) (hd : deriv (zTrunc M) t = 0) :
    (Stage3.phasePoint t / 2 - Real.log Real.pi / 2) ^ 2
        * ((zTrunc M t - roundTerm M t) / 2
          - ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta t - t * Real.log n)) ^ 2
      + (deriv (roundTerm M) t / 2
          - ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
            * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
              * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))) ^ 2
      = (Stage3.phasePoint t / 2 - Real.log Real.pi / 2) ^ 2 := by
```

```
theorem abs_zTrunc_ge_at_extremum (M : ℕ) (hM : 1 ≤ M) {t : ℝ} (h1 : bandLo M < t)
    (hc : Real.cos (2 * Real.pi * roundP M t) ≠ 0) (hd : deriv (zTrunc M) t = 0) :
    2 * Real.sqrt ((Stage3.phasePoint t / 2 - Real.log Real.pi / 2) ^ 2
        - (deriv (roundTerm M) t / 2
          - ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
            * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
              * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))) ^ 2)
      ≤ |Stage3.phasePoint t / 2 - Real.log Real.pi / 2|
        * (|zTrunc M t| + |roundTerm M t|
          + 2 * |∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
              * Real.cos (Stage3.phaseTheta t - t * Real.log n)|) := by
```

```
theorem zTrunc_pos_of_tails (M : ℕ) (hM : 1 ≤ M) {t : ℝ} (h1 : bandLo M < t)
    (hc : Real.cos (2 * Real.pi * roundP M t) ≠ 0) (hd : deriv (zTrunc M) t = 0)
    (hgoal : |Stage3.phasePoint t / 2 - Real.log Real.pi / 2|
        * (|roundTerm M t|
          + 2 * |∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
              * Real.cos (Stage3.phaseTheta t - t * Real.log n)|)
      < 2 * Real.sqrt ((Stage3.phasePoint t / 2 - Real.log Real.pi / 2) ^ 2
        - (deriv (roundTerm M) t / 2
          - ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
            * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
              * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))) ^ 2)) :
    0 < |zTrunc M t| := by
```

