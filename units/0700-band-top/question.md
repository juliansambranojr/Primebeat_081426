> Source: session transcript, 2026-12-01, session 7d67eb5d

Julian's move:

> The next move is the open goal at the bottom of the band. It is the smallest goal we hold: one height, 2π·M², and one fixed number against the main sum.

and the step:

> The step to try there. The top term of the main sum, n = M.

On moving it into the tree:

> Ok can we commit scratchbandtop and is everything committed?

On the sign of the number left:

> Its size is proved, through the bound on E. Its sign is by hand only

From `lean_stage3/Stage3/BandTop.lean`, the pinned statements:

```
theorem cos_phaseTheta_sub (t x : ℝ) :
    Real.cos (Stage3.phaseTheta t - x)
      = Real.cos ((Stirling.logG (zz t)).im - t / 2 * Real.log Real.pi - x) := by
```

```
theorem top_term_cos (M : ℕ) (hM : 1 ≤ M) :
    ∃ E : ℝ, |E| ≤ 1 / bandLo M ∧
      Real.cos (Stage3.phaseTheta (bandLo M) - bandLo M * Real.log M)
        = (-1 : ℝ) ^ M * Real.cos (Real.pi / 8 - E) := by
```

```
theorem top_plus_round (M : ℕ) (hM : 1 ≤ M) :
    ∃ E : ℝ, |E| ≤ 1 / bandLo M ∧
      2 * ((M : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta (bandLo M) - bandLo M * Real.log M))
          + roundTerm M (bandLo M)
        = (-1 : ℝ) ^ M * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.cos (Real.pi / 8 - E) - Real.cos (Real.pi / 8)) := by
```

```
theorem zTrunc_bandLo_split (k : ℕ) :
    ∃ E : ℝ, |E| ≤ 1 / bandLo (k + 1) ∧
      zTrunc (k + 1) (bandLo (k + 1))
        = 2 * ∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ (-(1 / 2 : ℝ))
            * Real.cos (Stage3.phaseTheta (bandLo (k + 1)) - bandLo (k + 1) * Real.log n)
          + (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
            * (2 * Real.cos (Real.pi / 8 - E) - Real.cos (Real.pi / 8)) := by
```

```
theorem bracket_pos (M : ℕ) (hM : 1 ≤ M) (E : ℝ) (hE : |E| ≤ 1 / bandLo M) :
    0 < 2 * Real.cos (Real.pi / 8 - E) - Real.cos (Real.pi / 8) := by
```
