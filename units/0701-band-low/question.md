> Source: session transcript, 2026-12-01, session 7d67eb5d

Julian's ask:

> Work on these next plase

with the list:

> * At the bottom end: the main sum over n from 1 to M − 1 at the height 2π·M².
> * At the top end: no step past the closed form of the rounding term.
> * At the extrema: hgoal, in BandExtrema.lean.
> * The other half of the margin, the bound on Z(t) − zTrunc M t, has no step yet.

From `lean_stage3/Stage3/BandLow.lean`, the pinned statements:

```
theorem phase_bandLo (M : ℕ) (hM : 1 ≤ M) :
    ∃ E : ℝ, |E| ≤ 1 / bandLo M ∧ ∀ x : ℝ,
      Real.cos (Stage3.phaseTheta (bandLo M) - x)
        = Real.cos (bandLo M * Real.log M - Real.pi * (M : ℝ) ^ 2 - Real.pi / 8 + E - x) := by
```

```
theorem ends_join (M : ℕ) :
    |zTrunc (M + 1) (bandLo (M + 1)) - zTrunc M (bandHi M)|
      ≤ 2 * ((M : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / bandLo (M + 1) := by
```

```
theorem low_term_cos (M : ℕ) (hM : 1 ≤ M) :
    ∃ E : ℝ, |E| ≤ 1 / bandLo M ∧ ∀ k : ℕ, k < M →
      Real.cos (Stage3.phaseTheta (bandLo M) - bandLo M * Real.log ((M - k : ℕ) : ℝ))
        = (-1 : ℝ) ^ (M + k) * Real.cos (Real.pi / 8 - E - lowR M k) := by
```

```
theorem zTrunc_bandLo_alt (M : ℕ) (hM : 1 ≤ M) :
    ∃ E : ℝ, |E| ≤ 1 / bandLo M ∧
      zTrunc M (bandLo M)
        = (-1 : ℝ) ^ M * (2 * ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * ((M - k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
              * Real.cos (Real.pi / 8 - E - lowR M k)
            - (M : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Real.pi / 8)) := by
```

