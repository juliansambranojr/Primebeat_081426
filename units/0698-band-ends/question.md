> Source: session transcript, 2026-12-01, session 7d67eb5d

Julian's rule:

> The extrema plus the two ends of the band is a rule that no step has counted or checked for sign.

On moving the work into the tree:

> Move the scratch work into the tree

From `lean_stage3/Stage3/BandEnds.lean`, the pinned statements:

```
theorem roundTerm_bandLo (M : ℕ) (hM : 1 ≤ M) :
    roundTerm M (bandLo M) = (-1 : ℝ) ^ (M + 1) * (M : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Real.pi / 8) := by
```

```
theorem roundTerm_bandHi (M : ℕ) :
    roundTerm M (bandHi M)
      = (-1 : ℝ) ^ (M + 1) * ((M : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.cos (Real.pi / 8) := by
```

```
theorem zTrunc_bandLo_eq (M : ℕ) (hM : 1 ≤ M) :
    zTrunc M (bandLo M)
      = mainSum M (bandLo M) + (-1 : ℝ) ^ (M + 1) * (M : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Real.pi / 8) := by
```

