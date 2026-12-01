> Source: session transcript, 2026-12-01, session 7d67eb5d

Julian's target and next step:

> Prove StmtBandMargin for one named F, with no use of the Riemann hypothesis.

> Define F in Lean: the truncation of band M with its first rounding term.

> Then state the margin for one band as a Lean statement in the tree's objects.

From `lean_stage3/Stage3/BandTrunc.lean`, the pinned statements:

```
theorem bandHi_eq_bandLo_succ (M : ℕ) : bandHi M = bandLo (M + 1) := by
```

```
theorem signChanges_of_marginAt {M : ℕ} (h : StmtBandMarginAt M) :
    ∃ (k : ℕ) (t : Fin (k + 1) → ℝ), StrictMono t ∧ bandLo M < t 0 ∧ t (Fin.last k) ≤ bandHi M ∧
      (∀ i : Fin k, (completedRiemannZeta (1 / 2 + t i.castSucc * I)).re *
        (completedRiemannZeta (1 / 2 + t i.succ * I)).re < 0) ∧
      allCount (bandHi M) - allCount (bandLo M) ≤ (k : ℤ) ∧ (k : ℤ) ≤ lineCount (bandHi M) := by
```

The named `F` and the margin:

```
def mainSum (M : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta t - t * Real.log n)
```

```
def roundTerm (M : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (M + 1) * (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) * c0 (roundP M t)
```

```
def bandF (M : ℕ) (t : ℝ) : ℝ := ‖Gammaℝ (1 / 2 + t * I)‖ * zTrunc M t
```

```
def StmtBandMarginAt (M : ℕ) : Prop :=
  ∃ (k : ℕ) (t : Fin (k + 1) → ℝ), StrictMono t ∧ bandLo M < t 0 ∧ t (Fin.last k) ≤ bandHi M ∧
    (∀ i : Fin k, bandF M (t i.castSucc) * bandF M (t i.succ) < 0) ∧
    (∀ j : Fin (k + 1), |BandMargin.lineRe (t j) - bandF M (t j)| < |bandF M (t j)|) ∧
    allCount (bandHi M) - allCount (bandLo M) ≤ (k : ℤ)
```

