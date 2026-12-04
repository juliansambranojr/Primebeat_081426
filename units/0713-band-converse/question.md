> Source: session transcript, 2026-12-03

Julian:

> Go

then, on moving the work into the tree:

> Move all the files  out of scratch and then write the units

From `lean_stage3/Stage3/BandConverse.lean`, the pinned theorems:

```
theorem flip (ρ : NontrivialZeros) (hre : (ρ : ℂ).re = 1/2) (h1 : riemannZeta.order (ρ : ℂ) = 1) :
    ∃ ε > 0, ∀ a b : ℝ, (ρ : ℂ).im - ε < a → a < (ρ : ℂ).im → (ρ : ℂ).im < b →
      b < (ρ : ℂ).im + ε → L a * L b < 0 := by
```

```
theorem run_of (hRH : ∀ ρ : NontrivialZeros, (ρ : ℂ).re = 1/2)
    (hs : ∀ ρ : NontrivialZeros, riemannZeta.order (ρ : ℂ) = 1) :
    ∀ N : ℕ, ∀ T : ℝ, 0 < T → L T ≠ 0 → (zerosUpTo T).card = N → Run T N := by
```

```
theorem bandMargin_of_rh_simple (hRH : RiemannHypothesis)
    (hs : ∀ ρ : NontrivialZeros, riemannZeta.order (ρ : ℂ) = 1) : BandMargin.StmtBandMargin := by
```

```
theorem bandMargin_iff : BandMargin.StmtBandMargin ↔
    RiemannHypothesis ∧ ∀ ρ : NontrivialZeros, riemannZeta.order (ρ : ℂ) = 1 :=
```
