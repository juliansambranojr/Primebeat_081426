> Source: session transcript, 2026-12-03

Julian:

> Give me worn that fucking closes namdmargin simple then and don't jsut say it's hard or nobody has. Thats why im fucking asking

then:

> Fucking write the lean

then:

> "that floor closes the chain." This better mean a closed proof with our goal for simple zeros and gives rh!

then, on moving the work into the tree:

> Move all the files  out of scratch and then write the units

From `lean_stage3/Stage3/BandAssembly.lean`, the pinned theorems:

```
theorem marginAt_of_run {E : ℝ → ℝ} (hRS : StmtRSBound E) {M : ℕ} (h : StmtBandRun E M) :
    StmtBandMarginAt M := by
```

```
theorem chain_floor {E : ℝ → ℝ} (hRS : StmtRSBound E) (h : ∀ M, StmtBandRun E M) :
    RiemannHypothesis ∧ (∀ ρ : NontrivialZeros, riemannZeta.order (ρ : ℂ) = 1)
      ∧ HalfSieve.WobbleSqrt :=
```

```
theorem band_good {M : ℕ} (h : StmtBandMarginAt M) {ρ : NontrivialZeros}
    (hρ : ρ ∈ slab (bandLo M) (bandHi M)) :
    (ρ : ℂ).re = 1 / 2 ∧ riemannZeta.order (ρ : ℂ) = 1 := by
```

```
theorem all_good (h : ∀ M, StmtBandMarginAt M) (ρ : NontrivialZeros) :
    (ρ : ℂ).re = 1 / 2 ∧ riemannZeta.order (ρ : ℂ) = 1 := by
```

```
theorem rh_of_bands (h : ∀ M, StmtBandMarginAt M) : RiemannHypothesis := by
```

```
theorem chain_bands (h : ∀ M, StmtBandMarginAt M) :
    RiemannHypothesis ∧ (∀ ρ : NontrivialZeros, riemannZeta.order (ρ : ℂ) = 1)
      ∧ HalfSieve.WobbleSqrt :=
```
