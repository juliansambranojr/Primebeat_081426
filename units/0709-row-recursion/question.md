> Source: session transcript, 2026-12-03

Julian:

> So then what are we trying to bound? Cause it makes perfect sense to me that it's bounded by what came before and of every cell is zero then it is always canceling primes to composites

then:

> No that's right so if we can prove the one row recursion is that the price we need to close the proof?

then, to "Do you want that block written?":

> Yes

From `lean_stage3/Stage3/RowRecursion.lean`, the statement and the pinned theorems:

```
def StmtRowRecursion (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ r₀ : ℤ, ∀ a ∈ Set.Icc (1 : ℝ) 2, ∀ r : ℤ, r₀ < r →
    -(((2 : ℝ) ^ θ - 1) * C * (2 : ℝ) ^ (((r - 1 : ℤ) : ℝ) * θ)) ≤ CellResidual.cellResid a r 1
```

```
theorem rowsLower_of_recursion {θ : ℝ} (hθ : 0 < θ) (h : StmtRowRecursion θ) :
    TableLower.StmtRowsLower θ := by
```

```
theorem rh_of_recursion (h : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → StmtRowRecursion θ) :
    RiemannHypothesis :=
```

```
theorem rh_iff_recursion :
    RiemannHypothesis ↔ ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → StmtRowRecursion θ :=
```
