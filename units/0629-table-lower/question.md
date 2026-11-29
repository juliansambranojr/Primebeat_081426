> Source: session transcript, 2026-11-28, session 7d67eb5d

The goal, stated before the loop:

> I think you should run the loop until we are done. 60 sec

Then, asked of the design:

> and just to be clear the proof starts from the table correct?

Then, of the pace:

> Why wait??

From `lean_stage3/Stage3/TableLower.lean`, the pinned statements:

```
theorem cellResid_zero (a : ℝ) (r : ℤ) :
    CellResidual.cellResid a r 0
      = CellResidual.resid a r - CellResidual.resid a (r - 1) :=
```

```
theorem resid_telescope (a : ℝ) (r₀ : ℤ) (n : ℕ) :
    CellResidual.resid a (r₀ + n)
      = CellResidual.resid a r₀ + ∑ k ∈ Finset.range n, CellResidual.cellResid a (r₀ + k + 1) 0 := by
```

```
theorem piLower_of_rowsLower {θ : ℝ} (hθ1 : 1 / 2 ≤ θ) (hθ2 : θ < 1)
    (h : StmtRowsLower θ) : StmtPiLower θ := by
```

And the two statements they join:

```
def StmtRowsLower (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ r₀ : ℤ, ∀ a ∈ Set.Icc (1 : ℝ) 2, ∀ r : ℤ, r₀ ≤ r →
    -(C * (2 : ℝ) ^ ((r : ℝ) * θ)) ≤ CellResidual.cellResid a r 0
```

```
def StmtPiLower (θ : ℝ) : Prop :=
  ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    -(C * x ^ θ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) - Stage3.Li x
```
