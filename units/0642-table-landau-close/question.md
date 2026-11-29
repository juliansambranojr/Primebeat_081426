> Source: session transcript, 2026-11-28, session 7d67eb5d

The go, stated before the loop:

> I think you should run the loop until we are done. 60 sec

Then, the brief for this block:

> Build one Lean module under the repo's module

> loop: block B7.2.11 of lean_stage3/design/table_side.md, module

> lean_stage3/Stage3/TableLandauClose.lean, and commit it through the pre-commit

From `lean_stage3/Stage3/TableLandauClose.lean`, the pinned statements:

```
theorem Z_ne_zero_at {C θ X σc : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hθ0 : 0 ≤ θ)
    (hH : ∀ y ∈ Set.Ioi X, 0 ≤ TableHMellin.H C θ y) (hσc : θ < σc)
    (hint : ∀ σ : ℝ, σc < σ →
      IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X)) :
    TablePhi.Z σc ≠ 0 := by
```

```
theorem extend {C θ X σc : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hθ0 : 0 ≤ θ) (hσc : θ < σc)
    (hint : ∀ σ : ℝ, σc < σ →
      IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X))
    (hZ : TablePhi.Z σc ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (σc : ℂ) r) ∧
      ∀ s ∈ Metric.ball (σc : ℂ) r, σc < s.re →
        F s = TableMellinHolo.Mk (TableHMellin.H C θ) X 0 s := by
```

```
theorem integrable_all {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hθ0 : 0 ≤ θ)
    (hH : ∀ y ∈ Set.Ioi X, 0 ≤ TableHMellin.H C θ y) :
    ∀ σ : ℝ, θ < σ →
      IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X) := by
```

```
theorem stmtLandauPi : TableLandauPi.StmtLandauPi := by
```

```
theorem rh_of_table (hR : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → TableLower.StmtRowsLower θ) :
    RiemannHypothesis :=
```
