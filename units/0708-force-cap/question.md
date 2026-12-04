> Source: session transcript, 2026-12-03

Julian:

> Bro gave you checked the restoring force?

then, on the cap equivalence:

> Check and write

From `lean_stage3/Stage3/ForceCap.lean`, the pinned statements:

```
theorem cap_iff_right {b θ : ℝ} (hb : 1 < b) :
    StmtForceCap b θ ↔ ∀ ρ : NontrivialZeros, (ρ : ℂ).re ≤ θ := by
```

```
theorem cap_of_rowsLower {b θ : ℝ} (hb : 1 < b) (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hR : TableLower.StmtRowsLower θ) : StmtForceCap b θ := by
```

```
theorem cap_half_iff_rh {b : ℝ} (hb : 1 < b) : StmtForceCap b (1 / 2) ↔ RiemannHypothesis := by
```
