> Source: session transcript, 2026-12-03

Julian:

> So did we prove the lemma in lean ?

then, to pinning it as block T19:

> Yes

From `lean_stage3/Stage3/RowsHalfPlane.lean`, the pinned statements:

```
theorem rowsLower_of_zeroFree {B θ' : ℝ} (hB : StmtZeroFreeRight B) (hBlo : 1 / 2 ≤ B) (hBhi : B < 1)
    (h : B < θ') : TableLower.StmtRowsLower θ' := by
```

```
theorem rowsLower_of_sevenEighths
    (hOAI : ∀ {s : ℂ}, (7 / 8 : ℝ) < s.re → riemannZeta s ≠ 0) {θ' : ℝ} (h : 7 / 8 < θ') :
    TableLower.StmtRowsLower θ' :=
```
