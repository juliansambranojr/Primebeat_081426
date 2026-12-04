> Source: session transcript, 2026-12-04

Julian:

> Ok piece 2 StmtBandRun E M for every band M is next. State what is being asked of you before you begin

then:

> Build the correction term proved in lean

then, after the bound was proved:

> Yes log it

From `analysis/2026-12-03/scratchpad/RSCFinal2.lean`, the pinned theorem:

```
theorem rsBound : BandAssembly.StmtRSBound E := by
```

From `lean_stage3/Stage3/BandAssembly.lean`, the statement it proves:

```
def StmtRSBound (E : ℝ → ℝ) : Prop :=
  ∀ (M : ℕ) (t : ℝ), bandLo M < t → t ≤ bandHi M → |BandMargin.lineRe t - bandF M t| ≤ E t
```
