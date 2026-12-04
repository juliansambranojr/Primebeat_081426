> Source: session transcript, 2026-12-03 to 2026-12-04

Julian:

> StmtBandRun or StmtRSBound is next and do you remember what I am asking of you? State it before you start

then:

> Ok go

then, after the bound was proved:

> Commit and log

From `analysis/2026-12-03/scratchpad/RSFinal.lean`, the pinned theorem:

```
theorem rsBound : BandAssembly.StmtRSBound E := by
```

From `lean_stage3/Stage3/BandAssembly.lean`, the statement it proves:

```
def StmtRSBound (E : ℝ → ℝ) : Prop :=
  ∀ (M : ℕ) (t : ℝ), bandLo M < t → t ≤ bandHi M → |BandMargin.lineRe t - bandF M t| ≤ E t
```
