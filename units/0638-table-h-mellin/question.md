> Source: session transcript, 2026-11-28, session 7d67eb5d

The go, stated before the loop:

> I think you should run the loop until we are done. 60 sec

Then, the brief for this block:

> Build one Lean module under the repo's module

> loop: block B7.2.7 of lean_stage3/design/table_side.md, module

From `lean_stage3/Stage3/TableHMellin.lean`, the pinned statements:

```
theorem PiR_mellin_integrable {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1)) (Set.Ioi 1) := by
```

```
theorem H_mellin_integrable {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => (H C θ y : ℂ) * (y : ℂ) ^ (-s - 1)) (Set.Ioi X) := by
```

```
theorem mellin_H {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
    s * M C θ X s
      = LSeries (fun n => (TablePiR.lz n : ℂ)) s - TableLiMellin.J s + R C θ X s := by
```

