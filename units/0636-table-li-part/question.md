> Source: session transcript, 2026-11-28, session 7d67eb5d

The go, stated before the loop:

> I think you should run the loop until we are done. 60 sec

Then, the brief for this block:

> Build one Lean module under the repo's module

> loop: block B7.2.6 of lean_stage3/design/table_side.md, module

From `lean_stage3/Stage3/TableLiPart.lean`, the pinned statements:

```
theorem Li_mellin_integrable {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => (Stage3.Li y : ℂ) * (y : ℂ) ^ (-s - 1)) (Set.Ioi x₀) := by
```

```
theorem Li_mul_cpow_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun y : ℝ => (Stage3.Li y : ℂ) * ((y : ℂ) ^ (-s - 1 + 1) / (-s - 1 + 1)))
      atTop (𝓝 0) := by
```

```
theorem mellin_Li {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s : ℂ} (hs : 1 < s.re) :
    ∫ y in Set.Ioi x₀, (Stage3.Li y : ℂ) * (y : ℂ) ^ (-s - 1)
      = ((Stage3.Li x₀ : ℂ) * (x₀ : ℂ) ^ (-s)
          + ∫ y in Set.Ioi x₀, (y : ℂ) ^ (-s) / (Real.log y : ℂ)) / s := by
```
