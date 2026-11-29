> Source: session transcript, 2026-11-28, session 7d67eb5d

The go, stated before the loop:

> I think you should run the loop until we are done. 60 sec

Then, the brief for this block:

> Build one Lean module under the repo's module

> loop: block B7.2.5 of lean_stage3/design/table_side.md, module

From `lean_stage3/Stage3/TableFinMellin.lean`, the pinned statements:

```
theorem cpow_norm_le {a b T y : ℝ} (ha : 0 < a) (hy : y ∈ Set.Ioc a b) (hT : 0 ≤ T)
    {x : ℂ} (hx : |x.re| ≤ T) : ‖(y : ℂ) ^ (-x)‖ ≤ a ^ (-T) + b ^ T := by
```

```
theorem finMellin_hasDerivAt {f : ℝ → ℂ} {a b B : ℝ} (ha : 0 < a)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hB : ∀ y ∈ Set.Ioc a b, ‖f y‖ ≤ B) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ y in Set.Ioc a b, f y * (y : ℂ) ^ (-z))
      (∫ y in Set.Ioc a b, f y * (-(Real.log y : ℂ)) * (y : ℂ) ^ (-s)) s := by
```

```
theorem finMellin_differentiable {f : ℝ → ℂ} {a b B : ℝ} (ha : 0 < a)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hB : ∀ y ∈ Set.Ioc a b, ‖f y‖ ≤ B) :
    Differentiable ℂ (fun z : ℂ => ∫ y in Set.Ioc a b, f y * (y : ℂ) ^ (-z)) :=
```
