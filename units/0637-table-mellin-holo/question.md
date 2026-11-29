> Source: session transcript, 2026-11-28, session 7d67eb5d

The go, stated before the loop:

> I think you should run the loop until we are done. 60 sec

Then, the brief for this block:

> Build one Lean module under the repo's module

> loop: block B7.2.8 of lean_stage3/design/table_side.md, module

From `lean_stage3/Stage3/TableMellinHolo.lean`, the pinned statements:

```
theorem Mk_integrable {H : ℝ → ℝ} {X σ₀ : ℝ} (hX : 1 ≤ X)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
    (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Set.Ioi X))
    (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
    IntegrableOn (fun y : ℝ => (H y : ℂ) * (-(Real.log y : ℂ)) ^ k * (y : ℂ) ^ (-s - 1))
      (Set.Ioi X) := by
```

```
theorem Mk_hasDerivAt {H : ℝ → ℝ} {X σ₀ : ℝ} (hX : 1 ≤ X)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
    (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Set.Ioi X))
    (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
    HasDerivAt (Mk H X k) (Mk H X (k + 1) s) s := by
```

```
theorem iteratedDeriv_Mk {H : ℝ → ℝ} {X σ₀ : ℝ} (hX : 1 ≤ X)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
    (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Set.Ioi X))
    (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
    iteratedDeriv k (Mk H X 0) s = Mk H X k s := by
```

```
theorem Mk_real (H : ℝ → ℝ) (X : ℝ) (hX : 0 ≤ X) (σ : ℝ) (k : ℕ) :
    Mk H X k (σ : ℂ) = (-1) ^ k *
      ((∫ y in Set.Ioi X, H y * Real.log y ^ k * y ^ (-σ - 1) : ℝ) : ℂ) := by
```
