> Source: session transcript, 2026-11-28, session 7d67eb5d

The go, stated before the loop:

> I think you should run the loop until we are done. 60 sec

Then, the brief for this block:

> Build one Lean module under the repo's module

> loop: block B7.2.9 of lean_stage3/design/table_side.md, module

From `lean_stage3/Stage3/TableLandauLemma.lean`, the pinned statements:

```
theorem moment_integrable {H : ℝ → ℝ} {X σ₀ : ℝ} (hX : 1 ≤ X)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
    (hH : ∀ y ∈ Set.Ioi X, 0 ≤ H y)
    (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Set.Ioi X))
    (n : ℕ) {σ : ℝ} (hσ : σ₀ < σ) :
    IntegrableOn (fun y : ℝ => H y * Real.log y ^ n * y ^ (-σ - 1)) (Set.Ioi X) := by
```

```
theorem iteratedDeriv_eq_Mk {H : ℝ → ℝ} {X σc r : ℝ} {F : ℂ → ℂ} (hX : 1 ≤ X)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
    (hint : ∀ σ : ℝ, σc < σ → IntegrableOn (fun y => H y * y ^ (-σ - 1)) (Set.Ioi X))
    (hFM : ∀ s ∈ Metric.ball (σc : ℂ) r, σc < s.re → F s = TableMellinHolo.Mk H X 0 s)
    (n : ℕ) {s : ℂ} (hs : s ∈ Metric.ball (σc : ℂ) r) (hre : σc < s.re) :
    iteratedDeriv n F s = TableMellinHolo.Mk H X n s := by
```

```
theorem landau_extend {H : ℝ → ℝ} {X σc r : ℝ} {F : ℂ → ℂ} (hX : 1 ≤ X)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
    (hH : ∀ y ∈ Set.Ioi X, 0 ≤ H y)
    (hint : ∀ σ : ℝ, σc < σ → IntegrableOn (fun y => H y * y ^ (-σ - 1)) (Set.Ioi X))
    (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.ball (σc : ℂ) r))
    (hFM : ∀ s ∈ Metric.ball (σc : ℂ) r, σc < s.re → F s = TableMellinHolo.Mk H X 0 s) :
    ∃ σ : ℝ, σ < σc ∧ IntegrableOn (fun y : ℝ => H y * y ^ (-σ - 1)) (Set.Ioi X) := by
```
