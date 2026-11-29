> Source: session transcript, 2026-11-28, session 7d67eb5d

The go, stated before the loop:

> I think you should run the loop until we are done. 60 sec

Then, the brief for this block:

> Build one Lean module under the repo's module

> loop: block B7.2.10 of lean_stage3/design/table_side.md, module

> lean_stage3/Stage3/TablePhi.lean, and commit it through the pre-commit

From `lean_stage3/Stage3/TablePhi.lean`, the pinned statements:

```
theorem Z_differentiable : Differentiable ℂ Z := by
```

```
theorem exp_Phi {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (Phi C θ X s) = Z s := by
```

```
theorem exp_Phi_of_integrable {C θ X σ₀ : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hσ₀ : θ ≤ σ₀)
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X))
    {s : ℂ} (hs : σ₀ < s.re) :
    Complex.exp (Phi C θ X s) = Z s := by
```

```
theorem zeta_ne_zero_of_integrable {C θ X σ₀ : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hσ₀ : θ ≤ σ₀)
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X))
    {s : ℂ} (hs : σ₀ < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
```

