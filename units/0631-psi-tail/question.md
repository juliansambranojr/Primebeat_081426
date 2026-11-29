> Source: session transcript, 2026-11-28, session 7d67eb5d

The go, stated before the loop:

> I think you should run the loop until we are done. 60 sec

Then, the brief for this block:

> Build one Lean module under the repo's module loop: block B6.2b of lean_stage3/design/target_logsaving.md, module lean_stage3/Stage3/PsiTail.lean, and commit it through the pre-commit gate with its unit.

From `lean_stage3/Stage3/PsiTail.lean`, the pinned statements:

```
theorem integral_logTail {B a : ℝ} (hB : 0 < B) (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => Real.log t ^ (-(B + 1)) / t) (Set.Ioi a) ∧
      ∫ t in Set.Ioi a, Real.log t ^ (-(B + 1)) / t = Real.log a ^ (-B) / B := by
```

```
theorem E_div_integrableOn_of_saving (h : PsiLogSaving.StmtPsiLogSaving) :
    IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1) := by
```

```
theorem G_eq_of_integrable
    (hint : IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1))
    {y : ℝ} (hy : 1 < y) :
    LandauWindow.G y = WindowsOfRH.c0 * y + WindowsOfRH.r y := by
```

```
theorem r_le_of_saving (h : PsiLogSaving.StmtPsiLogSaving) {B : ℝ} (hB : 0 < B) :
    ∃ y₀ : ℝ, 1 < y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
      |WindowsOfRH.r y| ≤ y * (Real.log y ^ (-B) / B) := by
```
