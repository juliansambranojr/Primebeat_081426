> Source: session transcript, 2026-12-01, session 7d67eb5d

The target, set by Julian:

> Prove WobbleSqrt, the one open line of lean_stage3/design/table_to_proof.md, with no use of the Riemann hypothesis.

After the reply that sized one candidate, the truncation of each band with its rounding term:

> Let's try something different. Prove this in lean first

From `lean_stage3/Stage3/BandMargin.lean`, the pinned statements:

```
theorem signChange_of_margin {a b Fa Fb : ℝ} (hF : Fa * Fb < 0)
    (ha : |a - Fa| < |Fa|) (hb : |b - Fb| < |Fb|) : a * b < 0 := by
```

```
theorem rh_of_bandMargin (h : StmtBandMargin) : RiemannHypothesis := by
```

```
theorem wobbleSqrt_of_bandMargin (h : StmtBandMargin) : HalfSieve.WobbleSqrt :=
```

Then:

> And it connects to our work in the table

```
theorem cellsSqrt_of_bandMargin (h : StmtBandMargin) :
    ∃ (C : ℝ) (r₀ : ℤ), CellResidual.CellsSqrt C r₀ :=
```

And the statement they take:

```
def StmtBandMargin : Prop :=
  ∀ T : ℝ, ∃ T' : ℝ, T ≤ T' ∧ ∃ (k : ℕ) (t : Fin (k + 1) → ℝ) (F : ℝ → ℝ),
    StrictMono t ∧ 0 < t 0 ∧ t (Fin.last k) ≤ T' ∧
    (∀ i : Fin k, F (t i.castSucc) * F (t i.succ) < 0) ∧
    (∀ j : Fin (k + 1), |lineRe (t j) - F (t j)| < |F (t j)|) ∧
    allCount T' ≤ (k : ℤ)
```
