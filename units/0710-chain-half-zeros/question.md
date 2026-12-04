> Source: session transcript, 2026-12-03

Julian:

> So fuckign prove the whole chain you laid out the last message now in lean !

then, on moving the work into the tree:

> Move all the files  out of scratch and then write the units

From `lean_stage3/Stage3/ChainHalfZeros.lean`, the pinned theorems:

```
theorem wobble_eq {N : ℕ} (hN : 2 ≤ N) :
    HalfSieve.wobble N = HalfSieve.resid (Nat.sqrt N) - HalfSieve.resid N := by
```

```
theorem psi_half_step {x T : ℝ} (hx : 256 ≤ x) (hT : 2 ≤ T) :
    ‖(((Chebyshev.psi (Real.sqrt x) : ℂ) - (Real.sqrt x : ℂ))
        - ((Chebyshev.psi x : ℂ) - (x : ℂ)))
      - (Stage3.zeroPartialSum x T - Stage3.zeroPartialSum (Real.sqrt x) T)‖
      ≤ efErr x T + efErr (Real.sqrt x) T := by
```

```
theorem signChanges_set {k : ℕ} {T : ℝ} (t : Fin (k + 1) → ℝ)
    (hmono : StrictMono t) (h0 : 0 < t 0) (hT : t (Fin.last k) ≤ T)
    (hs : ∀ i : Fin k, (completedRiemannZeta (1/2 + t i.castSucc * I)).re *
      (completedRiemannZeta (1/2 + t i.succ * I)).re < 0) :
    ∃ S : Finset NontrivialZeros, S ⊆ zerosUpTo T ∧ S.card = k := by
```

```
theorem bandMargin_counts (h : BandMargin.StmtBandMargin) (T : ℝ) :
    ∃ T' : ℝ, T ≤ T' ∧ lineCount T' = allCount T' := by
```

```
theorem bandMargin_simple (h : BandMargin.StmtBandMargin) (ρ : NontrivialZeros) :
    riemannZeta.order (ρ : ℂ) = 1 := by
```

```
theorem chain (h : BandMargin.StmtBandMargin) :
    RiemannHypothesis ∧ (∀ ρ : NontrivialZeros, riemannZeta.order (ρ : ℂ) = 1)
      ∧ HalfSieve.WobbleSqrt :=
```
