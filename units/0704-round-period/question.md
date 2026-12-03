> Source: session transcript, 2026-12-03

Julian:

> Is there another inheritance after that?

then:

> Write it please

From `lean_stage3/Stage3/RoundPeriod.lean`, the pinned statements:

```
theorem rounding_period (q n : ℕ) (hq : 0 < q) (h : Nat.Coprime 2 q) :
    1 ≤ orderOf (2 : ZMod q) ∧
      Int.fract (((2 ^ (n + orderOf (2 : ZMod q)) : ℕ) : ℚ) / (q : ℚ))
        = Int.fract (((2 ^ n : ℕ) : ℚ) / (q : ℚ)) := by
```

```
theorem rounding_even (q n : ℕ) :
    Int.fract (((2 ^ (n + 1) : ℕ) : ℚ) / ((2 * q : ℕ) : ℚ))
      = Int.fract (((2 ^ n : ℕ) : ℚ) / (q : ℚ)) := by
```

```
theorem sieve_term_period {N : ℕ} {T : Finset ℕ} (hT : T ⊆ smallPrimes N) (h2 : 2 ∉ T) (n : ℕ) :
    1 ≤ orderOf (2 : ZMod (∏ p ∈ T, p)) ∧
      Int.fract (((2 ^ (n + orderOf (2 : ZMod (∏ p ∈ T, p))) : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ))
        = Int.fract (((2 ^ n : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ)) := by
```
