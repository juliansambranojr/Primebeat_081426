> Source: session transcript, 2026-12-03

Julian:

> Ok, so if the four zeros create this inheritance then what is the next inheritance?

then:

> Yes ass the lean lemma

From `lean_stage3/Stage3/RoundSquare.lean`, the pinned statements:

```
theorem rounding_double (q k : ℕ) (hq : 0 < q) :
    Int.fract (((2 ^ (2 * k) : ℕ) : ℚ) / (q : ℚ))
      = Int.fract ((q : ℚ) * (Int.fract (((2 ^ k : ℕ) : ℚ) / (q : ℚ))) ^ 2) := by
```

```
theorem sieve_term_double {m : ℕ} {T : Finset ℕ} (hT : T ⊆ smallPrimes (2 ^ (2 * m))) :
    T ⊆ smallPrimes (2 ^ (2 * (2 * m))) ∧
      Int.fract (((2 ^ (2 * (2 * m)) : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ))
        = Int.fract (((∏ p ∈ T, p : ℕ) : ℚ)
            * (Int.fract (((2 ^ (2 * m) : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ))) ^ 2) := by
```
