> Source: session transcript, 2026-12-03

Julian:

> Ok then what come after pattern and slack what gets inherited after that?

then, to writing the two lemmas in Lean:

> Yes

From `lean_stage3/Stage3/RowTower.lean`, the pinned statements:

```
theorem step_dvd_rows {n n' : ℕ} (h : n ≤ n') :
    step (smallPrimes (2 ^ n)) ∣ step (smallPrimes (2 ^ n')) :=
```

```
theorem slack_split {P Q : Finset ℕ} (hPQ : P ⊆ Q) (N : ℕ) :
    newTerms P N = midTerms P Q N + newTerms Q N := by
```

```
theorem tower_step {n n' : ℕ} (hn : 1 ≤ n) (h : n ≤ n') (k : ℕ)
    (hD : step (smallPrimes (2 ^ n)) ∣ n' + k * step (smallPrimes (2 ^ n')) - n) :
    netRounding (2 ^ (n' + k * step (smallPrimes (2 ^ n'))))
      = netRounding (2 ^ n)
        + midTerms (smallPrimes (2 ^ n)) (smallPrimes (2 ^ n')) (2 ^ n')
        + newTerms (smallPrimes (2 ^ n')) (2 ^ (n' + k * step (smallPrimes (2 ^ n')))) := by
```
