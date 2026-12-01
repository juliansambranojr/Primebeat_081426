> Source: session transcript, 2026-12-01, session 7d67eb5d

Asked of the fake-prime runs, where the integer counts are held exact:

> Isn’t exactness exactly what this table is?

Then, after the identity was checked on the real primes:

> Write the lean proof

From `lean_stage3/Stage3/TableSplit.lean`, the pinned statements:

```
theorem card_bigPairs (n s : ℕ) (hs : s * s ≤ n) :
    #(bigPairs n s) + s * Nat.primeCounting s = ∑ m ∈ Icc 1 s, Nat.primeCounting (n / m) := by
```

```
theorem card_nonsmooth (n s : ℕ) (hn : n < (s + 1) * (s + 1)) :
    #(bigPairs n s) = #{k ∈ Icc 2 n | ¬ ∀ p : ℕ, p.Prime → p ∣ k → p ≤ s} := by
```

```
theorem split (n s : ℕ) (hn1 : 1 ≤ n) (hs : s * s ≤ n) (hn : n < (s + 1) * (s + 1)) :
    n + s * Nat.primeCounting s
      = 1 + (∑ m ∈ Icc 1 s, Nat.primeCounting (n / m)) + smoothCount n s := by
```

```
theorem split_sqrt (n : ℕ) (hn1 : 1 ≤ n) :
    n + Nat.sqrt n * Nat.primeCounting (Nat.sqrt n)
      = 1 + (∑ m ∈ Icc 1 (Nat.sqrt n), Nat.primeCounting (n / m)) + smoothCount n (Nat.sqrt n) :=
```

And the two definitions they use:

```
def smoothCount (n s : ℕ) : ℕ :=
  #{k ∈ Icc 2 n | ∀ p : ℕ, p.Prime → p ∣ k → p ≤ s}
```

```
def bigPairs (n s : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 s).sigma (fun m => {p ∈ Ioc s (n / m) | p.Prime})
```

