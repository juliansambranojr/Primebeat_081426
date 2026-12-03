> Source: session transcript, 2026-12-03

Julian:

> Well if the table four zeros is at the upstream of the integers it must contribute a bound of some sort or at least a property of inheritance to the lower rows. There is no view from nowhere

then:

> Ok add it to lean

and:

> Run it

From `lean_stage3/Stage3/ZeroInherit.lean`, the pinned statements:

```
theorem resid_double {m : ℕ} (hm : 1 ≤ m) :
    HalfSieve.resid (2 ^ (2 * m)) = HalfSieve.resid (2 ^ m) - HalfSieve.wobble (2 ^ (2 * m)) := by
```

```
theorem resid_doublings {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    HalfSieve.resid (2 ^ (2 ^ j * m))
      = HalfSieve.resid (2 ^ m) - ∑ i ∈ Icc 1 j, HalfSieve.wobble (2 ^ (2 ^ i * m)) := by
```

```
theorem zero_inherits {r d : ℕ} (hr : d + 2 ≤ r)
    (hz : Construction.tableFrom TableRoute.rowN (r : ℤ) d = 0) (j : ℕ) :
    ∑ k ∈ range (d + 2), (-1 : ℝ) ^ k * ((d + 1).choose k : ℝ)
        * HalfSieve.resid (2 ^ (2 ^ j * (r - k)))
      = -(∑ k ∈ range (d + 2), (-1 : ℝ) ^ k * ((d + 1).choose k : ℝ)
            * Stage3.Li ((2 ^ (r - k) : ℕ) : ℝ))
        - ∑ i ∈ Icc 1 j, ∑ k ∈ range (d + 2), (-1 : ℝ) ^ k * ((d + 1).choose k : ℝ)
            * HalfSieve.wobble (2 ^ (2 ^ i * (r - k))) := by
```
