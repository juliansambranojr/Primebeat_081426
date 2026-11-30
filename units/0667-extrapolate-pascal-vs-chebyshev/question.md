> Source: session transcript, 2026-11-29

After the answer said the cells past row ninety-two cannot be computed without the rows' prime counts, Julian said:

> If this is a rate of change why can't we just apply the rate to the rows we can see and extrapolate out. Thsi is differences of differences. So is the chebyshev that was able to help prove alpoge. Do you see where I'm going with this?

The answer read it as Alpoge's step 4 built from the table, with Chebyshev's bound on the far rows, and said it would size it. Julian said:

> Go

After the sizing, the answer asked whether to log it, and Julian said:

> Yes

From `lean_stage3/Stage3/SelfBound.lean`:

```
theorem self_bound_resid (N : ℕ) :
    ∑ k ∈ Icc 1 N, (Chebyshev.psi ((N : ℝ) / (k : ℝ)) - (N : ℝ) / (k : ℝ))
      = ∑ n ∈ Icc 1 N, Real.log (n : ℝ) - (N : ℝ) * ∑ k ∈ Icc 1 N, 1 / (k : ℝ) := by
```
