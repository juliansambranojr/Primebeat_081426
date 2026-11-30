---
id: 0671
date: 2026-11-30
type: decision
title: "The criterion's input is the forward-and-back sum the odd copies amplify: Alpoge's primeRemainder carries the weight 1/(s(1−s)) at each zero, the weight of A(r), so the criterion already takes a one-sided bound on that sum, twisted and at real x, and step 4's target stays the twisted rows' bound"
refs: [lean_stage3/Stage3/TableLandauLemma.lean::landau_extend]
supersedes: []
follows: 0670
context: Unit 0670 found that the odd copies amplify A(r), the zeros' waves weighted by 1/(ρ(1−ρ)); the answer said step 4 would become a bound on A(r) fed to the criterion, and named as unchecked whether the criterion can take it; Julian said do it; the criterion and the remainder it bounds were read; a reading, with no run
sealed: false
---

**Question.** Can the criterion, `TableCriterion.LFunction_ne_zero` through `TablePolar.landau`, take a bound on `A(r)` in place of a bound on the row?

**What was read.** `TableCriterion.lean`, `TwistedTable.lean` and `TableNear.lean` in the kernel, `analysis/2026-11-28/lean_rh/`, whose Landau step rests on `TableLandauLemma.landau_extend`, and the definition of `primeRemainder` in the RH proof's source, `New/Reduction/Zeros/PrimeError.lean`.

**The criterion's input.** The criterion takes `primeRemainder d q₀ x ≤ A·x^(β−1)` for large real `x`, an upper bound only. The remainder is defined at `PrimeError.lean:74` as `R(x) = Σ_(n≤x) λ(n)(1/n − 1/x) − log x/φ(q) − c`. The `1/n` part sums from the start, the look back. The `1/x` part reads the whole count from the far end `x`.

**Its weight.** In the criterion's proof, the transform of `R` has residue `n(s)/φ(q₀)/(s(1−s))` at each zero, at `TableCriterion.lean:35`. That is the weight `1/(ρ(1−ρ))` of `A(r)` in unit 0670. So `x·R(x)` is a sum `Σ x^ρ/(ρ(1−ρ))`, and at `x = 2^r` it has the shape of `A(r)`.

**Where the two differ.** His count is twisted: prime powers `n ≡ 1` mod `q`, each weighted by `1 − (n/d)` for a prime `d`. The twist keeps every weight at zero or above and gives his Landau step its sign. Ours counts all primes. He needs one side, the upper bound; our `A(r)` changes sign from row to row. His bound is at every real `x`; `TwistedTable.StmtRowsUpper` already states it on the rows at the ladder points `a·2^r`, and `TwistedTable.bound_of_rows` returns it to real `x`.

**Decision.** Step 4's target is unchanged. `StmtRowsUpper` was already a one-sided bound on this forward-and-back sum, on the twisted rows. The odd copies of Chebyshev's identity reached the same target from the table. The open piece is unchanged too: `TableNear.le_mul_rpow` still takes the bound from Alpoge's `star_inequality`. What the table work adds is this sum measured on our rows, in unit 0668, unit 0669 and unit 0670: the look back leaves no lean in rows, and the copies amplify exactly this sum. The next measurement is the odd copies on the twisted count, the criterion's exact input. No outcome marked.
