---
id: 0686
date: 2026-12-01
type: decision
title: "The parts of the split by largest prime factor, sized on the real primes: the signed sum over the points x/m stays at square-root size while its terms add up to the three-quarter power, so a bound taken term by term loses a growing factor"
refs: [lean_stage3/Stage3/TableSplit.lean::split, lean_stage3/Stage3/TableSplit.lean::split_sqrt]
supersedes: []
follows: 0683
context: unit 0683 proved the split of the integers up to n by largest prime factor; this unit measures each part of that identity on the real primes at x a power of two, to size what a proof of step 4 through the identity must bound; exploratory, finite rows, no prereg, no verdict
sealed: false
---

**Question.** The split of unit 0683 gives `π(x)` from the counts at the points `x/m`, the count at `√x`, and the smooth count. How large is each part's residual against `√x` on the real primes?

**What ran.** `run/hyper.py` through `run/run.sh` and `lab run`, at `x = 2^r` for rows `10` to `28`. With `s = ⌊√x⌋`, the script computes `A(x) = Σ_{2 ≤ m ≤ s} [π(x/m) − π(s)]` and takes the smooth count `B(x)` from the identity `x = 1 + [π(x) − π(s)] + A + B`. Up to row `24` it also computes `B` by a separate sieve and compares the two as integers. Residuals are taken against Riemann's `R` function, by the Gram series. Every size below is in units of `√x`.

**The identity on the real primes.** The separate sieve agrees with the identity at `hyper_R28.summary.rows_checked_by_sieve` 15 rows, with `hyper_R28.summary.rows_failed` 0 failures. At row `28` the parts are `hyper_R28.28.pi` 14630843 primes, `hyper_R28.28.A` 164943856 products with a prime above `√x`, and `hyper_R28.28.B_identity` 88862656 smooth integers.

**The signed sum.** The sum of the residuals at the points `x/m`, for `m` from `2` to `s`, reads `hyper_R28.16.S_riem` 0.0002 at row `16`, `hyper_R28.20.S_riem` 0.1231 at row `20`, `hyper_R28.24.S_riem` -0.0298 at row `24`, `hyper_R28.27.S_riem` -0.159 at row `27` and `hyper_R28.28.S_riem` -0.0487 at row `28`. Its largest size over all the rows is `hyper_R28.summary.max_abs_S_riem` 0.159.

**The terms of the sum.** The sizes of the same terms add up to `hyper_R28.10.S_riem_abs` 0.41 at row `10`, `hyper_R28.16.S_riem_abs` 0.7642 at row `16`, `hyper_R28.20.S_riem_abs` 1.3575 at row `20`, `hyper_R28.24.S_riem_abs` 2.0858 at row `24` and `hyper_R28.28.S_riem_abs` 3.7751 at row `28`. Against `x^(3/4)` the same totals read `hyper_R28.16.S_riem_abs_over_x34` 0.0478, `hyper_R28.20.S_riem_abs_over_x34` 0.0424, `hyper_R28.24.S_riem_abs_over_x34` 0.0326 and `hyper_R28.28.S_riem_abs_over_x34` 0.0295. So the terms' total tracks `x^(3/4)`, and the signs cancel all of it but a part of size `√x`.

**The term at the square root.** The identity carries `(s − 1)·[π(s) − R(s)]`. It reads `hyper_R28.16.sqrtterm_riem` -0.4546 at row `16`, `hyper_R28.24.sqrtterm_riem` 1.4646 at row `24`, `hyper_R28.27.sqrtterm_riem` -3.6726 at row `27` and `hyper_R28.28.sqrtterm_riem` 2.737 at row `28`. Its largest size is `hyper_R28.summary.max_abs_sqrtterm_riem` 3.6726, at row `hyper_R28.summary.row_max_sqrtterm` 27.

**The residual at x.** The residual of `π(x)` itself stays within `hyper_R28.summary.max_abs_Rr_x` 0.0229 over all the rows. The identity is exact, so the smooth count's residual cancels the term at the square root and the signed sum down to that size.

**The lost factor.** Suppose every point `y ≤ x/2` has a residual of size at most `C·y^θ`. A bound on the sum taken term by term gives `C·x^θ·Σ m^(−θ)`, which is of size `x^θ·x^((1−θ)/2)`. At `θ = 1/2` the factor lost is `x^(1/4)`. It grows with `x`. By the lost-factor rule this is a design failure of the term-by-term route. The proof of the identity is sound.

**What it does not reach.** The rows stop at `2^28`. The main terms are Riemann's `R` at each point; the smooth count has no main term of its own here, so its residual is read off the identity. Nothing here is a bound.

**Decision.** A proof of step 4 through the split bounds two quantities with their signs. The first is the signed sum over the points `x/m`. The second is the term at `√x` together with the smooth count's residual, taken as one quantity. The next Lean module writes the smooth count through the primes up to `s`, which makes the second quantity a statement about the primes up to `√x`. The verdict line is Julian's.
