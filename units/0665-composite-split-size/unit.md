---
id: 0665
date: 2026-11-29
type: decision
title: "The composite split as the second evaluation of a row: its parts are prime counts of smaller scales, and bounding them one by one loses a factor near 2^(r/4)/r, so the sieve alone closes only at Chebyshev's strength"
refs: [lean_stage3/Stage3/CompositeSplit.lean::composites_no_signs]
supersedes: []
follows: 0664
context: Step 4 of the chain in TableClose.rh_of_table_region, the bound on the rows, calls Alpoge's star_inequality; Julian's Chebyshev move (unit 0663) names the composite split as the sieve; this unit sizes the split as step 4's second evaluation, as block B7.3 sized its other candidates; exploratory, with no prereg and no verdict
sealed: false
---

**Question.** Can the composite split of unit 0490 be the second evaluation step 4 needs, a way to compute a row's prime count from something other than the row?

**What ran.** `run/split_size.py`, through `run/run.sh` and `lab run`, sieves the primes to `2^28` and takes `N = 2^r` for each row from twelve to twenty-eight. `composites_no_signs` gives `π(N) = N − 1 − ∑_{p ≤ √N} (rough(N, p) − 1)`, one part per prime up to the square root. For a prime with `p³ > N`, a part is exact in prime counts: `rough(N, p) = 1 + π(N/p) − π(p − 1)`. Its residual is then `e_p = R(N/p) − R(p − 1)`, with `R = π − li`. The script reports, in units of `h = 2^(r/2)`: the row's own residual, the signed and the absolute sum of the large parts' residuals, and `∑_{p ≤ √N} p^(−1/2)`, the factor a bound loses if it bounds each part's residual by the square root of its scale. `run/split_size2.py` is the same with `li(y) − ½ li(√y)` as the smooth part. EXPLORATORY: no prereg, no decision rule.

**The parts.** There are `split_size.20.parts` 172 primes at row twenty, `split_size.28.parts` 1900 at row twenty-eight; of them `split_size.20.large_parts` 146 and `split_size.28.large_parts` 1783 are large, so almost every part is a prime count at a smaller scale.

**The lost factor.** Bounding each part's residual by the square root of its scale gives the row's bound times `∑ p^(−1/2)`: `split_size.12.loss_sum_p_neg_half` 4.75 at row twelve, `split_size.20.loss_sum_p_neg_half` 12.78 at row twenty and `split_size.28.loss_sum_p_neg_half` 35.03 at row twenty-eight. It grows like `2^(r/4)/r`; the column `4·2^(r/4)/r` reads `split_size.12.loss_pred_2r4_over_r` 2.67, `split_size.20.loss_pred_2r4_over_r` 6.4 and `split_size.28.loss_pred_2r4_over_r` 18.29, a fixed ratio to the first. At exponent `θ` the same sum is `∑ p^(−θ)`, near `N^((1−θ)/2)/log N`, which grows for every `θ < 1`. An induction on the rows through the split therefore closes only at `θ = 1`, the strength of Chebyshev's own bound.

**What the measured parts do.** With `li` as the smooth part the large parts' residuals share a sign: their absolute sum is `split_size.28.sum_abs_e_large_over_h` 1.712 and their signed sum `split_size.28.sum_e_large_over_h` -1.641 at row twenty-eight, against the row's own `split_size.28.R_over_h` -0.057. That common sign is the prime-square term. With it in the smooth part the signed sum falls to `split_size2.28.sum_e_large_over_h` -0.178 while the absolute sum is `split_size2.28.sum_abs_e_large_over_h` 0.493, up from `split_size2.12.sum_abs_e_large_over_h` 0.128 at row twelve. So the parts' residuals cancel among themselves; a bound one part at a time cannot see it.

**Decision.** The composite split, bounded part by part, is ruled out as step 4's second evaluation: the factor it loses is `∑_{p ≤ √N} p^(−θ)`, about `2^(r/4)/r` at `θ = ½`. This is a size failure, so the design changes and the tactic does not. What would carry it is a bound on the parts' residuals together, the cancellation the second run measures, which is the same open object block B7.3's Candidate 11 reached from the self-bound identity. No outcome marked.
