---
id: 0679
date: 2026-11-30
type: decision
title: "Fake primes held to exact integer counts at the powers of several bases: with base 2 alone they keep a fixed share of li and break the square-root bound; adding base 3 breaks every large tilt in the short intervals between powers of 2 and 3; with bases 2, 3, 5, 7 the smooth fake stays at square-root size to row 22"
refs: [none]
supersedes: []
follows: 0678
context: unit 0678 matched only the powers of 2; Julian relayed that every base has a table, so the family of tables fixes the integer count at every x, and asked for the sharper test, exact counts at 2^r and 3^s; exploratory, finite rows, no prereg, no verdict
sealed: false
---

**Question.** Held to the real integer count `⌊x⌋` at every power of 2 and of 3 (and then of 5 and 7), can a fake prime system still break the square-root bound on the prime rows?

**What ran.** `run/fake_exact.py` through `run/run.sh` and `lab run`. Fake primes are real numbers; every fake integer up to `2^20` (or `2^22`) is generated as a product, so the counts are exact. Below `2^10` the fake primes are the real primes. The breakpoints are all powers of the chosen bases; no gap between two of them is longer than a factor 2, so a product of two fake primes with one inside a gap lies past it, and the prime count of each gap is forced. Where the primes sit inside a gap is the free choice: spread smoothly in `log x`, all at the top, all at the bottom, or a share `α` moved to the top (`α > 0`) or the bottom (`α < 0`) and the rest smooth. A run stops when a forced prime count is negative. Each dyadic row's prime count is compared with `li(2^r) − li(2^(r−1))`. EXPLORATORY: no prereg, no decision rule, no verdict.

**Base 2 alone.** Every placement runs to row `fe_top1.0_2_R20_r10.last_row` 20. All at the top gives `fe_top1.0_2_R20_r10.ratio_last` 1.4402 times `li`, residual `fe_top1.0_2_R20_r10.resid_over_sqrt_last` 16.63 in units of `2^(r/2)`; all at the bottom gives `fe_bottom-1.0_2_R20_r10.ratio_last` 0.6809, residual `fe_bottom-1.0_2_R20_r10.resid_over_sqrt_last` -12.05. The smooth spread holds a fixed share, `fe_smooth0.0_2_R22_r10.rows.11.ratio` 0.9783 at row 11 and `fe_smooth0.0_2_R22_r10.rows.22.ratio` 0.962550912122936 at row 22, so its residual grows with the row: `fe_smooth0.0_2_R22_r10.rows.11.resid_over_sqrt` -0.06709506421483327 at row 11 and `fe_smooth0.0_2_R22_r10.rows.22.resid_over_sqrt` -2.566832776021755 at row 22. Base 2 alone does not hold the bound.

**Bases 2 and 3.** All at the top breaks at row `fe_top1.0_2-3_R20_r10.last_row` 15, in the gap `(3^10, 2^16]`; all at the bottom breaks at row `fe_bottom-1.0_2-3_R20_r10.last_row` 11, in `(2^11, 3^7]`. A tilt of `α` = 0.25 breaks at row `fe_tilt0.25_2-3_R20_r10.last_row` 19, in `(2^19, 3^12]`; `α` = −0.25 at row `fe_tilt-0.25_2-3_R20_r10.last_row` 11; even `α = −0.02` breaks at row `fe_tilt-0.02_2-3_R20_r10.last_row` 19. Every break is in a short gap between a power of 2 and a power of 3. A tilt of `α` = 0.1 survives, at `fe_tilt0.1_2-3_R20_r10.ratio_last` 0.9391 and residual `fe_tilt0.1_2-3_R20_r10.resid_over_sqrt_last` -2.3, near the smooth spread's `fe_smooth0.0_2-3_R20_r10.resid_over_sqrt_last` -1.87. With base 2 alone the same range of tilts moves the residual from `fe_tilt0.25_2_R20_r10.resid_over_sqrt_last` -0.72 to `fe_tilt-0.25_2_R20_r10.resid_over_sqrt_last` -6.64. The smooth spread with bases 2 and 3 was not traced row by row.

**Bases 2, 3, 5 and 7.** The smooth spread swings around `li` and stays at square-root size: residual `fe_smooth0.0_2-3-5-7_R22_r10.rows.19.resid_over_sqrt` 0.17177959390891795 at row 19, `fe_smooth0.0_2-3-5-7_R22_r10.rows.21.resid_over_sqrt` -0.7571269981759436 at the row after next and `fe_smooth0.0_2-3-5-7_R22_r10.rows.22.resid_over_sqrt` -0.5736687135217551 at row 22, ratio `fe_smooth0.0_2-3-5-7_R22_r10.rows.22.ratio` 0.9916303974821863.

**Decision.** The freedom that lets a fake system break the bound under one base is cut by the second base, in the short gaps between powers of 2 and powers of 3. With four bases the plain smooth fake stays at square-root size through the rows run. So the leverage for step 4 is the agreement between the tables of different bases, where the gaps between their powers are short. This run is finite and searches a few placements, so it shows where to look and proves nothing; a placement that survives two bases with a residual past square-root size was not searched for. The verdict line is Julian's.
