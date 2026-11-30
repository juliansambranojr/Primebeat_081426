---
id: 0680
date: 2026-11-30
type: decision
title: "Binary refinement of the dyadic rows: fake primes held to exact integer counts at 2^j equal parts of every row; the excess of the top placement over li falls with each level, from 1.4402 at level 0 to 1.022 at level 4, and settles at each fixed level; level 5 breaks the top placement at row 14"
refs: [none]
supersedes: []
follows: 0679
context: unit 0679 held the fake primes to exact counts at the powers of several bases; a relayed side chat asked for the binary refinement, exact counts at the sub-rows of each dyadic row; exploratory, finite rows, no prereg, no verdict
sealed: false
---

**Question.** Held to the real integer count `⌊x⌋` at the points `2^(r−1) + m·2^(r−1−j)` inside every row `r`, can a fake prime system still break the square-root bound on the prime rows, and how does the answer move with the level `j`?

**What ran.** `run/fake_exact.py` through `run/run.sh` and `lab run`, with the spec `sub:j` for `j` from `0` to `5`. The script is the one of unit 0679 with one added breakpoint rule. Every fake integer up to `2^20` is generated as a product, so the counts are exact. Below `2^10` the fake primes are the real primes. Each interval between breakpoints is at most half a row long, so its prime count is forced; the placement inside it is free. Three placements ran: smooth in `log x`, all at the top, all at the bottom. A run stops when a forced prime count is negative. Each row's prime count is compared with `li(2^r) − li(2^(r−1))`. EXPLORATORY: no prereg, no decision rule, no verdict.

**What it shows.** At level `0` (the rows alone) the top placement reaches `fe_top1.0_sub0_R20_r10.ratio_last` 1.4402 times `li` at row 20, residual `fe_top1.0_sub0_R20_r10.resid_over_sqrt_last` 16.63 in units of `2^(r/2)`. The bottom placement reaches `fe_bottom-1.0_sub0_R20_r10.ratio_last` 0.6809. Each level cuts the excess. The top ratio at row 20 is `fe_top1.0_sub1_R20_r10.ratio_last` 1.2544 at level 1, `fe_top1.0_sub2_R20_r10.ratio_last` 1.1053 at level 2, `fe_top1.0_sub3_R20_r10.ratio_last` 1.0712 at level 3 and `fe_top1.0_sub4_R20_r10.ratio_last` 1.022 at level 4. The bottom ratio is `fe_bottom-1.0_sub1_R20_r10.ratio_last` 0.7857, `fe_bottom-1.0_sub2_R20_r10.ratio_last` 0.8604, `fe_bottom-1.0_sub3_R20_r10.ratio_last` 0.9383, `fe_bottom-1.0_sub4_R20_r10.ratio_last` 0.9675 and `fe_bottom-1.0_sub5_R20_r10.ratio_last` 0.986. The excess roughly halves per level.

At each fixed level the ratio settles. At level 1 the top placement reads `fe_top1.0_sub1_R20_r10.rows.16.ratio` 1.24878990007858 at row `16`, `fe_top1.0_sub1_R20_r10.rows.18.ratio` 1.254789001456803 at row `18` and `fe_top1.0_sub1_R20_r10.rows.20.ratio` 1.2543779321594533 at row 20. At level 3 it reads `fe_top1.0_sub3_R20_r10.rows.16.ratio` 1.0698273854203222, `fe_top1.0_sub3_R20_r10.rows.18.ratio` 1.0722050418573408 and `fe_top1.0_sub3_R20_r10.rows.20.ratio` 1.0711742307907688 at the same rows. A ratio that stays above 1 makes the residual grow like `2^r`, past square-root size.

At level 5 the top placement breaks at row `fe_top1.0_sub5_R20_r10.last_row` 14, reason `fe_top1.0_sub5_R20_r10.reason` "negative primes -10 in (31232, 31744]". The smooth placement stays near `li` at every level: residual `fe_smooth0.0_sub0_R20_r10.resid_over_sqrt_last` -1.45 at level 0, `fe_smooth0.0_sub3_R20_r10.resid_over_sqrt_last` -0.05 at level 3.

**What it does not reach.** Two crude placements were run, at the two ends of each interval. No search for the strongest survivor ran. Five levels were run, and the rows stop at `2^20`. The extrapolation that the bound needs a level that grows like `r/2` rests on these five levels and is not a claim of this unit. `arXiv 2309.01567` (Broucke, Debruyne, Révész), Theorem 1.1, builds Beurling systems whose integer counts are accurate to square-root size while the prime counts break it. Accuracy of the counts is therefore not enough. Exactness at points finer than the square root is the open case; unit 0681 runs it.

**Decision.** Exact counts at a fixed number of points per row do not carry step 4. A fixed level leaves a fixed excess over `li` in each row, so the residual grows past square-root size. The leverage, if any, needs the number of exact points per row to grow with the row. The verdict line is Julian's.
