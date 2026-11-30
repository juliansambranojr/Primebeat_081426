---
id: 0678
date: 2026-11-30
type: decision
title: "Fake primes with exactly 2^(r-1) integers in every dyadic row: the prime count of each row is forced by the rows before, the placement inside the row is free, and that freedom moves the prime rows to a fixed share of li (1.3657 or 0.7064 at row 30); the table's own facts cannot give step 4"
refs: [none]
supersedes: []
follows: 0677
context: Julian asked whether the table's contents, the rows and their differences, can carry step 4 of TableClose.rh_of_table_region; the one fact of the real integers the table holds at every row is the pair identity, exactly 2^(r-1) integers in a row; the question put, and Julian's "Go ahead": is there a fake prime system with those exact counts whose primes break the square-root bound; exploratory, no prereg, no verdict
sealed: false
---

**Question.** Is there a fake (Beurling) prime system whose integers number exactly `2^(r−1)` in every row `(2^(r−1), 2^r]`, as the real integers do, and whose prime rows leave `li` by more than the square-root size?

**What ran.** `run/fake_dyadic.py` through `run/run.sh` and `lab run`. Fake primes sit on the lattice `u = i/B` (`u` the base-2 log of the prime), several at one point if wanted; the first sits at 2. The fake integers are all products of fake primes, counted exactly by the recurrence `n·a_n = Σ_(j ≤ n) σ_j·a_(n−j)`, `σ_j = Σ_(d | j) d·p_d`, in integers. A product of two fake primes with one in row `r` lies past row `r`, so the composites in row `r` come only from the rows before it, and the prime count of row `r` is forced: `2^(r−1)` minus those composites, the pair identity. The script asserts the row total `2^(r−1)` at every row. The places of the primes inside a row are free; four rules are run: all at the top of the row, all at the bottom, a smooth spread with density `2^u/u`, and top for three rows then bottom for three. Each row's prime count is compared with `li(2^r) − li(2^(r−1))`. EXPLORATORY: no prereg, no decision rule, no verdict.

**What it shows.** With all primes at the top of their row, the prime rows are `fake_top_B16_R30.summary.ratio_last` 1.3657 times `li` at row `fake_top_B16_R30.summary.R` 30, and the residual is `fake_top_B16_R30.summary.resid_over_sqrt_last` 292.45 in units of `2^(r/2)`. With all at the bottom they are `fake_bottom_B16_R30.summary.ratio_last` 0.7064 times `li`, residual `fake_bottom_B16_R30.summary.resid_over_sqrt_last` -234.79. Both ratios hold nearly fixed from row to row in the run's rows, so the residual grows like the row itself, past every power below one.

The smooth spread comes near `li`, and its offset is the lattice's: `fake_smooth_B8_R26.summary.ratio_last` 1.0417 at `B` = 8, `fake_smooth_B16_R26.summary.ratio_last` 1.0222 at 16 and `fake_smooth_B32_R26.summary.ratio_last` 0.9899 at 32, at row 26.

Not every rule survives: switching top and bottom every three rows forces a negative prime count, `fake_swing3_B16_R30.summary.negative_primes` -8108, at row `fake_swing3_B16_R30.summary.last_row` 24. The exact counts constrain the placements; they do not fix the prime rows.

**Decision.** The table's facts at every row, the exact `2^(r−1)` integers per row, the pair identity and Pascal's recurrence, hold in fake systems whose prime rows are a fixed share away from `li`. So no proof that uses only those facts can give the rows within any power below one of `li`, and step 4 from the table alone needs a fact about the integers inside each row: where they sit, at every `x`, which the real integers fix as `⌊x⌋`. The table's dyadic data alone does not carry step 4. Rows to 30 only; the limits of the two ratios are not proved here. The verdict line is Julian's.
