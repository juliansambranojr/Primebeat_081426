---
id: 0645
date: 2026-11-29
type: measurement
title: "Chebyshev's identity split at a row's band: the other scales stay flat against the band's copies, and they pin the band alone"
refs: [lean_stage3/Stage3/SelfBound.lean::self_bound_resid]
supersedes: []
follows: 0644
context: unit 0644 found Chebyshev's identity first among the tree's candidates for block B7.3's second evaluation; this unit sizes the self-bound form on the dyadic scales under a comparison committed before the run (`table_side.md`, candidate 11, commit 779a9893); exploratory, no prereg, no verdict
sealed: false
---

**Question.** In `SelfBound.self_bound_resid`, the sum of the staircase's residuals at the scales `N/k` equals `log N! − N·H_N`, with no prime on that side. At `N = 2^R`, split the sum at row `r`'s band, the `k` with `N/k` in `(2^(r−1), 2^r]`, chosen so the band holds about `2^(r/2)` copies. Do the other scales stay flat against that count, and does the identity pin the band by itself?

**What ran.** `run/band.py`, through `run/run.sh` and `lab run`. EXPLORATORY: no prereg, no decision rule beyond the comparison written first, no verdict. The comparison is candidate 11 of block B7.3 in `lean_stage3/design/table_side.md`, committed before the run as 779a9893. A sieve of the primes and prime powers gives the staircase; for `R` from `band.R_min` 12 to `band.R_max` 28 the row is `r = round(2R/3)` and the band holds `c = 2^(R−r)` of the `k`. The far side `F` is the `k` below the band and the near side `P` the `k` above it, with `(1+γ)N` added. `G = log N! − N·H_N + (1+γ)N` is computed with no prime. Each part is over `c·2^(r/2)`: `b`, `f`, `p`, `g`.

**The identity.** The three parts add to `G` at every `R` to a relative `band.read.check_rel_max` 5.8772976613071385e-15 of `log N!`, inside the written `band.read.check_rel_rule` 1e-09. `G` itself is a logarithm: `band.rows[0].G_free` 4.5779 at `R` = 12 and `band.rows[16].G_free` 10.123 at `R` = 28, so `g` is at most `band.read.abs_g_max` 0.0179.

**The flat half passes as written.** `|f|` is at most `band.read.abs_f_max` 0.1427 and `|p|` at most `band.read.abs_p_max` 0.2855, inside the written `band.read.bound_rule` 2, and the slope of `|f| + |p|` against `R` is `band.read.slope_abs_f_plus_abs_p` -0.0185, below the written `band.read.slope_rule` 0.05. At `R` = `band.rows[0].R` 12 (row `band.rows[0].r` 8, `band.rows[0].c` 16 copies) the parts are `b` `band.rows[0].b` -0.1249, `f` `band.rows[0].f` -0.1427 and `p` `band.rows[0].p` 0.2855. At `R` = `band.rows[8].R` 20 (row `band.rows[8].r` 13, `band.rows[8].c` 128 copies) they are `band.rows[8].b` -0.0168, `band.rows[8].f` -0.0232 and `band.rows[8].p` 0.0406. At `R` = `band.rows[16].R` 28 (row `band.rows[16].r` 19, `band.rows[16].c` 512 copies) they are `band.rows[16].b` -0.0159, `band.rows[16].f` 0.002 and `band.rows[16].p` 0.0139. So the other scales do not grow against the band's copies; on this range they shrink.

**The band is pinned only by the other scales.** `b` against `−(f + p)` correlates at `band.read.corr_b_minus_f_plus_p` 0.9968 across the `R`, `b` with `f` at `band.read.corr_b_f` 0.6292 and `b` with `p` at `band.read.corr_b_p` -0.8877. With `g` near nothing, the identity says the band is minus the other scales, and nothing more. The other scales' residuals are the same unknowns as the band's. This is the circularity the comparison named, the one the sub-cells showed.

**The band is an average.** `b` is the band's mean residual over the square root of its row. At `R` = 28 it is `band.rows[16].band_mean_over_sqrt` -0.0159, where the row's own residual at `2^r` is `band.rows[16].own_resid_over_sqrt` 0.2573; at `R` = 12 they are `band.rows[0].band_mean_over_sqrt` -0.1249 and `band.rows[0].own_resid_over_sqrt` -0.2817. The band's copies are the residual at different points of the row, so their mean is smaller than the row's own residual and carries its sign only some of the time.

**What it says.** The self-bound identity has the size the shape asks for: a band of `2^(r/2)` copies beside other scales that stay flat against it. What it lacks is the second evaluation of the other scales. It is one equation, and it ties the band to them exactly. A bound on the band from below needs a bound on the far and near sides from above, and those are residuals of the same kind. One identity to one bound, no theorem.
