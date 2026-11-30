---
id: 0681
date: 2026-11-30
type: decision
title: "Fake primes held to exact integer counts at points finer than the square root of each row: every top and bottom placement breaks within three rows; at the square-root spacing the smooth placement survives to row 20 at square-root size; one moved real prime survives at the real system's residual"
refs: [none]
supersedes: []
follows: 0680
context: unit 0680 showed that a fixed number of exact points per row leaves a fixed excess over li; Julian relayed that exactness finer than the square root was the open case, untested by any paper or run; exploratory, finite rows, no prereg, no verdict
sealed: false
---

**Question.** Held to the real integer count `⌊x⌋` at points spaced `s = max(1, 2^(⌊r/2⌋ − k))` inside every row `r`, can a fake prime system still break the square-root bound? At `k = 0` the spacing is the square root of the row; each step in `k` halves it.

**What ran.** `run/fake_fine.py` through `run/run.sh` and `lab run`, rows to `2^20`, the real primes below `2^10`. In each row the prime count of every interval is forced by the exact counts. The script places a whole row's primes, then forms their products once, since a product with a factor in row `r` lies past row `r`. A run stops when a forced prime count is negative. The placements: `top`, `bottom` and `smooth` (geometric points) inside each interval; `nudge`, the real primes with one prime of row `11` moved a share of the way to its interval's top, and the smooth points wherever the forced count then differs from the real count; `drift`, the smooth points each moved a share of the way to the interval's top (to the bottom for a negative share). A control, `real`, uses the real primes in every row. EXPLORATORY: no prereg, no decision rule, no verdict.

**What it shows.** The control runs to row `ff_real0.0_k0_R20_r20.last_row` 20 with residual `ff_real0.0_k0_R20_r20.resid_over_sqrt_last` -0.05 in units of `2^(r/2)`.

At the square-root spacing (`k = 0`) the top placement breaks in the row after `ff_top0.0_k0_R20_r10.last_row` 12, reason `ff_top0.0_k0_R20_r10.reason` "row 13: negative primes -2 in (4160, 4224]". The bottom placement breaks in the row after `ff_bottom0.0_k0_R20_r10.last_row` 12. The smooth placement runs to row `ff_smooth0.0_k0_R20_r10.last_row` 20, with residual `ff_smooth0.0_k0_R20_r10.rows.16.resid_over_sqrt` -0.05758872631021816 at row `16` and `ff_smooth0.0_k0_R20_r10.rows.20.resid_over_sqrt` -0.024136964511477288 at row `20`. The control reads `ff_real0.0_k0_R20_r20.rows.16.resid_over_sqrt` -0.03805747631021816 and `ff_real0.0_k0_R20_r20.rows.20.resid_over_sqrt` -0.04757446451147729 at the same rows.

Finer than the square root every one of the three placements breaks. At `k = 1` the top placement stops at row `ff_top0.0_k1_R20_r10.last_row` 11, the bottom at row `ff_bottom0.0_k1_R20_r10.last_row` 12 and the smooth at row `ff_smooth0.0_k1_R20_r10.last_row` 12. At `k = 2` and `k = 3` all six stop at row `ff_smooth0.0_k3_R20_r10.last_row` 11.

The nudge moves the real prime `ff_nudge0.5_k0_R20_r10.moved[0]` 1051.0 to `ff_nudge0.5_k0_R20_r10.moved[1]` 1053.5. That one move changes forced counts from row `ff_nudge0.5_k0_R20_r10.mismatch_rows[0]` 13 at `k = 0` and from row `ff_nudge0.5_k1_R20_r10.mismatch_rows[0]` 15 at `k = 1`. Every nudge survives to row `ff_nudge0.5_k1_R20_r10.last_row` 20, with residual `ff_nudge0.5_k0_R20_r10.resid_over_sqrt_last` -0.04 at `k = 0` and `ff_nudge0.99_k0_R20_r10.resid_over_sqrt_last` -0.05 for the largest move. These residuals are the control's.

The drift at `k = 0` survives a share of `0.02` to row `ff_drift0.02_k0_R20_r10.last_row` 20, residual `ff_drift0.02_k0_R20_r10.resid_over_sqrt_last` -0.01. A share of `±0.1` breaks after row `ff_drift0.1_k0_R20_r10.last_row` 16 and `±0.5` after row `ff_drift0.5_k0_R20_r10.last_row` 12. At `k = 1` every drift stops at row `ff_drift0.02_k1_R20_r10.last_row` 12.

**What it does not reach.** The placements are structured adversaries: two ends, a smooth spread, one move, one uniform drift. No search for the strongest survivor ran. The rows stop at `2^20`, and the real primes fill the rows below `2^10`. A system that breaks the bound only past row `20` is not ruled out. `arXiv 2309.01567` (Broucke, Debruyne, Révész), Theorem 1.1, shows that integer counts accurate to square-root size allow prime counts past it. This run tests exactness, the case that theorem leaves open; it proves nothing about it.

**Decision.** In every run, exact counts at the square-root spacing or finer either break the fake system within a few rows or leave it at square-root size. No run found a survivor past square-root size. The next step is a search for the strongest survivor at `k = 0`, and then a proof that exactness at that spacing forces square-root size. The verdict line is Julian's.
