---
id: 0682
date: 2026-11-30
type: decision
title: "Adversaries under exact integer counts at the square-root spacing: a per-window greedy adversary moves pi(2^r) at most 0.0742 times 2^(r/2) from the real pi in rows 13 to 20, about twice the per-row adversary; the deviation stays at square-root size and shows nothing smaller"
refs: [none]
supersedes: []
follows: 0681
context: unit 0681 showed that structured fakes at the square-root spacing break or stay at square-root size; Julian asked for the strongest adversary and then the per-window adversary; exploratory, finite rows, no prereg, no verdict
sealed: false
---

**Question.** Held to the real integer count `⌊x⌋` at points `2^⌊r/2⌋` apart inside every row `r`, how far can an adversary move `π(2^r)` from the real `π(2^r)` without making a window's forced prime count negative?

**What ran.** Four scripts in `run/` through `run/run.sh` and `lab run`. The real primes fill the rows below `2^10`. `fake_win.py` places each window's forced primes at smooth points, moved a share toward the window's top or bottom, and saves every window's forced count. `winstats.py` compares those counts with the smooth placement. `adversary.py` picks one push per row: the largest share, by bisection, such that the smooth placement in every later row up to `R` has no negative window. `adv_win.py` gives each window its own push. It starts every push at full, finds the primes whose multiples `m·p` land in a negative later window, and halves their pushes until no window is negative. Both adversaries ran up and down to `R` = `16`, `20` and `22`. The deviation is `(π_fake − π_real)/2^(r/2)`. EXPLORATORY: no prereg, no decision rule, no verdict.

**Drift.** A fixed share survives to row `ff_drift0.03_k0_R24_r10.last_row` 24 at `0.03` toward the top and at every share down to `−0.07` toward the bottom. Both end at residual `ff_drift0.03_k0_R24_r10.resid_over_sqrt_last` -0.06 in units of `2^(r/2)`. A share of `0.05` breaks after row `ff_drift0.05_k0_R24_r10.last_row` 18, and `0.07` after row `ff_drift0.07_k0_R24_r10.last_row` 16. No surviving drift moves the row residual.

**Why a drift breaks.** With the share `0.05`, the spread of each window's forced count against the smooth placement doubles every two rows: `win_stats.drift0.05.13.dP_sd` 1.41 at row `13`, `win_stats.drift0.05.15.dP_sd` 2.74, `win_stats.drift0.05.17.dP_sd` 5.57 and `win_stats.drift0.05.19.dP_sd` 11.18 at row `19`. The mean forced count of a window grows more slowly: `win_stats.drift0.05.13.P_mean_smooth` 7.28, `win_stats.drift0.05.15.P_mean_smooth` 12.65, `win_stats.drift0.05.17.P_mean_smooth` 22.29 and `win_stats.drift0.05.19.P_mean_smooth` 39.82. The spread grows with the window's width; the mean grows with the width over `log x`. So a fixed share fails at larger rows: the least count reaches `win_stats.drift0.05.19.P_min` -2 at row `19`.

**Per-row adversary.** In rows with later rows to check, the largest deviation is `adv+_k0_R22_r10.rows.15.dev_over_sqrt` 0.0387 up, at row `15`, and `adv-_k0_R22_r10.rows.13.dev_over_sqrt` -0.0331 down, at row `13`.

**Per-window adversary.** Up, the deviation is `advwin+_k0_R22_r10.rows.14.dev_over_sqrt` 0.0547 at row `14`, `advwin+_k0_R22_r10.rows.18.dev_over_sqrt` 0.0742 at row `18` (`advwin+_k0_R22_r10.rows.18.pi` 23038 against `advwin+_k0_R22_r10.rows.18.pi_real` 23000) and `advwin+_k0_R22_r10.rows.20.dev_over_sqrt` 0.0703 at row `20`. Down, it is `advwin-_k0_R22_r10.rows.14.dev_over_sqrt` -0.0469 at row `14`, `advwin-_k0_R22_r10.rows.17.dev_over_sqrt` -0.047 at row `17` and `advwin-_k0_R22_r10.rows.18.dev_over_sqrt` -0.0488 at row `18`. That is about twice the per-row adversary.

**Lookahead.** A short check overstates the adversary. With rows checked only to `16`, the per-window push reaches `advwin+_k0_R16_r10.rows.13.dev_over_sqrt` 0.1105 at row `13`. With rows checked to `20`, row `20` has nothing after it and reaches `advwin+_k0_R20_r10.rows.20.dev_over_sqrt` 0.0957; checked to `22`, the same row allows 0.0703. Rows `21` and `22` of the longest run have one row or none after them and are not counted.

**What it does not reach.** Both adversaries are greedy; neither searches for the best placement. The rows stop at `2^22` for the adversaries and `2^24` for the drift. Up, the deviation reads `0.055` at rows `14`–`15`, then 0.0742 at row `18` and 0.0703 at row `20`; these rows do not separate a flat deviation from a slowly growing one. A deviation flat in units of `2^(r/2)` grows like `√x`. That is the square-root bound itself, and it shows nothing smaller.

**Decision.** Exact counts at the square-root spacing are the first constraint in units 0678 to 0682 that held every adversary tried at square-root size. The route has not closed and has not shown more than the bound. The next test is the per-window adversary at rows `24` to `26`. If it stays flat in units of `2^(r/2)`, the step after is a proof of why exact counts at this spacing force it. The verdict line is Julian's.
