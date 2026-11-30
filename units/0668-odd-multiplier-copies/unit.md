---
id: 0668
date: 2026-11-29
type: measurement
title: "Alpoge's move with table parts: Chebyshev's identity at t·2^r repeats row r once for each odd t, the far scales it brings grow per copy with the copies, and against their own scale those far errors are flat with a small steady lean that the count of terms adds up"
refs: [lean_stage3/Stage3/SelfBound.lean::self_bound_resid]
supersedes: []
follows: 0667
context: Julian asked how to use Alpoge's move, copies of one row's error under an exact size, tied to the table, after unit 0667 put the odd parts of Chebyshev's identity as copies of the table at the ladder points; then why errors in a table of rates of change would ever be flat; two runs; exploratory, with no prereg and no verdict
sealed: false
---

**Question.** If Chebyshev's identity is summed over odd multipliers so that one row's error appears many times, do the other terms stay flat per copy, as Alpoge's move needs?

**What ran.** Two scripts, through `run/run.sh` and `lab run`, each first run in scratch and reproduced here byte for byte. Both compute `ψ` exactly to `2^24`. `run/odd_lifts.py` takes Chebyshev's identity, `SelfBound.self_bound_resid`, at `N = t·2^r` for every odd `t` up to `T`. Its `k = t` term is `ψ(2^r) − 2^r`, the residual of row `r`, so the sum over the odd `t` holds that residual once per `t`, and the right side of each identity is free of primes. The script reports the terms at scales above `2^r` (`k < t`), summed and divided by the number of copies, in units of `2^(r/2)`. `run/rate_units.py` takes the same far terms and divides each by the square root of its own scale. EXPLORATORY: no prereg, no decision rule, no verdict.

**The copies.** At row ten the row's own residual is `odd_lifts.10.row_residual_over_h` 0.0333 of `2^(r/2)`. The far terms per copy read `odd_lifts.10.by_T.1.far_over_lam_h` 0.0 with one copy, `odd_lifts.10.by_T.15.far_over_lam_h` -0.212 with `odd_lifts.10.by_T.15.lam` 8, `odd_lifts.10.by_T.63.far_over_lam_h` -1.4 with `odd_lifts.10.by_T.63.lam` 32 and `odd_lifts.10.by_T.127.far_over_lam_h` -2.833 with `odd_lifts.10.by_T.127.lam` 64. They double as the copies double, so the move as built loses a factor that grows with the copies.

**Against their own scale.** Each far error over the square root of its scale has a mean of `rate_units.10.15.mean` -0.024 and an rms of `rate_units.10.15.rms` 0.228 over `rate_units.10.15.terms` 56 terms, and the same `rate_units.10.127.mean` -0.024 and `rate_units.10.127.rms` 0.228 over `rate_units.10.127.terms` 4032 terms, the largest `rate_units.10.127.max_abs` 0.802; at row twelve, `rate_units.12.127.mean` -0.019 and `rate_units.12.127.rms` 0.202. Measured against its own rate, each term is flat.

**Where the growth comes from.** Copy `t` brings `t − 1` far terms, and the steady lean of about minus two hundredths of each term's own scale adds up the same way in every one. Summed, that is about `−0.04·t` per copy in units of `2^(r/2)`, near `−2.6` averaged over sixty-four copies, against the measured value above. The growth is the count of terms times the lean.

**What it shows.** Multiplying by odd numbers repeats a row inside Chebyshev's identity, and the far scales it drags in are flat against their own rate, with a small lean in common. The next measurement is the lean's source, put into the smooth part as the prime-square term was in unit 0665, and the far terms re-measured. Exploratory; no outcome marked.
