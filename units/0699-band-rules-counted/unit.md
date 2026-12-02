---
id: 0699
date: 2026-12-01
type: run
title: "Three rules for the points of a run, counted against the zeros of the band: the sine-sum rule and the extrema fall short; the extrema plus the two ends give a full run in bands 1 to 8"
refs: [none]
supersedes: []
follows: 0694
context: a full run in band M is one more point than the band has zeros, with the sign of zTrunc M changing from each point to the next; three rules for the points had been used in Lean with no count; this run counts each in bands 1 to 8; exploratory, eight bands, a grid, no prereg, no verdict; aligned.py reads the bare sine sum in bands 1 to 8, of which 6 to 8 are listed as blind in the draft prereg sediment_bands_v1 and were already seen
sealed: false
---

**Question.** In bands `1` to `8`, how many points does each rule give against the zeros of zeta in the band, and does the sign of `zTrunc M` change from each point to the next?

**What ran.** `run/aligned.py`, `run/ends.py` and `run/ends_nomask.py` through `run/run.sh` and `lab run`. The zeros of zeta come from `mpmath`. The points are found on a grid of step `0.0005`.

**The sine-sum rule.** Its points number `aligned_M8.3.ruleA_points` 14 in band `3`, where a full run needs `aligned_M8.3.full_run_needs` 18; `aligned_M8.5.ruleA_points` 27 against `aligned_M8.5.full_run_needs` 39 in band `5`; and `aligned_M8.8.ruleA_points` 53 against `aligned_M8.8.full_run_needs` 74 in band `8`. The least size of `zTrunc` at its points in band `3` is `aligned_M8.3.ruleA_min_abs_zTrunc` 0.01076. The rule fails the count.

**The extrema alone.** They number `aligned_M8.5.ruleB_extrema` 37 in band `5` and `aligned_M8.8.ruleB_extrema` 73 in band `8`, short of a full run by two and by one.

**The extrema plus the two ends.** In band `1` the rule gives `ends_nomask_M8.1.points` 5 points and `ends_nomask_M8.1.sign_changes` 3 sign changes, against `ends_nomask_M8.1.zeros_zeta` 3 zeros. In band `5`: `ends_nomask_M8.5.points` 39 points, `ends_nomask_M8.5.sign_changes` 38 changes, `ends_nomask_M8.5.zeros_zeta` 38 zeros. In band `8`: `ends_nomask_M8.8.points` 75 points, `ends_nomask_M8.8.sign_changes` 73 changes, `ends_nomask_M8.8.zeros_zeta` 73 zeros. The sign changes equal the zeros in every one of the eight bands, which is what a full run needs. At the ends of band `1`, `zTrunc` reads `ends_nomask_M8.1.zTrunc_at_bandLo` -0.92641 and `ends_nomask_M8.1.zTrunc_at_bandHi` 0.15859.

**A mistake, kept.** `ends.py` masks the heights near the two points where `c0` is `0/0`. The mask removed one extremum in band `8`, and that run reads `ends_M8.8.sign_changes` 71 changes over `ends_M8.8.points` 74 points there. `ends_nomask.py` is the same script with the mask off.

**What it does not reach.** Eight bands, a grid, and zeros with no certified error. Nothing here is a bound.

What remains: the size of `zTrunc M` at the rule's points for every `M`: unit 0691's `hgoal` at the extrema and unit 0698's goal at the ends.
