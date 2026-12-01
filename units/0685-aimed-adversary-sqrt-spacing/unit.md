---
id: 0685
date: 2026-12-01
type: decision
title: "The aimed adversary at the square-root spacing: a push aimed at the points x/m is the strongest adversary tried and holds at square-root size through row 22; a hand count gives the exponent 1/(2 - alpha) for windows of width x^alpha, which is one half at exactness at every integer"
refs: [none]
supersedes: []
follows: 0684
context: unit 0682 left open a push that changes direction from window to window; this unit aims every push at one target row, and counts by hand what such a push can move; exploratory, finite rows, greedy repair, no prereg, no verdict
sealed: false
---

**Question.** Held to the real integer count at points `2^⌊r/2⌋` apart inside every row `r`, how far can a push aimed at one target `x = 2^R` move the forced count `π(x)`?

**The push.** For each integer `m` of the system, the point `x/m` lies inside one window of an earlier row. Put that window's primes all above `x/m`. Then every product `m·p` from that window lands above `x`. Fewer composites fall below `x`, and the exact count forces more primes below `x`. Aiming below `x/m` does the reverse. The direction of each push depends on the window and on the target.

**What ran.** `run/aim2.py` through `run/run.sh` and `lab run`: `best.summary.runs` 108 runs, at target rows `14` to `22`, squeeze shares `0.55` to `0.8`, up and down. The real primes fill the rows below `2^10`. A window is aimed only when the part it is squeezed into is at least one minus the share of the window. Every other window, and every row after the target, has the smooth placement. Each run checks two rows past the target. When a later window's forced count is negative, the aimed windows that have a product inside it return to the smooth placement, and the system is rebuilt. `run/best.py` then takes the largest gain per target row. The gain is the forced `π(2^R)` minus the smooth system's.

**Up.** The gain in units of `2^(R/2)` is `best.up.14.gain_over_sqrt` 0.0938 at row `14` (`best.up.14.gain` 12 primes), `best.up.16.gain_over_sqrt` 0.1055 at row `16` (`best.up.16.gain` 27), `best.up.17.gain_over_sqrt` 0.1271 at row `17` (`best.up.17.gain` 46), `best.up.19.gain_over_sqrt` 0.1464 at row `19` (`best.up.19.gain` 106), `best.up.20.gain_over_sqrt` 0.0742 at row `20` (`best.up.20.gain` 76) and `best.up.22.gain_over_sqrt` 0.1001 at row `22` (`best.up.22.gain` 205). Over the nine target rows it lies between `best.summary.up_min` 0.0742 and `best.summary.up_max` 0.1464.

**Down.** The gain is `best.down.15.gain_over_sqrt` -0.1381 at row `15`, `best.down.18.gain_over_sqrt` -0.0703 at row `18`, `best.down.20.gain_over_sqrt` -0.0742 at row `20` and `best.down.22.gain_over_sqrt` -0.0703 at row `22` (`best.down.22.gain` -144 primes). Its size lies between `best.summary.down_min` 0.0442 and `best.summary.down_max` 0.1381.

**The reading.** The aimed push is the strongest adversary tried in the fake-prime units. It reaches about twice the per-window adversary of unit 0682. It holds at square-root size at every target row from `14` to `22`.

**The hand count.** Take windows of width `y^α` at `y`. A window at `y = x/m` holds about `(x/m)^α / log x` primes, and the push moves a share of them across `x/m`. The points `x/m` fall one to a window while `x/m² ≥ (x/m)^α`, that is for `m` up to `M = x^((1−α)/(2−α))`. Summing the windows' counts over `m ≤ M` gives a gain of size `x^α · M^(1−α) / log x`, which is `x^(1/(2−α)) / log x`. At `α = 1/2` the exponent is `2/3`. At `α = 0` the exponent is `1/2`. The spacing `α = 0` is exactness at every integer, which the real table has. This count is by hand; no run and no proof is behind it.

**The hand count against the run.** At `α = 1/2` the hand count gives a gain that grows, in units of `2^(R/2)`, by a factor of `best.summary.pred_growth_14_22` 1.6 from row `14` to row `22`. The measured gains vary by a factor of two from row to row and show a level over the same rows. The run and the hand count disagree on growth across these rows.

**What it does not reach.** The repair returns whole groups of aimed windows to smooth at once, so the search is greedy. The lookahead is two rows. The target rows stop at `22`.

**Decision.** Two things stand. The strongest adversary tried holds at square-root size through row `22`. The hand count names the table's own exactness, at every integer, as the hypothesis that step 4 should use. The next work is at that spacing, on the identity of unit 0683. The verdict line is Julian's.
