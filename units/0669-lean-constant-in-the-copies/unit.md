---
id: 0669
date: 2026-11-29
type: measurement
title: "The lean's source: with log 2π in the smooth part, the far terms of the odd copies stop adding up at row twelve, row ten overshoots, and the sum of their sizes still grows with the copies"
refs: [lean_stage3/Stage3/SelfBound.lean::self_bound_resid]
supersedes: []
follows: 0668
context: Unit 0668 found the far terms of the odd copies flat against their own scale with a steady lean of about minus two hundredths; Julian said go to the lean's source; the constant term of the explicit formula for ψ was put into the smooth part and the far terms re-measured; one run; exploratory, with no prereg and no verdict
sealed: false
---

**Question.** Is the steady lean of the far terms in unit 0668 the constant `log 2π` of the explicit formula for `ψ`, and do the far terms stop adding up per copy once it sits in the smooth part?

**What ran.** One script, `run/lean_source.py`, through `run/run.sh` and `lab run`, first run in scratch and reproduced here byte for byte. It computes `ψ` exactly to `2^24`, takes the far terms of Chebyshev's identity `SelfBound.self_bound_resid` at `N = t·2^r` for odd `t` up to `T` (the scales above `2^r`, `k < t`), and measures each error twice: against the smooth part `y`, and against `y − log 2π`. EXPLORATORY: no prereg, no decision rule, no verdict.

**Row twelve.** Each far error over the square root of its scale has a mean of `lean_source.12.127.mean_own_scale_before` -0.0188 before and `lean_source.12.127.mean_own_scale_after` 0.0004 after, over `lean_source.12.127.copies` 64 copies. The far terms' signed sum per copy, in units of `2^(r/2)`, goes from `lean_source.12.15.far_per_copy_before` -0.209 to `lean_source.12.15.far_per_copy_after` -0.008 at eight copies, from `lean_source.12.63.far_per_copy_before` -0.955 to `lean_source.12.63.far_per_copy_after` -0.065 at thirty-two, and from `lean_source.12.127.far_per_copy_before` -1.866 to `lean_source.12.127.far_per_copy_after` -0.057 at sixty-four. Row twelve's own residual is about a sixth of `2^(r/2)` (unit 0668). The lean is the constant, and with it in the smooth part the far terms per copy stop growing at this row.

**Row ten.** The constant overshoots. The mean after is `lean_source.10.127.mean_own_scale_after` 0.0144, and the signed sum per copy grows to `lean_source.10.127.far_per_copy_after` 0.785 at sixty-four copies. Something besides the constant leans at row ten.

**The sizes.** The far terms' absolute sum per copy at row twelve is `lean_source.12.15.far_abs_per_copy_after` 1.449, `lean_source.12.63.far_abs_per_copy_after` 8.886 and `lean_source.12.127.far_abs_per_copy_after` 18.931. They grow with the copies. The signed sum is flat only because the terms cancel, so a bound taken term by term loses that growth, as the sieve parts did in unit 0665.

**What it shows.** The lean of unit 0668 is `log 2π` at row twelve. Row ten keeps a lean the constant does not explain. The next measurements are that leftover at row ten and an exact evaluation of the far terms' signed sum. Exploratory; no outcome marked.
