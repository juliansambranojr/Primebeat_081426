---
id: 0673
date: 2026-11-30
type: measurement
title: "Signed weights on the odd copies: with sum c_t t = 0 the forward wave leaves the signed sum of the far terms, and their absolute sum per copy still grows with the copies"
refs: [lean_stage3/Stage3/WobbleCount.lean::invisible_iff]
supersedes: []
follows: 0672
context: Unit 0670 found the far terms of copy t carry the forward wave as t/(1−ρ); weights with sum c_t t = 0 remove it from every zero at once; the run was made in scratch on 2026-11-30 and left unlogged; Julian, "You named holes and just left them"; exploratory, with no prereg and no verdict
sealed: false
---

**Question.** If the odd copies of Chebyshev's identity in rows carry signed weights `c_t` with `Σ c_t·t = 0`, do the far terms stay small per copy?

**What ran.** One script, `run/signed_copies.py`, through `run/run.sh` and `lab run`, first run in scratch and reproduced here byte for byte. It computes `ψ` exactly to `2^24` and takes Chebyshev's identity in rows, as in unit 0670, at `N = t·2^r` for odd `t` up to `T`. It uses three weightings: flat, `c_t = 1`; step, `c_t = 1` up to `T/2` and a negative constant above; line, `c_t = 1 − κt`. Step and line have `Σ c_t·t = 0` (`signed_copies.10.127.line.sum_ct_t` 0.0). The far terms are given per effective copy `Σ c_t`, in units of `2^(r/2)`.

**The signed sum.** At row ten with `signed_copies.10.127.flat.eff_copies` 64 copies, the far terms per effective copy read `signed_copies.10.127.flat.far_per_eff_copy` 1.432 flat, `signed_copies.10.127.step.far_per_eff_copy` 0.019 step and `signed_copies.10.127.line.far_per_eff_copy` 0.038 line. The line weights read `signed_copies.10.15.line.far_per_eff_copy` 0.245 and `signed_copies.10.63.line.far_per_eff_copy` 0.073 at the smaller `T`. The weights remove the growth from the signed sum.

**The absolute sum.** With the line weights, the absolute sum per effective copy is `signed_copies.10.15.line.abs_per_eff_copy` 2.477, `signed_copies.10.63.line.abs_per_eff_copy` 16.069 and `signed_copies.10.127.line.abs_per_eff_copy` 34.224. Flat reads `signed_copies.10.15.flat.abs_per_eff_copy` 2.549, `signed_copies.10.63.flat.abs_per_eff_copy` 13.717 and `signed_copies.10.127.flat.abs_per_eff_copy` 29.213. The absolute sum grows with the copies under every weighting.

**What it shows.** The weights cancel the forward wave in the signed sum only. Term by term the far terms grow, as in unit 0669 and unit 0672, so a bound taken term by term loses that growth. The cancellation is `ζ(ρ) = 0` at each zero, and `WobbleCount.invisible_iff` gives that at any real part, so it does not place the zeros. Exploratory; no outcome marked.
