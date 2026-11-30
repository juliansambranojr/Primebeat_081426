---
id: 0670
date: 2026-11-30
type: measurement
title: "The far terms of the odd copies from the zeta zeros: per copy they are minus the copies times A(r), a wave weighted by 1/(ρ(1−ρ)), plus half the row's wave; with every term a row the constant is gone and that growth stays"
refs: [lean_stage3/Stage3/SelfBound.lean::self_bound_resid]
supersedes: []
follows: 0669
context: Unit 0669 left a lean at row ten that log 2π did not explain; Julian said go; a formula from the zeta zeros was tested against the far terms at rows eight to seventeen; Julian then asked whether the lean came from looking back, counting from the start; the identity was rewritten so every term is a row and run again; two runs; exploratory, with no prereg and no verdict
sealed: false
---

**Question.** Is the far terms' signed sum per copy in unit 0668 and unit 0669 set by the zeta zeros, and what is left of it when Chebyshev's identity is written in rows?

**What ran.** Two scripts, through `run/run.sh` and `lab run`, each first run in scratch and reproduced here byte for byte. Both compute `ψ` exactly to `2^24` and read the first hundred thousand zeros from `imported/twin_count/zeros1.txt`. Each takes the far terms (`k < t`) of Chebyshev's identity `SelfBound.self_bound_resid` at `N = t·2^r` for odd `t` up to `T`.

`run/far_from_zeros.py` uses whole counts with `log 2π` in the smooth part, as in unit 0669. Each far error is about `−Σ y^ρ/ρ`, so their sum is `−Σ 2^(rρ) W(ρ)/ρ` with `W(ρ) = Σ_t t^ρ Σ_(k<t) k^(−ρ)`. At a zero `ζ(ρ) = 0`, so `W(ρ)` is close to `λ²/(1−ρ) − λ/2` for `λ` copies. Per copy, in units of `2^(r/2)`, the sum is then `−λ·A(r) + B(r)/2`, where `A(r)` sums the zeros' waves `2^(irγ)` with weights `1/(ρ(1−ρ))` and `B(r)` with weights `1/ρ`. The script reports the measured sum, the sum from `W` over the first two thousand zeros, and the formula.

`run/identity_in_rows.py` takes the difference of the identity at `N` and `N/2`. Every term is then a row, `ψ(y) − ψ(y/2)`, with smooth part `y/2` and no constant. The weights pick up the factor `1 − 2^(−ρ)`. EXPLORATORY: no prereg, no decision rule, no verdict.

**The zeros set the far terms.** With whole counts and `λ` = `far_from_zeros.10.127.copies` 64 copies, row ten reads `far_from_zeros.10.127.measured` 0.785 against `far_from_zeros.10.127.zeros_exact_W_2000` 0.746 from the zeros and `far_from_zeros.10.127.approx_lamA_B` 0.767 from the formula, with `far_from_zeros.10.A` -0.0126. Row nine reads `far_from_zeros.9.127.measured` -0.915 against `far_from_zeros.9.127.approx_lamA_B` -0.952, row fifteen `far_from_zeros.15.127.measured` 0.913 against `far_from_zeros.15.127.approx_lamA_B` 0.997, row sixteen `far_from_zeros.16.127.measured` -0.692 against `far_from_zeros.16.127.approx_lamA_B` -0.672. Row twelve was flat in unit 0669 because `far_from_zeros.12.A` 0.0002 is near zero there.

**In rows, the constant is gone.** Nothing is added to the smooth part. The far errors' mean over their own scale changes sign from row to row: `identity_in_rows.10.127.mean_own_scale` 0.0234 at row ten, `identity_in_rows.12.127.mean_own_scale` -0.0005 at row twelve, `identity_in_rows.16.127.mean_own_scale` -0.0226 at row sixteen. The steady lean of unit 0668 came from counting from the start, and a row is a difference in which `log 2π` cancels.

**In rows, the growth stays.** Row ten's signed sum per copy is `identity_in_rows.10.15.measured` 0.347, `identity_in_rows.10.63.measured` 0.726 and `identity_in_rows.10.127.measured` 1.432 at eight, thirty-two and sixty-four copies, against `identity_in_rows.10.127.approx_lamA_B` 1.44 from the formula, with `identity_in_rows.10.A_D` -0.0221. Row sixteen reads `identity_in_rows.16.15.measured` -0.08, `identity_in_rows.16.63.measured` -0.596 and `identity_in_rows.16.127.measured` -1.338, with `identity_in_rows.16.A_D` 0.0227. Row twelve stays small, `identity_in_rows.12.127.measured` -0.107, with `identity_in_rows.12.A_D` -0.0003. The absolute sum per copy still grows, `identity_in_rows.12.15.abs_per_copy` 2.007, `identity_in_rows.12.63.abs_per_copy` 12.883 and `identity_in_rows.12.127.abs_per_copy` 27.262 at row twelve.

**What it shows.** The weight `1/(ρ(1−ρ))` has two parts. `1/ρ` is the count from the start, the look back. `1/(1−ρ)` comes from the far copies at scales above the row, the look forward. In the table's own terms the look back leaves no lean, and what grows with the copies is the forward wave `A(r)`. The copies move puts a bound on `A(r)` in place of a bound on the row. Exploratory; no outcome marked.
