---
id: 0672
date: 2026-11-30
type: measurement
title: "The odd copies on the criterion's twisted count: split into its sixteen characters, each Chebyshev identity holds exactly, and only the principal character's far terms grow with the copies; the other fifteen stay flat near their own row's size, because only the principal character has the pole at s = 1"
refs: [lean_stage3/Stage3/SelfBound.lean::self_bound_resid]
supersedes: []
follows: 0671
context: Unit 0671 read the criterion's input as the forward-and-back sum the odd copies amplify, on Alpoge's twisted count, and named the odd copies on that count as the next measurement; Julian said yes; one run in a small model of the criterion's form; exploratory, with no prereg and no verdict
sealed: false
---

**Question.** On the criterion's twisted count, do the far terms of the odd copies grow with the copies, as they did for the plain prime count in unit 0670?

**What ran.** Two scripts, through `run/run.sh` and `lab run`; the first was run in scratch and reproduced here byte for byte, the second averages its output over the rows. Alpoge's weight `λ(n) = Λ(n)·[n ≡ 1 mod q]·(1 − (n/d))` is `(1/φ(q))·Σ_ψ [Λψ − Λψχ_K]` over the characters `ψ` mod `q`, with `χ_K = (·/d)`. `run/twisted_copies.py` takes a small model of the criterion's form, `q` sixteen and `d` seven, so `d ≡ q/2 − 1` mod `q` and `d ≡ 7` mod eight; the criterion's own `q` is a multiple of `18480`, which leaves too few prime powers below `2^24` in the class to measure. For each of the sixteen characters it computes `ψ_χ` exactly to `2^24` and uses that character's Chebyshev identity, `Σ_k χ(k)ψ_χ(N/k) = Σ_(m≤N) χ(m) log m`, whose right side is free of primes. Written in rows and multiplied by the conjugate of `χ(t)` at `N = t·2^r`, the identity holds row `r` once for each odd copy `t` with `χ(t) ≠ 0`. The script reports the far terms (`k < t`) per copy in units of `2^(r/2)`, at rows ten to seventeen. `run/twisted_summary.py` averages them over those rows. EXPLORATORY: no prereg, no decision rule, no verdict.

**The identities.** Each identity is Chebyshev's identity `SelfBound.self_bound_resid` with every term weighted by the character, `Σ_k χ(k) ψ_χ(N/k) = Σ_(m≤N) χ(m) log m`. Each of the sixteen identities holds exactly at `N = 3·2^10`: the principal character's gap is `twisted_summary.a0b0.identity_gap` 0.0, and every other character's is the same.

**Only the principal character grows.** Averaged over the rows, the principal character's far terms per copy are `twisted_summary.a0b0.far_15` 0.125, `twisted_summary.a0b0.far_63` 0.25 and `twisted_summary.a0b0.far_127` 0.457 at eight, thirty-two and sixty-four copies, against its row's own `twisted_summary.a0b0.row` 0.23. They roughly double each time the copies quadruple, as in unit 0670.

**The other fifteen stay flat.** Character `a0b1` reads `twisted_summary.a0b1.far_15` 1.114, `twisted_summary.a0b1.far_63` 0.898 and `twisted_summary.a0b1.far_127` 0.835, against its row's `twisted_summary.a0b1.row` 1.103. Character `a1b0` reads `twisted_summary.a1b0.far_15` 0.499, `twisted_summary.a1b0.far_63` 0.384 and `twisted_summary.a1b0.far_127` 0.346. The twisted principal character reads `twisted_summary.twisted_a0b0.far_15` 0.767, `twisted_summary.twisted_a0b0.far_63` 0.425 and `twisted_summary.twisted_a0b0.far_127` 0.184. The twisted `a1b2` reads `twisted_summary.twisted_a1b2.far_15` 1.03, `twisted_summary.twisted_a1b2.far_63` 1.126 and `twisted_summary.twisted_a1b2.far_127` 1.08. The rest are in `run/twisted_summary.json`; none grows with the copies.

**The sizes grow for all.** The absolute sums per copy grow with the copies for every character: for the principal one `twisted_summary.a0b0.abs_15` 1.39, `twisted_summary.a0b0.abs_63` 7.02 and `twisted_summary.a0b0.abs_127` 14.63, and for the twisted `a1b2` `twisted_summary.twisted_a1b2.abs_15` 5.56, `twisted_summary.twisted_a1b2.abs_63` 24.63 and `twisted_summary.twisted_a1b2.abs_127` 51.2. The flat characters are flat because their terms cancel.

**What it shows.** The growth with the copies is the pole of `ζ` at `s = 1`. Only the principal character has it; it makes `Σ_(k<t) k^(−ρ)` grow like `t^(1−ρ)/(1−ρ)`, the look forward of unit 0670. A character with no pole has bounded partial sums and no look-forward term. In the criterion's count the copies move leaves one growing piece, the principal character weighted by `1/φ(q)`, which is the plain count's forward wave. In the other fifteen pieces the copies behave as Alpoge's move needs. Exploratory; no outcome marked.
