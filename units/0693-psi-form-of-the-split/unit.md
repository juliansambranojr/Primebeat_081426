---
id: 0693
date: 2026-12-01
type: run
title: "The psi form of the split: the residual at x is minus the sum over the points x/m less its integral, up to parts of square-root size; a repeat of Candidate 11"
refs: [none]
supersedes: []
follows: 0686
context: asked to prove the one piece left after unit 0686, I rewrote the split in Chebyshev's psi and checked the parts on the real primes; the identity is Chebyshev's, already in the tree as SelfBound.self_bound_resid, and its readout repeats Candidate 11 of B7.3 in table_side.md; exploratory, no prereg, no verdict
sealed: false
---

**Question.** In Chebyshev's `ψ`, with `r(y) = ψ(y) − y`, what does the identity `log(x!) = Σ_{m ≤ M} ψ(x/m) + Σ_{q ≤ Q} Λ(q)·⌊x/q⌋ − M·ψ(Q)` say about `r(x)` on the real primes?

**What ran.** `run/psi_piece.py` through `run/run.sh` and `lab run`, at `x = 2^r` for rows `10` to `26`. It checks the identity in floating point and computes four parts in units of `√x`: `W`, the sum of `r(x/m)` for `m` from `2` to `√x` less the integral of the same function; `Dsmall`, the sawtooth over the prime powers up to `√x`; `K`, `x` times the integral of `r(u)/u²` past `x`; and `r(Q)/2`.

**What it gave.** The identity holds to `psi_piece_R26.summary.exact_identity_error` 0.0 at every row. The relation `r(x) − K = −W + Dsmall + r(Q)/2` holds with an absolute remainder of at most `psi_piece_R26.summary.resid_abs` 11.792. Over the rows, `W` reaches `psi_piece_R26.summary.W` 0.3744 and `r(x)` reaches `psi_piece_R26.summary.r_x` 0.3539; `K` stays within `psi_piece_R26.summary.K` 0.0448, `Dsmall` within `psi_piece_R26.summary.Dsmall` 0.1399 and `r(Q)/2` within `psi_piece_R26.summary.half_r_Q` 0.0145. The terms of `W` add up to `psi_piece_R26.26.sum_abs_terms` 31.5227 at row `26`.

**What it is.** The residual at `x` is minus `W(x)` up to parts of square-root size. That is the residual written again through the same unknowns at other scales, which is the circularity Candidate `11` of B7.3 already records for this identity. By hand, with no run: the relation acts on a term `x^ρ` as multiplication by `ζ(ρ)`, so it passes a term at any zero; that is the filter under Candidate `14`.

What remains: nothing on this line; it repeats the file.
