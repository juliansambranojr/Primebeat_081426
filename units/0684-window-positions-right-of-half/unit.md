---
id: 0684
date: 2026-12-01
type: motivation
title: "The place of a prime inside a square-root window does not change the zeros right of the half line; the window counts carry them"
refs: [none]
supersedes: []
follows: 0682
context: units 0678 to 0682 held fake prime systems to exact integer counts at points spaced about the square root of x apart; this unit gives the reason that spacing is the natural one, by a hand derivation; no run, no Lean, no prereg, no verdict
sealed: false
---

**Question.** Two systems of fake primes have the same number of primes in every window, and the windows at `x` have width `√x`. Do their zeta functions have the same zeros right of the line `Re s = 1/2`?

**The derivation, by hand.** Write `σ` for the real part of `s`. Move one prime from `p` to `p'` inside its window, so `|p − p'| ≤ √p`. The derivative of `t^(−s)` in `t` has size `|s|·t^(−σ−1)`. So the term changes by at most `|s|·√p·p^(−σ−1)`, which is `|s|·p^(−σ−1/2)`, up to a constant from the window's two ends.

Sum that over the primes. The primes up to `x` number at most the integers up to `x`, so the sum of `p^(−σ−1/2)` converges for `σ > 1/2`. The convergence is uniform on compact sets there. The terms from prime powers `p^(−ks)/k` with `k ≥ 2` change by less and converge in the same region.

So the two sums `Σ_p Σ_k p^(−ks)/k` differ by a function that is analytic on `σ > 1/2`. Those sums are the logarithms of the two zeta functions. The quotient of the two zeta functions is then the exponential of an analytic function, and an exponential has no zero. Wherever both zeta functions continue into `σ > 1/2`, they vanish at the same points with the same orders.

**What it gives.** Right of the line `1/2`, the zeros depend on the window counts only. The place of each prime inside its window carries no zero there. A window wider than `√x`, of width `x^α` with `α > 1/2`, gives convergence only for `σ > α`, so the square root is the widest window with this property.

**What it gives the fake-prime runs.** In the fake-prime units each window's count is forced: the window's length minus the composites inside it. The composites are products `m·p`, and where they land depends on the place of `p` inside its window. So exactness turns places into later counts. By the derivation, that feedback is the only way a placement can reach the zeros right of `1/2`.

**What is and is not here.** The derivation is by hand. It has no Lean and no run behind it. It compares two systems with the same window counts. It says nothing about which window counts a system held to exact integer counts can have.

What the next slice needs: the forced counts themselves, written as an identity between the counts. Unit 0683 does that for the real integers.
