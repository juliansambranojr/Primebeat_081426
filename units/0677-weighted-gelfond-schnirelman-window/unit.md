---
id: 0677
date: 2026-11-30
type: decision
title: "Weighted Gelfond-Schnirelman with the one weight family x^k, on windows that are not table rows, computed exactly: the loss is a fixed share of the window's primes at every weight, so it grows like the window and not like its square root; past k = 2n + 1 the denominator also carries primes of smaller scales"
refs: [none]
supersedes: []
follows: 0675
context: step 3 of the Gelfond-Schnirelman plan (Pritsker's Problem 1.4, a sequence of weights reaching the full strength of psi) had only been read in unit 0675; Julian, 2026-11-30, "Did you actually compute or you read something?" and "I want real fucking work"; this unit computes one weight family; it is not Problem 1.4, which is about all weight sequences; the PINS entry was written after `lab new`, against the rule; exploratory, no prereg, no verdict
sealed: false
---

**Question.** Does a weight `x^k` make the Gelfond-Schnirelman inequality read the primes of one window `(k, k + 2n + 1]` with a loss that shrinks against them, as Problem 1.4 asks of a sequence of weights?

**What ran.** `run/gs_weighted.py` under Sage, through `run/run.sh` and `lab run`; it was run once before `lab run` and the second output is byte for byte the first. For each `n` and `k` it takes the integer Gram matrix `D·G` with `G_ij = 1/(k + i + j + 1)` and `D = lcm(k + 1, …, k + 2n + 1)`, reduces it by LLL and finds the least value `λ₁` by exact enumeration (fpylll). The least `∫₀¹ x^k P²` over nonzero integer `P` of degree at most `n` is `λ₁/D`, and `λ₁ ≥ 1` is the inequality. `log D` is split by prime into three parts: `W`, the primes of the window; `small`, the primes up to `2n + 1` below the window; `other`, the primes between `2n + 1` and the window. The inequality reads `W ≥ log D − log λ₁ − small − other`, so `log λ₁` is the loss. EXPLORATORY: no prereg, no decision rule, no verdict.

**What it shows.**

The loss is a fixed share of `W`. Unweighted (`k = 0`) the loss over `W` is `gs_weighted.n8_k0.loss_over_W` 0.15225 at `n = 8`, `gs_weighted.n24_k0.loss_over_W` 0.16264 at `n = 24` and `gs_weighted.n40_k0.loss_over_W` 0.14307 at `n = 40`. The best weight at each `n` gives `gs_weighted.best_loss_over_W_per_n.n40` 0.14307 at `n = 40`, the unweighted one (`gs_weighted.best_k_per_n.n40` 0). The smallest share found at any size is `gs_weighted.n12_k3.loss_over_W` 0.08453, at `n = 12`, `k = 3`.

So the loss grows like the window. Against the square root of `W` it is `gs_weighted.unweighted_loss_over_sqrt_W_n4` 0.4954 at `n = 4` and `gs_weighted.unweighted_loss_over_sqrt_W_n40` 1.2841 at `n = 40`. RH strength needs that ratio bounded; it grows with `n`, a lost factor that grows with the parameter.

A larger weight costs more. At `n = 40` the share is `gs_weighted.n40_k40.loss_over_W` 0.20971 at `k = 40`, `gs_weighted.n40_k81.loss_over_W` 0.38827 at `k = 81` and `gs_weighted.n40_k162.loss_over_W` 0.53841 at `k = 162`.

Past `k = 2n + 1` the denominator carries primes of smaller scales. At `n = 20`, `k = 328` the window's primes give `gs_weighted.n20_k328.W` 40.9818 and the primes between `2n + 1` and the window give `gs_weighted.n20_k328.other` 62.8496. A bound on the window through the inequality needs those primes first: the circularity of `runs.md` R15 at a new place.

**What it does not reach.** The windows `(k, k + 2n + 1]` are not the table's dyadic rows `(2^(r−1), 2^r]`, so nothing here is a statement about a row of the table. The weights are one family, `x^k`, on a coarse grid of `k`; Problem 1.4 asks about all weight sequences in the limit, and this unit settles neither.

**Decision.** By the rule on lost factors in `CLAUDE.md`: the loss grows with `n` against the square root of the window's primes, so the weight family `x^k` fails at the size the table needs, and the route is stopped for this family. Other weight families stay untested. The verdict line is Julian's.
