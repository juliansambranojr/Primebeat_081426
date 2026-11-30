---
id: 0674
date: 2026-11-30
type: decision
title: "The Gelfond-Schnirelman inequality in m variables: with degree n in each variable the exact shortest vector is a product at every size measured, so the copies give the one-variable share of psi and nothing more; in total degree the denominator is a sum of psi at many scales"
refs: [none]
supersedes: []
follows: 0673
context: Julian countered the claim that the Gelfond-Schnirelman route was dead ("What's right about it"); the literature leaves the many-variable case open (Borwein-Pritsker 2009, Pritsker 2005 Problem 1.4); the denominator and the exact shortest vectors were computed; Julian, "You named holes and just left them"; a decision with a run
sealed: false
---

**Question.** Can the Gelfond-Schnirelman inequality in `m` variables give block B7.3 its copies, `m` copies of `ψ` at one scale against one exact lattice size, and push the share of `ψ` toward one?

**What ran.** Three scripts, through `run/run.sh` and `lab run`; the first two were run in scratch and reproduced here, equal except for timings. `run/gs_exact.py` takes the integer Gram matrix `A = D·H^(⊗m)`, `H` the Hilbert matrix of size `n + 1` and `D = lcm(1..2n+1)^m`, reduces it by LLL and finds its least value by exact enumeration (fpylll under Sage). The least value `λ₁` is an integer, and the least `∫P²` over nonzero integer `P` is `λ₁/D`. `run/denom.py` computes the exact denominator for total degree. `run/literature.py` records the constants cited below, with their sources.

**The inequality.** With degree at most `n` in each variable, the denominator is exactly `lcm(1..2n+1)^m`, so `m·ψ(2n+1) ≥ −log ∫P²`: `gs_exact.m2_n6.log_D_over_m` 12.794859 equals `gs_exact.m2_n6.psi_2n_plus_1` 12.794859.

**The copies gain nothing.** At every size measured the least value is the `m`-th power of the one-variable value: `gs_exact.m2_n6.lambda1` 144 against `gs_exact.m1_n6.lambda1` 12, `gs_exact.m3_n3.lambda1` 8 against `gs_exact.m1_n3.lambda1` 2, and `gs_exact.m4_n2.lambda1` 16 against `gs_exact.m1_n2.lambda1` 2. So the share per variable equals the one-variable share: `gs_exact.m2_n6.share_of_psi` 0.805789 and `gs_exact.m1_n6.share_of_psi` 0.805789. The search is exact, so the result carries no LLL error.

**Why, read from the literature.** Kitaoka's theorem on tensor products of lattices: when one lattice has rank below `literature.kitaoka_rank_bound` 43, every minimal vector of the product is a pure tensor, and its minimum is the product of the minima (as cited by Coulangeon; not read in Kitaoka's book). The lattice here is the `m`-th tensor power of the one-variable lattice, of rank `n + 1`. So up to `n` = `literature.largest_n_covered` 41 the copies give a product polynomial at every `m`. One variable is capped: Pritsker states `literature.tZ01_lower` 0.4213 below the integer Chebyshev constant of `[0, 1]`, so the share stays below about `literature.share_cap_one_variable` 0.8644.

**Total degree.** Borwein and Pritsker (Proposition 1.3) bound the cube's constant in total degree above by the one-variable constant, so more variables can lower it. Its denominator is a sum of `ψ` at many scales: at eight variables `denom.m8_N40.log_D_total_degree` 203.0265, against `denom.m8_N40.sum_psi_scales` 225.9893 for the sum of `ψ((2N+m)/j)` over `j ≤ m`, and `denom.m8_N40.m_psi_2N_plus_1` 644.505 for `m` copies at one scale. A bound on such a sum reaches one scale only through the others, the lost factor of `runs.md` R15.

**Decision.** With degree `n` in each variable, the copies stay at the one-variable share up to `n` = `literature.largest_n_covered` 41: a constant fraction of `ψ` is lost, a factor that grows with `n`, so by the repo's rule the design fails there. In total degree the route reads `ψ` at many scales and meets the lost factor of R15. Open: a minimal vector that is not a product, in the tensor powers at larger `n`, of which nothing found shows one; and Pritsker's Problem 1.4, a sequence of weights reaching the full strength of `ψ`. No outcome marked.
