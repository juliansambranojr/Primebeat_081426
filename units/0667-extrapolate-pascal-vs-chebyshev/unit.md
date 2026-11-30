---
id: 0667
date: 2026-11-29
type: decision
title: "Extrapolating past the data: Pascal's rule ties cells to rows and no row to another, so a bound on far rows reaches no near row through it; the tie across rows is Chebyshev's binomial identity, whose dyadic terms are the table's rows and whose odd terms are the ladder points between them"
refs: [lean_stage3/Stage3/SelfBound.lean::self_bound_resid]
supersedes: []
follows: 0666
context: Julian asked whether the table's differences of differences, a rate of change, can be applied to the rows we see and extrapolated past them, as Chebyshev's bound helps Alpoge's proof; read as Alpoge's step 4 (a crude bound on far rows turned into a sharp bound on a near row) built from the table; sized by structure, with no run
sealed: false
---

**Question.** Can Pascal's rule carry Chebyshev's bound from the rows we cannot see to a sharp bound on a row we need, the way Alpoge's main inequality carries it in the fourth step of the chain?

**What ran.** Nothing. The sizing is structural, from files already in the tree.

**Pascal's rule ties nothing across rows.** Every cell is a fixed signed combination of rows, and the rows are the cells of depth zero, so the table and its rows determine each other. Any list of numbers taken as rows gives a table on which every Pascal relation holds. Changing one row changes the cells that read it and no other row. So a bound on the far rows constrains the far rows and says nothing about a near row through Pascal's rule alone. Unit 0661 found the same at the corner: the rule holds for any rows.

**What ties rows together.** A fact about primes. Chebyshev's is the binomial: `log C(2m, m) = Σ_k [ψ(2m/k) − 2ψ(m/k)]`, from `log n! = Σ_k ψ(n/k)`, whose left side is known from combinatorics alone. In `SelfBound.self_bound_resid` the same identity carries the residuals `ψ(N/k) − N/k` against a prime-free right side. At `N = 2^r` the terms with `k` a power of two are the table's rows under `E − 2`, the shift that sends `2^m` to nothing (block B7.3); the terms with odd `k` sit at the scales `2^r/k` between rows, the ladder points `a·2^m` with `a ∈ [1, 2]`.

**Where it stands.** Unit 0645 sized this identity as the eleventh candidate of block B7.3. The far scales stayed flat, and the band of the near row came out as minus the other scales and nothing more. Here that reads: Chebyshev's tie reaches the near rows through the off-grid scales, and nothing in the identity bounds those scales together.

**Decision.** Pascal's rule is ruled out as the tie across rows; the extrapolation past the data goes through Chebyshev's identity, and the open piece of the fourth step is a bound on its off-grid scales together, the ladder points between the rows, where Alpoge brings in his lattice. No outcome marked.
