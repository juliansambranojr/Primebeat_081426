# Assembly: the table's zeros and the zeta function

2026-11-28. Julian asked for the pieces put together, with no new test. Each link below
gives a piece the repo already holds, with its receipt, in the order the chain needs.
Each one is labelled as proved (a Lean theorem), measured (a script run), or reading (an
interpretation nothing proves yet). This is an exploratory assembly, and it carries no verdict.

## The chain

**1. The table lives on the dyadic ladder.** Row r counts the primes in (2^(r−1), 2^r]. A cell
is the d-th backward difference down the rows.
*Proved.* `lean/Capstone.lean` states its theorem on `Construction.tableFrom ToInfinity.trueRow`.

**2. Each row is one of Chebyshev's intervals.** With n = 2^(r−1), the block is Chebyshev's
(n, 2n]. Every prime in it divides (2n choose n), and (2n choose n) is less than 2^(2n). So row 0
has a ceiling: A036378(m) · m < 2^(m+1).
*Measured.* The ceiling holds on all 91 rows (`chebyshev_rows.py`, `chebyshev_rows.out`). The
ratio climbs to 0.717 at row 91. The prime number theorem puts its limit at 1/(2 ln 2) ≈ 0.721.

**3. Differencing on this ladder is the Euler factor at 2.** On the ladder x = 2^r, one
backward difference multiplies the mode x^s by 1 − 2^(−s), the reciprocal Euler factor of ζ at 2.
Depth d multiplies it by (1 − 2^(−s))^(d+1).
*Proved.* `lean/Chain.lean:29` defines `Sym b s = 1 − b^(−s)`, with the docstring "The reciprocal
Euler factor at `b`". The Euler product is `Chain.A2`. See also `papers/Euler-Factor-Chain.md`
§ A1–A4.

**4. Each cell is a sum of zeta-zero waves.** Riemann's explicit formula writes π(x) as a smooth
term minus one wave per nontrivial zero ρ (§ F1). By link 3, at depth d each wave comes out
multiplied by (1 − 2^(−ρ))^(d+1).
*Measured.* At row 20, the zeros alone reproduce the differenced residual: 94% at d = 0, 92% at
d = 3 and 80% at d = 6. That is row 20 at the depth of the zero (20,6), with nothing fitted.
(§ F2, `O34_zeta_residual_model.py`, 200 zero pairs.)

**5. Base 2 is where the first zero's wave is loudest.** On Re(ρ) = 1/2, the weight
|1 − b^(−ρ)|² swings between 1 − b^(−1/2) and 1 + b^(−1/2), depending on cos(γ log b).
*Proved* that both ends are reached (`Chain.C2_floor_attained`, `Chain.C2_ceiling_attained`).
*Measured* for b = 2: the first zero γ₁ sits 2.7% from the ceiling base 1.948, at 98.3% of the
ceiling (§ D5–D6). The smooth term sits at the floor and dies under differencing (§ D2–D3).
Bases 2 and 3 cross into the regime where the waves dominate. Bases 4, 6 and 9 never do (§ D8,
O33).

**6. The zeros are in base 2.** Up to row 92, base 2 has the four zeros. Base 3 has one, at row
2. Bases 4 to 10 have none in their known rows. Every base-4 cell is a Pascal-weighted sum of
base-2 cells (1080 of 1080 cells).
*Measured.* Unit 0649 (multibase-zero-census), on `claude/corner-cloud`.

**7. The container is a power of 2.** Prime plus composite at cell (r,d) is
(b − 1)^(d+1) · b^(r−1−d). In base 2 that is 2^(r−1−d). At (20,6) it is 2^13 = 8192, all of it
composite, because the prime cell is 0.
*Proved.* `lean/PairIdentity.lean:140`, `pair_identity`.

**8. The zero is a fact of position.** Zeroing the counts of 2, 3 and 5 leaves (8,3) and (20,6)
exactly 0. Removing 2, 3 and 5 from the number line destroys both, and (20,6) then reads 70. The
detected zeta frequencies are unchanged under both operations.
*Measured.* § E2–E6 (O30, O31, O32).

**9. RH bounds the waves, and that bound is what rules out other zeros.**
`RouteSharp.weakWindow13_of_RH` (`lean_stage3/Stage3/RouteTight.lean:168`) takes
`RiemannHypothesis` and gives the per-row window `WeakDepths.StmtRoute13`
(`lean/WeakDepths.lean:413`). `Capstone.only_four_zeros_outside_corner26` (`lean/Capstone.lean:50`)
takes that window and the π list on rows 26–92. From those it proves that every zero of the true
table outside the open corner is one of (2,1), (4,1), (8,3) and (20,6).
*Proved*, with the three standard axioms.

**10. RH is now a theorem.** The Lean proof in `leanprover-community/riemann-hypothesis`,
`theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh`, built from
source on this Mac. It uses only `propext`, `Classical.choice` and `Quot.sound`. Its
`RiemannHypothesis` is line for line the statement the weld names.
*Proved*, in a separate kernel run on a different toolchain (v4.37.0-rc1). Unit 0622
(rh-axioms-seen).

**11. Rows 1–25 need nothing.** The four zeros are the only zeros at every depth in rows 1–25,
with no assumption at all.
*Proved.* `Census25.only_four_zeros_le25`, unit 0623 (census-twenty-five).

## The chain in one paragraph

The table is π on the dyadic ladder: Chebyshev's intervals, one row each. Its depth-d cell is
that count with the Euler factor of ζ at 2 divided out d + 1 times. By Riemann's explicit
formula, each cell is a sum of waves, one per zeta zero, each weighted by (1 − 2^(−ρ))^(d+1).
Base 2 puts the first zero's weight near its ceiling, and base 2 is the base whose table carries
the zeros. RH, now a Lean theorem, bounds those waves. That bound, with the π list, proves that
outside the open corner the table's zeros are exactly the four.

## What the record does not yet hold

- **A single kernel.** The RH proof and the capstone are checked on two different Lean
  toolchains. Porting `lean/` across was set aside on 2026-11-27 (`notes/TRACK.md`).
- **The π list on rows 26–92** is an input to the capstone. It is computed, and it matches the
  OEIS b-file of A007053. The kernel proves rows 1–25 only.
- **The open corner** (depth ≥ 17, row ≥ 93, below both lines). No theorem covers it.
  Unit 0640 found no lower bound in reach by size. Unit 0642's edge excess was withdrawn by its
  own correction note, which points to unit 0650 and the locked prereg
  `preregs/edge_excess_frozen_phase_v1_20261128.md`.
- **Why the zeros are those four.** Links 5, 6 and 8 put base 2, the first zero's weight and
  position side by side. A theorem that derives (20,6) from them is the open piece, and Julian
  reads it as the static structure at row 20.
