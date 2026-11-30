---
id: 0663
date: 2026-11-29
type: motivation
title: "Chebyshev's move on the table: the composite split is the sieve, the power of two is the exact size, a zero is the sieve filling the whole power of two, and the open step is weighing the sieve's parts"
refs: [lean_stage3/Stage3/CompositeSplit.lean::composites_no_signs, lean/DeepZeroBand.lean::composite_cell_20_6]
supersedes: []
follows: 0662
context: Julian read Chebyshev's binomial argument, as quoted in a video on the RH proof, onto the table, after the pattern scan of the unit this one follows; the scope of block B13's corner moves from a ceiling on the cells to a squeeze between the sieve and the size; no run, no prereg, no verdict
sealed: false
---

**Question.** What shape does an argument that the `(20,6)` zero is the only one take, if it follows Chebyshev's move?

**What ran.** Nothing. This unit records a change of route, worked out in conversation from files already in the tree.

**Chebyshev's move.** One object, `2m choose m`, and two exact facts about it. Its factorials make every prime between `m` and `2m` divide it, a sieve of its own kind. Its size is at most `2^(2m)`, a ceiling that comes from combinatorics alone. Neither fact bounds the primes by itself; together they do. In the RH proof the move enters through Mathlib's `primorial_lt_four_pow`.

**On the table.** Both facts have a counterpart.
- The sieve is the composite side. Unit 0490 proved in `CompositeSplit.lean` that the composites are counted once each under their least prime, the prime that strikes them out first in the sieve of Eratosthenes, with no signs.
- The size is the pair identity. In every cell the prime count and the composite count add to exactly `2^(r−1−d)`, an equality where Chebyshev has a ceiling.

**A zero in these terms.** The prime cell is nothing exactly when the sieve's composite count fills the whole power of two. At `(20,6)` the composite cell is `2^13` (`composite_cell_20_6`, unit 0658), a single bit with thirteen zeros after it (unit 0662).

**Only one, in these terms.** Past `(20,6)`, the sieve's composite count never lands exactly on its cell's power of two.

**Why a ceiling on the cell does not do it.** Every ceiling sits above nothing, so a ceiling bounds the error. Where the error's ceiling sits under the smooth part, the cell cannot be nothing; that is the band from row `6d + 74` under RH (the first piece of block B13a). In the corner the error outweighs the smooth part, which is what the swings are (unit 0659). There a ceiling on the error alone cannot exclude a zero, and the argument needs Chebyshev's other half: a structural fact the cells inherit through the sieve, squeezed against the exact size.

**The open step.** Unit 0490 left it open: the sieve's parts, one for each prime up to the square root, each carry the residual of a smaller row, and nothing yet weighs those residuals against each other. That weighing is where the ceiling would come from, and in the corner it is where the pattern under the pattern would have to show. The scan of unit 0662 puts the leads before the zero: perfect powers, shared sevens, even rows.
