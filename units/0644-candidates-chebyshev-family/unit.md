---
id: 0644
date: 2026-11-29
type: decision
title: "Searched for B7.3's second evaluation: the tree's candidates are Chebyshev's identity and its kin, and each stops where the scales must cancel together"
refs: [lean_stage3/Stage3/SelfBound.lean::self_bound_resid, lean_stage3/Stage3/Doubling.lean::alt_resid_small, lean_stage3/Stage3/Compression.lean::compression, lean_stage3/Stage3/HalfSieve.lean::spiralLink_iff_wobble, lean_stage3/Stage3/SieveResidual.lean::net_wobble_rows, lean/MeisselLehmer.lean::meissel_lehmer]
supersedes: []
follows: 0643
context: block B7.3 of `lean_stage3/design/table_side.md` needs a second evaluation of a row's residual; Julian gave four ideas that were in the tree already and asked for the tree to be searched for the rest; this unit records what the search found and the decision it led to
sealed: false
---

**Question.** Which facts in the tree could be block B7.3's second evaluation: a fact that holds because the rows count primes, that computes a quantity holding a row's residual a second way, ideally about `2^(r/2)` times, with an error that does not grow with the count?

**What was done.** Three read-only searches, one over the units, one over the Lean modules and one over the notes and design documents. Each was given the shape above and the fourteen ideas already sized in `table_side.md` (ten candidates and Julian's four), and asked for new candidates with each statement quoted from its file. The key statement of each candidate kept here was opened in this session.

**Family one: Chebyshev's identity.** `log N! = ∑ Λ(d)·⌊N/d⌋`, in three proved forms with no `sorry`.
`SelfBound.self_bound_resid` (`lean_stage3/Stage3/SelfBound.lean:97`, unit 0486) sums the residuals of the staircase at every scale `N/k` and equals `log N! − N·H_N`, with no prime on that side. At `N = 2^R` a prime in row `r` carries the weight `⌊N/p⌋`, near `2^(R−r)`. This is Julian's posit of unit 0486, that the table is bounded by itself.
`Doubling.alt_resid_small` (`lean_stage3/Stage3/Doubling.lean:209`, unit 0506) takes the same residuals with alternating signs and bounds their sum by a logarithm of `N`.
Julian's mirror fold about the square root (unit 0587 to unit 0589) holds one copy of the count's residual for each scale `N/m` with `m` up to the square root.

**Family two: exact recursions between scales on the prime count.** `SieveResidual.net_wobble_rows` and `HalfSieve.resid_step` tie row `2m`'s residual to row `m`'s through the sieve's wobble, and `HalfSieve.spiralLink_iff_wobble` (`lean_stage3/Stage3/HalfSieve.lean:330`) proves the wobble at square-root size equivalent to the spiral link. `Compression.compression` (`lean_stage3/Stage3/Compression.lean:59`, unit 0491 and unit 0492) and `MeisselLehmer.meissel_lehmer` tie the count at a bound to the counts at the bound over many primes.

**Family three: independent of the rows, and carrying no size.** The parity route (unit 0626) computes each row modulo two from a divisor sum. The half-regimes (unit 0497), the joint grid of the powers of two and three, and the baker's fold of block J7 of `lean_stage3/design/closedloop.md` give second tables or recursions on the roundings.

**Set aside.** Statements that hold for every input sequence and so carry no prime count: the stencil and wings identities, the share and band identities of unit 0437, unit 0488 and unit 0498, the telescoping of unit 0629, Abel summation in unit 0427, and Lucas's congruence of unit 0600 and unit 0617.

**The decision.** Every candidate in families one and two holds the residuals of many scales at once, and its second side is exact with a small error. Each stops at the same step: one scale's residual comes out only if the other scales' residuals are bounded together, since bounded one at a time they add up to a factor that grows. Unit 0506 states it in its own closing lines, unit 0589 in its last, and unit 0492 measured the cancellation it would need. So B7.3's open object is a proof that the scales cancel together. `lean_stage3/design/target_transfer.md:75` already lists a transfer native to the table as Julian's how, open. The next measurement is the self-bound identity split at row `r`'s band, unit 0645.
