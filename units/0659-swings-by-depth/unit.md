---
id: 0659
date: 2026-11-29
type: measurement
title: "The prime cells swing in sign and then turn positive at every depth, the smooth table does not swing, and the four zeros are touches after the last swing"
refs: [lean/ToInfinity.lean::only_four_zeros_band]
supersedes: []
follows: 0658
context: Julian asked whether a Pascal triangle balances more than once to infinity, and then how the block's power of two holds the primes and composites as one object; this unit logs the sign table and the smooth-table check run in that exchange; unit 0643 holds the frontier at about a third of the row and unit 0609 the zeros near the odd harmonics that carry the deep corner; exploratory, no prereg, no verdict
sealed: false
---

**Question.** Along the rows, at each depth, what sign does the prime cell take, where do the swings end, and does the table of the logarithmic integral, the prime count with the residual taken out, swing too?

**What ran.** `run/swings.py`, through `run/run.sh` and `lab run`. EXPLORATORY: no prereg, no decision rule, no verdict. The rows are `run/pi_2pow.txt`, the list of unit 0643, read to row `swings.rows_to` 36. Cells are backward differences of `N(m) = π(2^m) − π(2^(m−1))`. The smooth row is `L(m) = li(2^m) − li(2^(m−1))` for `m ≥ 2`, so a smooth cell is read only where its rows are all at least two.

**The signs.** From row `d + 1`, the prime cells' signs are `swings.prime_signs.1` "0+0++++++++++++++++++++++++++++++++" at depth one, `swings.prime_signs.3` "-+-+0++++++++++++++++++++++++++++" at three, `swings.prime_signs.6` "+-+-+-++-+-++0++++++++++++++++" at six, `swings.prime_signs.8` "+-+-++-+-+--+-+-++++++++++++" at eight, `swings.prime_signs.10` "+-+--+-+-++-+-+-+-+-++-+++" at ten and `swings.prime_signs.12` "+-++-+-+--+-+-+-+-++-+-+" at twelve. The last negative row is `swings.last_negative_row.3` 6 at depth three, `swings.last_negative_row.6` 17 at six, `swings.last_negative_row.8` 24 at eight, `swings.last_negative_row.10` 33 at ten and `swings.last_negative_row.12` 35 at twelve; depth one has none.

**The zeros are touches.** Each zero sits after its depth's last negative row, with a positive cell on both sides: (`2`,`1`) and (`4`,`1`), (`8`,`3`) and (`20`,`6`) (`swings.zero_neighbours.20_6.before` "+", `swings.zero_neighbours.20_6.after` "+", `swings.zero_neighbours.20_6.after_last_negative` true, and the same at the other three). So each depth's swings end with a sign change between two cells that are not nothing, and the zero comes later, where the cell dips to nothing from above and comes back up.

**The smooth table does not swing.** The smooth cells at depths six, eight, ten and twelve are positive at every row read: `swings.smooth_negative_cells` 0 negative of `swings.smooth_cells` 104. At (`20`,`6`) the smooth cell is `swings.compare.20_6.smooth` 453.432, so the residual there is `swings.compare.20_6.residual` -453.432, minus the smooth cell. At (`30`,`10`) the prime cell is `swings.compare.30_10.prime` -23303 against a smooth `swings.compare.30_10.smooth` 18868.424, a residual of `swings.compare.30_10.residual` -42171.424, larger than the smooth part.

**The first zero's factor.** One backward step multiplies the main term by `swings.factor_main` 0.5 and a zero `ρ = 1/2 + iγ` by the size of `1 − 2^(−ρ)`, at most `swings.factor_worst` 1.7071. The first zero, `γ₁` `swings.gamma1` 14.134725, sits at `γ₁ log 2` mod `2π` of `swings.omega1_mod_2pi` 3.51426, near `π`, with factor `swings.factor_gamma1` 1.6784. Taken alone, setting its term equal to the main term gives a turn at row `swings.turn_estimate_gamma1.6` 17.3 at depth six, `swings.turn_estimate_gamma1.8` 24.3 at eight, `swings.turn_estimate_gamma1.10` 31.3 at ten and `swings.turn_estimate_gamma1.12` 38.3 at twelve, beside the last negative rows above. Unit 0609 found the first zero does not lead the deep corner alone: the zeros near the odd harmonics of `π / log 2` carry it together, and deeper the lead passes to zeros nearer a harmonic.

**What it shows.** At every depth read, the prime cell swings while the residual outweighs the halved main term, and turns positive after. The smooth part never swings, so the swings are the residual. The four zeros are not where the swings end; each is a touch of nothing from the positive side after them. Unit 0643 puts the three deep ones one depth inside their row's frontier. Exploratory; no outcome marked.
