---
id: 0658
date: 2026-11-29
type: measurement
title: "The composite cell carries the whole power of two at each of the four zeros, and depth 6 has no zero in rows 1 to 6"
refs: [lean/Census25.lean::only_four_zeros_le25, lean/DeepZeroBand.lean::composite_cell_20_6]
supersedes: []
follows: 0657
context: after B12b (unit 0657) Julian asked whether its theorem proves (20,6) the only zero, and then whether the table was being read with the composite table as the counterweight; this unit logs the two checks run in that exchange; unit 0643 holds the same identity over the whole table to row 92, with its frontier; exploratory, no prereg, no verdict
sealed: false
---

**Question.** At the four zeros of the π table, what does the composite table hold, and does depth `6` have a zero in the rows below `7` that `TableDepthSix.only_zero_20` leaves out?

**What ran.** `run/counter.py`, through `run/run.sh` and `lab run`. EXPLORATORY: no prereg, no decision rule, no verdict. The rows are `run/pi_2pow.txt`, the list of unit 0643. The prime row is `N(m) = π(2^m) − π(2^(m−1))` for `m ≥ 1` and nothing below; the composite row is `M(m) = 2^(m−1) − N(m)` (`CONTEXT.md`, the pair identity). Cells are backward differences, as `Construction.tableFrom`.

**The counterweight.** At each zero the prime cell is nothing and the composite cell is the whole power of two `2^(r−1−d)`: at (`2`,`1`) `counter.cells.2_1.composite` 1, at (`4`,`1`) `counter.cells.4_1.composite` 4, at (`8`,`3`) `counter.cells.8_3.composite` 16 and at (`20`,`6`) `counter.cells.20_6.composite` 8192. Beside the deep zero, at (`21`,`6`), the prime cell is `counter.cells.21_6.prime` 1713 and the composite `counter.cells.21_6.composite` 14671, adding to `counter.cells.21_6.power` 16384. At (`30`,`10`) the prime cell is `counter.cells.30_10.prime` -23303 and the composite `counter.cells.30_10.composite` 547591, more than its power `counter.cells.30_10.power` 524288. The two cells add to the power at all six (`counter.cells.30_10.identity` true and the same at each).

**The start rows at depth six.** The depth-`6` cells of rows `1` to `9` are `counter.depth6_start_rows.1` 1, `counter.depth6_start_rows.2` -5, `counter.depth6_start_rows.3` 11, `counter.depth6_start_rows.4` -15, `counter.depth6_start_rows.5` 18, `counter.depth6_start_rows.6` -24, `counter.depth6_start_rows.7` 31, `counter.depth6_start_rows.8` -31 and `counter.depth6_start_rows.9` 25. None of rows `1` to `6` is zero (`counter.depth6_rows_1_6_nonzero` true). Rows `0` and below are `counter.depth6_start_rows.0` 0, because the table has no rows there.

**What it shows.** A zero of the prime table is a cell where the composite table carries the whole power of two and the primes carry nothing. The identity holds at every cell by counting, so it says where a zero is and does not say whether one occurs. At depth `6` the theorem's bound `7 ≤ r` leaves out no zero in rows `1` to `6`. Exploratory; no outcome marked.
