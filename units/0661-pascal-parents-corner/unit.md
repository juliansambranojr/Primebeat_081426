---
id: 0661
date: 2026-11-29
type: measurement
title: "Pascal's rule settles only the corner cells whose two parents share a sign, and holds for any rows, so alone it cannot exclude a zero"
refs: [lean_stage3/Stage3/TablePort/Construction.lean::tableFrom]
supersedes: []
follows: 0660
context: Julian asked whether every corner being Pascal gives an argument that a cell never deviates from its neighbours and carries out to infinity; this unit logs the scratch run that answered it; the corner is the region block B13 of `lean_stage3/design/table_side.md` leaves open; exploratory, no prereg, no verdict
sealed: false
---

**Question.** Each cell is its left neighbour plus the cell one depth below, `T(r, d) = T(r − 1, d) + T(r, d + 1)`. Where those two parents share a sign the cell cannot be nothing. How much of the corner `d < r < 6d + 74` does that settle, and can the rule by itself exclude a zero?

**What ran.** `run/parents.py`, through `run/run.sh` and `lab run`. EXPLORATORY: no prereg, no decision rule, no verdict. The rows are `run/pi_2pow.txt`, the list of unit 0643, read to row `parents.rows_to` 92. Cells are backward differences of `N(m) = π(2^m) − π(2^(m−1))`, as `tableFrom` builds them. A corner cell is on the edge when one of its parents falls outside `1 ≤ d < r`.

**Any rows obey the rule.** With the squares as rows, read to row `parents.squares_rows_to` 29, the cells from depth three on that are not nothing number `parents.squares_nonzero_from_depth3` 0. The rule is the table's definition and holds for every row sequence, so it cannot by itself rule a zero out. A fact about the prime rows has to enter.

**The four zeros.** At each zero the two parents are equal in size and opposite in sign: (`2`,`1`) has `parents.zero_parents.2_1.left` 1 and `parents.zero_parents.2_1.below` -1, (`4`,`1`) has `parents.zero_parents.4_1.left` 1 and `parents.zero_parents.4_1.below` -1, (`8`,`3`) has `parents.zero_parents.8_3.left` 5 and `parents.zero_parents.8_3.below` -5, and (`20`,`6`) has `parents.zero_parents.20_6.left` 343 and `parents.zero_parents.20_6.below` -343.

**The corner.** Of `parents.corner_cells` 4165 corner cells to row `parents.rows_to` 92, `parents.corner_same_sign` 1294 have parents of one sign and are settled by the rule, `parents.corner_differ` 2780 have parents of opposite sign or a parent that is nothing, and `parents.corner_edge` 91 sit on the edge. The unsettled cells grow with depth: `parents.differ_by_depth.1` 4 at depth one, `parents.differ_by_depth.6` 13 at six, `parents.differ_by_depth.10` 22 at ten, `parents.differ_by_depth.15` 33 at fifteen, at most `parents.differ_max_per_depth` 59 at one depth.

**What it shows.** The rule settles about a third of the corner read. The rest is where the signs swing, so most corner cells differ in sign from a neighbour. The rule also runs one way: each depth is the running sum of the depth below it, so positivity spreads to later rows and shallower depths, and it needs the deeper depth first, of which there is no last one. The rule would carry a fact about the prime rows outward, such as a depth whose cells stay positive past some row; none is in hand. Exploratory; no outcome marked.
