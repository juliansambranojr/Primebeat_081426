---
id: 0662
date: 2026-11-29
type: measurement
title: "Patterns already in the table: perfect powers, shared factors and sevens gather in the rows before the (20,6) zero, the window after it is ordinary, and most of the table matches chance"
refs: [lean_stage3/Stage3/TablePort/Construction.lean::tableFrom]
supersedes: []
follows: 0661
context: Julian asked what patterns are already in the table, before and after the zeros, naming Fermat primes, twins and factorials, and said to spawn agents with two or three patterns each; five agents ran; exploratory, with no target, no prereg and no verdict
sealed: false
---

**Question.** Which number patterns sit in the π table to row `summary.rows_to` 92, before and after each of its four zeros, and how do they compare with chance?

**What ran.** Five agents, each with two or three patterns, wrote and ran their own scripts on the π list of unit 0643. Their scripts and outputs are in `run/agents/A` to `run/agents/E`, copied as produced; the factor table of agent B (`factors.json`) is left out for size and is rebuilt by its `factor_cells.py`. Those scripts were not re-run under `lab`. `run/summary.py`, through `run/run.sh` and `lab run`, recomputes the headline numbers from the π list and reads the rest from the agents' outputs. EXPLORATORY: no prereg, no decision rule, no verdict. Each baseline is one random draw or a few shuffles, with no significance test.

**The table.** It has `summary.cells` 4186 cells, and its zeros are (`2`,`1`), (`4`,`1`), (`8`,`3`) and (`20`,`6`).

**Mod p (agent C).** The table mod a prime is the Pascal rule applied to the rows mod that prime. The share of cells divisible by five is `summary.frac_zero_mod.5` 0.1897, by seven `summary.frac_zero_mod.7` 0.1364 and by eleven `summary.frac_zero_mod.11` 0.0848, each a little below one over the prime. Runs of rows with one parity make triangles of even cells at the left edge.

**Perfect powers (agent A).** The prime cells hold `summary.agentA_pp_table` 22 perfect powers against `summary.agentA_pp_expected` 13.51 expected for their sizes. The window of rows fourteen to twenty-six and depths three to nine around (`20`,`6`) has `summary.window_20_6.cells` 90 cells and `summary.window_20_6.perfect_powers` 6 perfect powers: `summary.window_20_6.pp_cells.14_5` 64, `summary.window_20_6.pp_cells.15_4` 25, `summary.window_20_6.pp_cells.17_7` -400, `summary.window_20_6.pp_cells.18_6` 256 and `summary.window_20_6.pp_cells.19_6` 343 in rows before the zero (`summary.window_20_6.pp_before` 5), `summary.window_20_6.pp_cells.20_7` -343 in its row (`summary.window_20_6.pp_row20` 1), and `summary.window_20_6.pp_after` 0 after. Random numbers of the same sizes reach that many with probability `summary.agentA_window_p` 0.0556. The composite cell at the zero is `summary.composite_20_6` 8192, a single bit followed by thirteen zeros.

**Factors (agent B).** Near the zero, neighbouring cells share a factor at a rate of `summary.agentB_gcd_before` 0.5 in the rows before it and `summary.agentB_gcd_after` 0.32 in the rows after; across the whole table the rate matches random. Each shared odd prime covers a whole Pascal triangle of three cells, which the rule forces. At depth six the share of cells divisible by seven is `summary.depth6_share_div7` 0.176. Cells divisible by seven touch each other beside the zero. Two cells stand out alone: (`18`,`1`) is `summary.cell_18_1` 5040, which is seven factorial, and (`19`,`4`) is `summary.cell_19_4` 1140, which is twenty choose three. Agent B's printed factorization of the rows drops repeated factors; the rows are `summary.rows_14_20.14` 872 to `summary.rows_14_20.20` 38635, and agent E factors them correctly.

**Pairs and positions (agent D).** Equal or opposite pairs at offsets the rule does not force number `summary.agentD_nonforced_pairs` 29, almost all of small values, ordinary against shuffles within nearby diagonals. The four zeros share an even row, positive shallower cells in their row, and positive earlier cells on their diagonal.

**Rows (agent E).** The first number of the row is prime at rows `summary.fermat_edge_rows[0]` 1, `summary.fermat_edge_rows[1]` 2, `summary.fermat_edge_rows[2]` 3, `summary.fermat_edge_rows[3]` 5, `summary.fermat_edge_rows[4]` 9 and `summary.fermat_edge_rows[5]` 17. The last number is prime at rows `summary.mersenne_edge_rows[0]` 2, `summary.mersenne_edge_rows[1]` 3, `summary.mersenne_edge_rows[2]` 5, `summary.mersenne_edge_rows[3]` 7, `summary.mersenne_edge_rows[4]` 13, `summary.mersenne_edge_rows[5]` 17, `summary.mersenne_edge_rows[6]` 19, `summary.mersenne_edge_rows[7]` 31, `summary.mersenne_edge_rows[8]` 61 and `summary.mersenne_edge_rows[9]` 89. Row seventeen, read by the (`20`,`6`) zero, has both. The zero's weighted sum has positive terms of `summary.sum_20_6.positive` 246192 and negative terms of `summary.sum_20_6.negative` 246192. Its running total changes sign `summary.sum_20_6.sign_changes` 5 times; of `summary.sum_depth6_baseline.cells` 53 other depth-six cells, `summary.sum_depth6_baseline.changes_6` 41 change sign six times and `summary.sum_depth6_baseline.changes_5` 4 change five times.

**What it shows.** The rows and cells just before the (20,6) zero carry more perfect powers, shared factors and sevens than the window after it, which looks ordinary. Most of the rest of the table matches chance. The baselines are single draws, so these are leads to test. Exploratory; no outcome marked.
