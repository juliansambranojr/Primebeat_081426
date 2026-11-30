---
id: 0660
date: 2026-11-29
type: decision
title: "The band's price loses a factor that grows with depth: the shape-free ceiling against the square-root ceiling, and the swing region no ceiling reaches"
refs: [lean/ToInfinity.lean::only_four_zeros_band, lean/RelativeGate.lean::relError_bound, lean/Nonvanishing.lean::error_bound, lean/Interpolant.lean::tableFrom_ne_zero_of_relErr_liRow]
supersedes: []
follows: 0659
context: the target Julian confirmed on 2026-11-29 is no zero of the π table anywhere past (20,6); `ToInfinity.only_four_zeros_band` covers the rows from `6d + 1` past row 92 and nothing deeper; by the rule on lost factors in `CLAUDE.md` this unit names the factor and records the decision; the arithmetic is exploratory, no prereg, no verdict
sealed: false
---

**Question.** `ToInfinity.only_four_zeros_band` reaches the cells with `6d + 1 ≤ r`. Which factor growing with the depth sets that edge, how much of it is lost by the proof and how much is the table's, and what does that decide for block B13?

**What ran.** `run/price.py`, through `run/run.sh` and `lab run`: the per-depth factors of the two ceilings in the tree and the row-over-depth slope where each meets the main term, constants and logarithms dropped. EXPLORATORY arithmetic; no prereg, no verdict.

**The factor.** One backward step halves the main term. The gate in `Interpolant.tableFrom_ne_zero_of_relErr_liRow` bounds the residual by the shape-free ceiling `RelativeGate.relError_bound`, a relative error `ρ` at each value of the window, which grows by `3/2` per depth; against the halving that is a loss of `price.loss_per_depth_relative` 3.0 per depth, the `3^(d+1)` in the gate's price. Under RH the residual at row `m` is about `2^(m/2)`, so one `ρ` has to cover the window's bottom row, and the price is met only from `r/d` about `price.slope_relative_under_rh` 4.17. Schoenfeld's constants move it to the band's `price.slope_band_toinfinity` 6. The gate's window condition `2d ≤ log 2 · (r − d − 1)` sits at `price.slope_hw` 3.885 on its own.

**What is the table's.** The square-root ceiling `Nonvanishing.error_bound` (with `Ehigh`) loses `price.loss_per_depth_sqrt` 3.4142 per depth against the halving and meets the main term at `price.slope_sqrt` 3.543. The first zero alone, with its exact factor, loses `price.loss_per_depth_gamma1` 3.3569 and meets it at `price.slope_gamma1` 3.494. So the square-root ceiling is within a few percent of the first zero, and the loss from `3.543` to `6` is the proof's. Unit 0643 measures the frontier at row `92` at `r/d` `price.frontier_slope_unit0643_row92` 2.875, below every ceiling: between it and the square-root ceiling the cells are positive and no ceiling of this kind reaches them.

**Decision.** Three regions, three routes, written into block B13 of `lean_stage3/design/table_side.md`.
- Past the square-root ceiling: replace the shape-free ceiling with the square-root one at every depth, and the window condition with one that holds there. A size route; the loss above is recoverable.
- Between the measured frontier and the ceiling: positive cells that a ceiling bound does not reach. Size alone does not close it.
- Before the frontier: the residual outweighs the main term (the unit this one follows), the cells swing in sign, and the four zeros are touches just after the swings. A zero there would be an exact landing, so the route is arithmetic, on the composite counterweight and the powers of two (the units this one follows), and a size bound cannot be it.

Exploratory; the verdict line is Julian's.
