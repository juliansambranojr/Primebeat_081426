---
id: 0706
date: 2026-12-03
type: provenance
title: "The exact repeats at the four zeros, named in unit 0598, are Zeros.zero_iff_repeat; T16 starts from the same fact"
refs: [lean_stage3/Stage3/TablePort/Zeros.lean::zero_iff_repeat, lean_stage3/Stage3/TablePort/ZerosStencil.lean::repeat_iff_wings, lean_stage3/Stage3/ZeroInherit.lean::zero_inherits]
supersedes: []
follows: 0705
context: Julian asked whether T16 is the tool unit 0598 calls the exact repeats at the four zeros; unit 0598 does not define the phrase and its writing transcript is not on this machine; Zeros.lean applies zero_iff_repeat to the deep zeros as exact repeats, and the next session named it for the deep corner; the tree proves the repeat form and the stencil form one statement, and T16 rewrites its zero cell with the stencil form; read from files and transcripts, nothing run, no verdict
sealed: false
---

**Question.** Unit 0598 ends: an argument through the table that rules out an offline zero needs the cells' integrality, the exact repeats at the four zeros, or cancellation among the on-line zeros. What are the exact repeats, and is block T16 one of them?

**Where the phrase comes from.** Unit 0598 does not define it. No unit from `search_lo` 0400 to `search_hi` 0599 and no line of `table_side.md` ties a repeat to a zero. Unit 0598 was committed in `35389f7e` at `04:27 UTC` on 2026-11-27. No transcript on this machine holds its sentence; the session that wrote it is not here. The tree backs the reading. `Zeros.lean` calls `zero_iff_repeat` the only characterisation of a zero the chain supplies, and applies it at two of the four zeros as exact repeats: `zero_at_20_6_of_repeat` and `zero_at_8_3_of_repeat`. The next session, transcript `239bcfc4`, started at `06:05 UTC` the same day and listed `Zeros.zero_iff_repeat` among the table's own structure for the deep corner. The sentence in unit 0598 names no theorem, so the link from the phrase to the theorem is a reading of these files.

**What the theorem says.** `Zeros.zero_iff_repeat`: in a table, a cell at depth `d + 1` is zero exactly when the cell at depth `d` has the same value at row `r` and row `r − 1`. `Zeros.zero_at_20_6_of_repeat` applies it to the deep zero: the depth-five cells at the two rows below it both read `repeat_value_20_6` 623. `#print axioms Zeros.zero_iff_repeat` gives propext alone.

**T16 starts from the same fact.** `ZeroInherit.zero_inherits` takes a zero cell and rewrites it with `Zeros.tableFrom_eq_stencil`, the stencil form. `ZerosStencil.repeat_iff_wings` proves the repeat form and the stencil form one statement. So T16 uses the exact repeat, in its stencil form, and carries it down the doublings.

**What it does not do.** T16 rules out no offline zero. Unit 0702 measured why: below a zero cell, the wobble cells set the size of the rows. The open statement stays `TableLower.StmtRowsLower θ` for θ between one half and seven eighths.
