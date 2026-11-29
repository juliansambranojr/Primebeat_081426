---
id: 0629
date: 2026-11-28
type: formalization
title: "TableLower.lean: the table's rows from below give π from below, block B7.1"
refs: [lean_stage3/Stage3/TableLower.lean::cellResid_zero, lean_stage3/Stage3/TableLower.lean::resid_telescope, lean_stage3/Stage3/TableLower.lean::piLower_of_rowsLower]
supersedes: []
follows: 0627
context: the design `lean_stage3/design/table_side.md` starts the proof from the table's cells; its first block turns a lower bound on the depth-0 cells of every ladder into a lower bound on the count π
sealed: false
---

**Question.** Block `B7.1` of `table_side.md` (`design` table_side.md#b71). If every ladder `1 ≤ a ≤ 2` has its depth-0 cell at least `−C·2^(rθ)` from some row on, is `π(⌊x⌋) − Li x` at least `−C'·x^θ` for every large `x`?

**What was proved.** `module_lines` 192 lines, `theorems_proved` 4 theorems, `defs` 2 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`StmtRowsLower θ` says: there are `C` and `r₀` such that every ladder `1 ≤ a ≤ 2` has `cellResid a r 0 ≥ −C·2^(rθ)` for every row `r ≥ r₀`. `StmtPiLower θ` says: there are `C` and `x₀` such that `π(⌊x⌋) − Li x ≥ −C·x^θ` for every `x ≥ x₀`.

`cellResid_zero` says a depth-0 cell is `resid a r − resid a (r − 1)`. It is `CellResidual.stencilR_one`, already in the tree. `resid_telescope` says a rung `r₀ + n` is the rung `r₀` plus the depth-0 cells between them; the proof is an induction on `n`. `rows_sum_le` bounds the sum of `2^((r₁+k+1)θ)` over `k < n` by `2^θ/(2^θ − 1)` times `2^((r₁+n)θ)`, also by induction. `piLower_of_rowsLower` takes `1/2 ≤ θ`, `θ < 1` and `StmtRowsLower θ`, and gives `StmtPiLower θ`.

The proof of `piLower_of_rowsLower` starts at the rung `r₁ = max r₀ 1`. `CellResidual.base_bound` bounds `|resid a r₁|` by some `M` over `1 ≤ a ≤ 2`. For `x ≥ 2^r₁` it takes `r = ⌊log₂ x⌋` and `a = x/2^r`, so `a` is in `[1, 2]` and `resid a r = π(⌊x⌋) − Li x`. The telescope and the cells' bound give `resid a r ≥ −M − C·2^θ/(2^θ − 1)·2^(rθ)`. Then `2^(rθ) ≤ x^θ` and `1 ≤ x^θ` give the bound with `C' = M + max(C, 0)·2^θ/(2^θ − 1)`.

The geometric sum loses the factor `2^θ/(2^θ − 1)`. It is fixed once `θ > 0` is fixed. No factor that grows with `r` is lost. The proof does not use `θ < 1`. It stays in the statement because the block lists it, and the build gave no unused-variable warning for it.

**What is and is not here.** The bound is one-sided. Nothing here bounds the rows or π from above. The rows' bound `StmtRowsLower θ` is a hypothesis; it is not proved here.

**Where the block and the module differ.** `hyps_dropped` 1 hypothesis was dropped: the block gives `resid_telescope` the regime `r₀ ≤ r`, and its statement has no `r`. The statement takes `n : ℕ`, so the rung `r₀ + n` is at or above `r₀`. That reading is `assumed_pins` 1 ASSUMED pin in `PINS.md`. `extra_theorems` 1 theorem, `rows_sum_le`, is not in the block's Theorems line. The block's proof hint asked for `geom_sum_eq`; an induction with `2^θ/(2^θ − 1) + 2^θ = 2^θ/(2^θ − 1)·2^θ` was shorter. The block also offered to prove a `resid_bdd` lemma; `CellResidual.base_bound` is that lemma, already in the tree.

**The build.** `errors_first` 0 error lines on the first build, so `roots` 0 root causes. `builds` 1 compile of the module. The names and casts pass had `scratch_examples` 16 examples, all clean. `traps_added` 0 rows. Module at `jobs_module` 8781 jobs, package at `jobs_package` 9039. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 22. The retrospective added one line to `LOOP.md` § 3, the grep of the imported modules' theorems before a sketched proof, at loop version `loop_after` 24.

What the next slice needs: block `B7.2`, the π-form Landau criterion, which takes `StmtPiLower θ`. Block `B7.3`, the rows' bound itself, is open.
