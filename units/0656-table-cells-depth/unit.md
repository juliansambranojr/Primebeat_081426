---
id: 0656
date: 2026-11-29
type: run
title: "RH with the far rows passed through the twisted table's depth-D cells, a round trip (B12a)"
refs: [none]
supersedes: []
follows: 0655
context: block B12a of `lean_stage3/design/table_side.md`, five breaks written before the build; built in `analysis/2026-11-28/lean_rh/TableCells.lean`; no prereg, no verdict
sealed: false
---

**Question.** Can the chain of `TableClose.rh_of_table_region` pass through the twisted table's cells of depth above 0, and what do those cells supply?

**What ran.** `run/run.sh`, through `lab run`, runs `run/axioms.py`. It builds the kernel's `Twisted` library, with `TableCells` added as a root. The build exited `b12a.build_exit` 0 after `b12a.build_jobs` 23484 jobs. It then checks `TableCells.lean` with `lake env lean` (hash `meta.b12a.files.TableCells.lean.sha256`). Lean exited `b12a.files.TableCells.lean.lean_exit` 0, with `b12a.files.TableCells.lean.errors` 0 errors and `b12a.files.TableCells.lean.sorry_in_source` 0 `sorry` in the source.

**The cells.** At a ladder point `a ∈ [1, 2]` the depth-`D` cell is the `D`-th forward difference of the twisted table's rows, `dcell (D + 1) r a = dcell D (r + 1) a − dcell D r a`. `cells_of_rows D` gives every depth from the far rows. `rows_of_cells D` gives the far rows back from the cells at depth `D` together with the rows' limit `cell → 0`. The limit is needed because a difference of order `D + 1` vanishes on every polynomial in `r` of degree at most `D`.

**The chain.** `far_rows_through D` takes the far rows from `TableClose.far_rows` (`b12a.files.TableCells.lean.calls_table_far_rows` 2 calls), into the cells by `cells_of_rows` (`b12a.files.TableCells.lean.calls_cells_of_rows` 1 call) and back by `rows_of_cells` (`b12a.files.TableCells.lean.calls_rows_of_cells` 1 call). The rows' limit is read from the far rows (`b12a.files.TableCells.lean.calls_rows_limit_from_far_rows` 1 call). `rh_through_depth D` is the chain of `rh_of_table_region` through `TableNear.rh_of_far_rows` (`b12a.files.TableCells.lean.calls_table_near_rh_of_far_rows` 1 call), with the far rows from `far_rows_through D`. `rh_through_depth_six` is `rh_through_depth 6`, the depth of the `(20,6)` zero. `#print axioms TableCells.rh_through_depth_six` lists `b12a.theorems.TableCells.rh_through_depth_six.count` 3 axioms: `propext`, `Classical.choice` and `Quot.sound` (`b12a.theorems.TableCells.rh_through_depth_six.standard_only` 1).

**What it shows.** The chain to RH now passes through the twisted table's cells at depth `6`. The cells come from the far rows and go back to them, so they add no input to the proof. Two things were found at design and hold in the build. The chain's near rows are bounded from one side, so they cannot bound a cell. The twisted remainder does not grow from row to row, so going back up a depth is a sum over the rows above, with no doubling gain. For depth to carry a step, the cells need a bound that does not come from the rows (B7.3's open piece). Exploratory; no outcome marked.
