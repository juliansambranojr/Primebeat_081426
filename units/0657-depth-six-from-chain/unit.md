---
id: 0657
date: 2026-11-29
type: run
title: "No zero in depth 6 of the π table from row 80 on, with no hypothesis, from the chain to RH (B12b)"
refs: [none]
supersedes: []
follows: 0656
context: block B12b of `lean_stage3/design/table_side.md`, four breaks written before the build; built in `analysis/2026-11-28/lean_rh/TableDepthSix.lean`; no prereg, no verdict
sealed: false
---

**Question.** With RH proved in the kernel, what does the chain give about the `(20,6)` zero, the depth-`6` zero of the π table?

**What ran.** `run/run.sh`, through `lab run`, runs `run/axioms.py`. It builds the kernel's `Twisted` library, with `TableDepthSix` added as a root. The build exited `b12b.build_exit` 0 after `b12b.build_jobs` 23486 jobs. It then checks `TableDepthSix.lean` with `lake env lean` (hash `meta.b12b.files.TableDepthSix.lean.sha256`). Lean exited `b12b.files.TableDepthSix.lean.lean_exit` 0, with `b12b.files.TableDepthSix.lean.errors` 0 errors and `b12b.files.TableDepthSix.lean.sorry_in_source` 0 `sorry` in the source.

**From row `80`.** `TableDepthSix.ne_zero_from_80` says no cell of depth `6` of the π table is zero from row `80` on. Its proof is one call of `TableRoute.cell_ne_zero_of_RH` (`b12b.files.TableDepthSix.lean.calls_cell_ne_zero_of_RH` 1 call) on B12a's `TableCells.rh_through_depth_six` (`b12b.files.TableDepthSix.lean.calls_rh_through_depth_six` 1 call). Before, that statement held only under RH as a hypothesis. `#print axioms` lists `b12b.theorems.TableDepthSix.ne_zero_from_80.count` 3 axioms, the standard ones (`b12b.theorems.TableDepthSix.ne_zero_from_80.standard_only` 1).

**The only zero.** `TableDepthSix.only_zero_20` says the depth-`6` cell at a row of at least `7` is zero exactly at row `20`. Its one hypothesis is `StmtDepthSixLow`, the same statement on rows `7` to `79`. `#print axioms` lists `b12b.theorems.TableDepthSix.only_zero_20.count` 3 axioms, the standard ones (`b12b.theorems.TableDepthSix.only_zero_20.standard_only` 1).

**What is left.** Rows `7` to `25` are proved in `lean/` by `Census25.only_four_zeros_le25`, with no input, on toolchain `v4.28.0`. The kernel is on `v4.37.0-rc1`, and the proof rests on a few hundred generated π modules, so it is not in the kernel. Rows `26` to `79` need `π(2^n)` in Lean past `n = 25`, which neither tree has. So `StmtDepthSixLow` is a finite statement, half of it proved in another tree and half of it open. Exploratory; no outcome marked.
