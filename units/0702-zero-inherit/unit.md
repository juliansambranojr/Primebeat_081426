---
id: 0702
date: 2026-12-03
type: formalization
title: "ZeroInherit.lean: a zero of the table carried down the doublings, block T16"
refs: [lean_stage3/Stage3/ZeroInherit.lean::resid_double, lean_stage3/Stage3/ZeroInherit.lean::resid_doublings, lean_stage3/Stage3/ZeroInherit.lean::zero_inherits]
supersedes: []
follows: 0701
context: Julian said the table's four zeros, upstream of the integers, must pass a bound or a property of inheritance to the lower rows; the identity was found in the session, checked on the four zeros, proved in a scratch file, then moved into the tree on his word; exploratory size run beside it, no prereg, no verdict
sealed: false
---

**Question.** Block `T16` of `table_to_proof.md` (`design` table_to_proof.md#t16). What does a zero cell of the π table fix in the rows below it?

**What was proved.** `module_lines` 129 lines, `theorems_proved` 6 theorems, `defs` 1 definition, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

The rows below a zero are the rows that `HalfSieve.resid_step` links to it. The square root of `2^(2m)` is `2^m` exactly, so `resid_double` gives the residual at row `2m` as the residual at row `m` less the wobble at `2^(2m)`. `resid_doublings` takes that step `j` times.

`zero_inherits` starts from a zero cell `(r, d)` with `d + 2 ≤ r`. The count cell is then a stencil of the counts `π(2^(r−k))` that adds to nothing (`tableFrom_diff`, `rowN_eq`, `piRow_nat`, and `Zeros.tableFrom_eq_stencil`). So the residual cell at row `r` is minus the smooth cell there. At every doubling depth `j`, the residual cell on the rows `2^j·(r − k)` equals minus that smooth cell less the wobble cells of the depths `1` to `j`. At a nonzero cell the same identity holds with the cell's integer in place of nothing; the zero's part is that the integer vanishes.

**The size, exploratory.** `run/inherit.sh` runs the identity on the zeros `(4,1)`, `(8,3)` and `(20,6)`, on the list of unit 0658. At `(20,6)` the smooth cell is `inherit.L_20_6` 453.4319184. On the rows 26 to 40 the residual cell is `inherit.A_20_6_j1` -90274.6955 and the new wobble cell `inherit.B_20_6_j1` 89821.26358; the carried part is `inherit.ratio_20_6_j1` 0.00502 of the cell. On the rows 52 to 80 the residual cell is `inherit.A_20_6_j2` 1.547060239e+10 and the carried part `inherit.ratio_20_6_j2` 2.93e-8. At `(4,1)`, four doublings down, it is `inherit.ratio_4_1_j4` 1.24e-8. The carried term stays fixed and the residual cells grow with their rows, so the cell below a zero is almost all new wobble. No factor is lost; the carried term does not grow.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 1 compile. In the scratch file: `scratch_passes` 2 passes, `scratch_fails` 0 fails. `open_goals` 1 goal, `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8838 jobs, package at `jobs_package` 9065. `steps_skipped` 0 steps. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: the wobble cells. The identity bounds the residual cells below a zero only through them, and a bound on them is `HalfSieve.WobbleSqrt`. The zero `(2,1)` is outside the statement, since its window reads row 0.
