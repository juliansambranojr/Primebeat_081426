---
id: 0648
date: 2026-11-29
type: run
title: "The twisted table's near rows from its far rows by the RH proof's main inequality, and RH from far rows of prime number theorem strength (B9)"
refs: [none]
supersedes: []
follows: 0647
context: block B9 of `lean_stage3/design/table_side.md`, the second evaluation B7.3 asks for, read off the RH proof's main inequality, designed and broken before the build; built in `analysis/2026-11-28/lean_rh/TableFarRows.lean`; no prereg, no verdict
sealed: false
---

**Question.** Does the RH proof's main inequality, read on the twisted table's rows, bound the near rows by the far rows, so that RH follows from far rows of prime number theorem strength, in Lean in the combined kernel?

**What ran.** `run/axioms.py`, the script of unit 0646 with four more counters, through `run/run.sh` and `lab run`. It runs `lake build TableFarRows` in `analysis/2026-11-28/lean_rh`, then `lake env lean TableFarRows.lean`, reads each `#print axioms` line, and counts calls in the source with comments stripped.

**The build.** `lake build` exits `b9.build_exit` 0 after `b9.build_jobs` 23229 jobs. The file checks with exit `b9.files.TableFarRows.lean.lean_exit` 0, `b9.files.TableFarRows.lean.errors` 0 errors and `b9.files.TableFarRows.lean.sorry_in_source` 0 `sorry`. `rh_of_far_rows` depends on `b9.theorems.TableFarRows.rh_of_far_rows.count` 3 axioms, and `rh_of_twisted_far_rows` on `b9.theorems.TableFarRows.rh_of_twisted_far_rows.count` 3: `b9.theorems.TableFarRows.rh_of_twisted_far_rows.axioms[0]` "propext", `b9.theorems.TableFarRows.rh_of_twisted_far_rows.axioms[1]` "Classical.choice" and `b9.theorems.TableFarRows.rh_of_twisted_far_rows.axioms[2]` "Quot.sound", with `b9.theorems.TableFarRows.rh_of_twisted_far_rows.sorryAx` 0 `sorryAx`.

**The statement.** `StmtFarRows d q`: for every `B`, every row of the twisted table at modulus `q` from some row on is at most `(log (a·2^r))^(−B)` in size at every ladder point. `rh_of_far_rows` takes `StmtFarRows` at `q₀` and at `1`, for every multiple `q₀` of `18480` and every prime of the class, and ends at `RiemannHypothesis`.

**The chain.** `far_of_rows` returns the far rows to every large real through `exists_row`. `abs_exp_le`, `natCast_le` and `le_mul_rpow` are the RH proof's three steps to its one-sided bound with the far rows as a hypothesis in place of its prime number theorem; the main inequality enters through `Data.primeRemainder_le`, called `b9.files.TableFarRows.lean.calls_main_inequality` 1 time, and the RH proof's own one-sided bound is called `b9.files.TableFarRows.lean.calls_rh_proof_one_sided` 0 times. `rowsUpper_of_far_rows` gives the near rows from above at every `β > 1/2`, and `rh_of_far_rows` closes through unit 0647's `nonvanishing_of_rows'`, called `b9.files.TableFarRows.lean.calls_nonvanishing_rows_prime` 1 time, whose criterion runs on the table's Landau lemma. `far_rows` discharges the far rows by the RH proof's prime number theorem, called `b9.files.TableFarRows.lean.calls_rh_proof_pnt` 1 time, and `rh_of_twisted_far_rows` is RH with nothing assumed.

**What it shows.** On the twisted table, one row's residual is bounded by a term of size `2^(−r/2)` times a power of `log` plus the residuals of far rows, through the RH proof's lattice inequality: the second evaluation B7.3 asked for, with the scales' cancellation done by the main amount. What the far rows need is prime number theorem strength, a saving of every `log` power at a fixed modulus. The inputs that stay the RH proof's are the main inequality and the far rows' prime number theorem. The far rows are rows of the twisted table; B9's first break shows the plain π table's `ψ` is one summand of them, and the Legendre-twisted `ψ(2^r; (·/d))` the other. Block B10 is the far rows from those two tables.
