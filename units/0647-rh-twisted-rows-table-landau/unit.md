---
id: 0647
date: 2026-11-29
type: run
title: "RH from the twisted table's rows, the criterion's Landau step replaced by the table's (path 2)"
refs: [lean_stage3/Stage3/TableLandauLemma.lean::landau_extend]
supersedes: []
follows: 0646
context: block B8 of `lean_stage3/design/table_side.md`, path 2, built at commit 90e2af54 and placed in the kernel's library `Twisted` at commit 5ea8eb57; unit 0646 is path 1, whose criterion this path rebuilds; no prereg, no verdict
sealed: false
---

**Question.** With the RH proof's criterion closed by the table's own Landau lemma, `landau_extend`, in place of the RH proof's `IsPolar.landau`, does `TableCriterion.rh_of_twisted_table' : RiemannHypothesis` build in the combined kernel, and on which axioms?

**What ran.** `run/axioms.py`, the script of unit 0646, through `run/run.sh` and `lab run`. It runs `lake build TableCriterion` in `analysis/2026-11-28/lean_rh`, then `lake env lean` on `TablePolar.lean` and `TableCriterion.lean`, and reads each `#print axioms` line. It counts, in each source with comments stripped, the calls to the Landau steps. The first run's parser counted names inside docstrings and missed the theorem name ending in a prime; the second run is the one read here.

**The build.** `lake build` exits `path2.build_exit` 0 after `path2.build_jobs` 23227 jobs. `TablePolar.lean` checks with exit `path2.files.TablePolar.lean.lean_exit` 0 and `path2.files.TablePolar.lean.errors` 0 errors; `TableCriterion.lean` with exit `path2.files.TableCriterion.lean.lean_exit` 0 and `path2.files.TableCriterion.lean.errors` 0 errors. They hold `path2.files.TablePolar.lean.sorry_in_source` 0 and `path2.files.TableCriterion.lean.sorry_in_source` 0 `sorry`. `TablePolar.landau` depends on `path2.theorems.TablePolar.landau.count` 3 axioms and `rh_of_twisted_table'` on `path2.theorems.TableCriterion.rh_of_twisted_table'.count` 3: `path2.theorems.TableCriterion.rh_of_twisted_table'.axioms[0]` "propext", `path2.theorems.TableCriterion.rh_of_twisted_table'.axioms[1]` "Classical.choice" and `path2.theorems.TableCriterion.rh_of_twisted_table'.axioms[2]` "Quot.sound", with `path2.theorems.TableCriterion.rh_of_twisted_table'.sorryAx` 0 `sorryAx`.

**B8.1, `TablePolar.landau`.** It proves the statement of the RH proof's `IsPolar.landau`. The RH proof's measure `K e^{βv} − E(v) e^v` on `v > 0` is read at `v = log y` as the density `H(y) = K·y^β − E(log y)·y` on `y > 1`; `K` comes from `exists_mul_exp_le`, and `H ≥ 0`. `int_far` and `mellin_eq` move the far right across `y = e^v`, so the table's Mellin transform `TableMellinHolo.Mk H 1 0` equals `K/(s − β)` minus the transform `Φ` there. The abscissa argument is the RH proof's with `Mk` in place of the moment generating function. At an abscissa `a > β` the residue's sign makes it `0`, `dslope` continues `Mk` across `a`, and `landau_extend`, called `path2.files.TablePolar.lean.calls_table_landau_extend` 1 time, gives convergence left of `a`, against the choice of `a`. `IsPolar.landau` is called `path2.files.TablePolar.lean.calls_IsPolar_landau` 0 times.

**B8.2 and B8.3, `TableCriterion.lean`.** `LFunction_ne_zero` is the RH proof's criterion with its one Landau line calling `TablePolar.landau`, `path2.files.TableCriterion.lean.calls_TablePolar_landau` 1 time; `IsPolar.landau` is called `path2.files.TableCriterion.lean.calls_IsPolar_landau` 0 times and the RH proof's criterion `path2.files.TableCriterion.lean.calls_criterion` 0 times. `nonvanishing_of_rows'` is unit 0646's `nonvanishing_of_rows` with that criterion, and `rh_of_twisted_table'` ends at RH through `New.zeta_zeros_on_line`; `New.grh` is called `path2.files.TableCriterion.lean.calls_New_grh` 0 times.

**What it shows.** The closing step from a one-sided bound to no zeros right of `β` runs on the table's Landau lemma. The rest of the chain is the RH proof's: its transform (`isPolar_primeRemainder`), its residues' sign through the quadratic twists, and its one-sided bound on the rows. The rows' bound comes from the RH proof, and the dyadic π table enters nowhere.
