---
id: 0646
date: 2026-11-29
type: run
title: "RH from the twisted table's rows, closed by the RH proof's criterion (path 1)"
refs: [none]
supersedes: []
follows: 0645
context: block B8 of `lean_stage3/design/table_side.md` names two paths from the twisted table to RH in the combined kernel; this unit records path 1, built at commit 030f8086 and placed in the kernel's library `Twisted` at commit 5ea8eb57; no prereg, no verdict
sealed: false
---

**Question.** Does `TwistedTable.rh_of_twisted_table : RiemannHypothesis` build in the combined kernel `analysis/2026-11-28/lean_rh`, and on which axioms?

**What ran.** `run/axioms.py`, through `run/run.sh` and `lab run`. It runs `lake build TwistedTable` in the kernel (toolchain `v4.37.0-rc1`, the RH proof's package at `riemann-hypothesis-src` as a dependency), then `lake env lean TwistedTable.lean`, and reads the `#print axioms` line. It also counts, in the source with comments stripped, the calls to the steps named below. The first run's parser counted names inside docstrings and missed theorem names ending in a prime; the second run, with that fixed, is the one read here.

**The build.** `lake build` exits `path1.build_exit` 0 after `path1.build_jobs` 23218 jobs. The file checks with exit `path1.files.TwistedTable.lean.lean_exit` 0 and `path1.files.TwistedTable.lean.errors` 0 errors, and holds `path1.files.TwistedTable.lean.sorry_in_source` 0 `sorry`. `rh_of_twisted_table` depends on `path1.theorems.TwistedTable.rh_of_twisted_table.count` 3 axioms, `path1.theorems.TwistedTable.rh_of_twisted_table.axioms[0]` "propext", `path1.theorems.TwistedTable.rh_of_twisted_table.axioms[1]` "Classical.choice" and `path1.theorems.TwistedTable.rh_of_twisted_table.axioms[2]` "Quot.sound", with `path1.theorems.TwistedTable.rh_of_twisted_table.sorryAx` 0 `sorryAx`.

**The chain.** The twisted table's cell at row `r` and ladder point `a ∈ [1, 2]` is the RH proof's remainder `primeRemainder d q (a·2^r)`. `rowsUpper` reads the RH proof's one-sided bound, `eventually_primeRemainder_le_mul_rpow`, on every row from some row on, for `q₀` a multiple of `18480` and every `β > 1/2`. `exists_row` writes every large real as a ladder point of a large row, so `bound_of_rows` returns the rows' bound to every large real. `nonvanishing_of_rows` is the proof of `New.grh` with that bound, and closes with the RH proof's criterion, called `path1.files.TwistedTable.lean.calls_criterion` 1 time; `New.grh` itself is called `path1.files.TwistedTable.lean.calls_New_grh` 0 times. `New.zeta_zeros_on_line` ends at RH.

**What it shows.** The twisted table's rows carry the RH proof's bound, and the RH proof's criterion closes them at RH. The table step is a re-indexing of that bound onto the dyadic rows. The rows' bound comes from the RH proof, and the dyadic π table enters nowhere.
