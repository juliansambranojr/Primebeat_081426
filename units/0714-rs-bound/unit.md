---
id: 0714
date: 2026-12-04
type: formalization
title: "RSFinal.rsBound: the Riemann–Siegel bound StmtRSBound E with E explicit, proved without RH, block T24"
refs: [lean_stage3/Stage3/BandAssembly.lean::StmtRSBound]
supersedes: []
follows: 0711
context: Julian asked which of StmtBandRun and StmtRSBound was next and to state his ask first, then said go; the bound was built in the scratchpad from PNT+'s long sum, its Poisson summation and new lemmas, without RH; committed and logged on his ask; no prereg, no verdict
sealed: false
---

**Question.** Block `T24` of `table_to_proof.md` left `StmtRSBound E` open for an explicit `E`, because Gabcke's remainder is not in Lean. Can the bound be proved in Lean without RH, and how large is the `E` it gives?

**What ran.** The build of the scratch files in order, `run/run.sh`, logged in `run/build.log`; `run/measure.py` counts the files and evaluates the error at sample heights. `result.files` 7 files, `result.lines` 2618 lines, `result.theorems` 78 theorems, `result.defs` 18 definitions, `result.sorries` 0 sorries. The build has `result.build_errors` 0 error lines and `result.axiom_prints` 43 axiom prints, of which `result.nonstandard_axiom_prints` 0 name anything beyond `propext`, `Classical.choice`, `Quot.sound`.

**What it shows.** `RSFinal.rsBound` proves `BandAssembly.StmtRSBound E`. `E t` is the size of the Gamma factor times two terms. The first, `errB`, bounds zeta on the line against the short sum and its mirror sum (`RSTotal.zeta_err`). The second is the size of the rounding term `roundTerm`, so the rounding term enters `E` as its size.

The route: PNT+'s long sum at a half-integer `A` (`proposition_dadaro`) and its Poisson summation on the interval from the cut `M + 1/2` to `A` (`lemma_abadusepoisson`). Each frequency whose stationary point lies past the cut gives its mirror term through a Mellin identity (`RSLeft.mirror_split`); their cut integrals add up through an alternating sum (`RSSum.stat_block`). The three frequencies next to the cut take a second-derivative bound (`RSTotal.G_near`), and the rest a uniform bound (`RSTotal.G_far`).

The size of `errB`, in the units of Hardy's function: `result.errB_t14` 33.079 at the first zero's height, `result.errB_t1e3` 11.115 at a thousand, `result.errB_t1e6` 1.975 at a million, `result.errB_t1e10` 0.197 at ten billion. Times the fourth root of the height over two pi it is `result.scaled_t14` 40.51, `result.scaled_t1e3` 39.48, `result.scaled_t1e6` 39.45, `result.scaled_t1e16` 39.45. Gabcke's remainder has constant `result.gabcke_const` 0.127 and decays as the power minus three quarters, so this bound is much weaker.

What remains: `StmtBandRun E M` needs `E` below the size of the truncation at the run's points. With this `E` that can hold only at large heights. The constant comes mostly from the three frequencies next to the cut.
