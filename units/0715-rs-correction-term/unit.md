---
id: 0715
date: 2026-12-04
type: formalization
title: "RSCFinal2.rsBound: StmtRSBound with the rounding term kept and the error to second order, proved without RH"
refs: [lean_stage3/Stage3/BandAssembly.lean::StmtRSBound]
supersedes: []
follows: 0714
context: after unit 0714 Julian set the next piece as StmtBandRun for every band, with his four clarifications; the bound of 0714 was too weak for it, so he asked for the correction term proved in Lean; it was built in the scratchpad without RH, and logged on his ask; nothing committed; no prereg, no verdict
sealed: false
---

**Question.** Unit 0714 proved `StmtRSBound E` with an `E` that holds the rounding term only by its size, and its constant is far above Gabcke's. Can the rounding term be kept inside the identity, and the error after it bounded to second order, in Lean and without RH?

**What ran.** The build of the scratch files in order, `run/run.sh`, logged in `run/build.log`; `run/measure.py` counts the files and reads the log. `result.files` 10 files, `result.lines` 3991 lines, `result.theorems` 197 theorems, `result.defs` 40 definitions, `result.sorries` 0 sorries. The build has `result.build_errors` 0 error lines and `result.axiom_prints` 48 axiom prints, of which `result.nonstandard_axiom_prints` 0 name anything beyond `propext`, `Classical.choice`, `Quot.sound`.

**What it shows.** `RSCFinal2.rsBound` proves `BandAssembly.StmtRSBound E` for a new `E`. Where the band number is at least one, the height is at least one, and the cosine of two pi times the fractional part is nonzero, `E` is the smaller of `RSFinal.E` and the size of the Gamma factor times `Bnew`. Elsewhere it is `RSFinal.E`. So the new `E` is never above the old one.

The route. Zeta less the short sum, times Gamma, splits into the Bose part on the top line of a rectangle, its left side, its residues and a boundary term (`RSCCancel.zeta_split`). The residues, turned by the phase over Gamma, give the mirror sum and a term that decays with the height (`RSCFinal2.residue_line`). The Bose part on the top line is the Mordell integral of the lead plus the second-order term plus a remainder (`RSCSecond.top_second_le`). The Mordell integral, turned by the phase, is the rounding term up to a factor whose phase error is at most one over the height (`RSCPhase.lead_phase`). The second-order term is exact: it is a combination of the first and third moments of the lead (`RSCSecond.C1_eq`), and the moments satisfy a recursion (`RSCMoment.combined_k`).

`Bnew` holds the rounding term's size times one over the height plus a term that decays with the height, the second-order term and the remainder integrals over the size of Gamma, the left side and the boundary term over the size of Gamma, and the mirror sum times a term that decays with the height. Its integrals are written out; their closed forms are not built.

What remains: the value of this `E` at the chosen points of each band, which is `StmtBandRun E M`. The left side and the boundary term are large at the first band, where the old bound applies.
