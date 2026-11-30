---
id: 0664
date: 2026-11-29
type: measurement
title: "The spiral of the zeta zeros at the four zeros: they share no angle, on the first zero's spiral or on the harmonic family's, and at (20,6) the family carries the cancelling of the smooth part"
refs: [lean_stage3/Stage3/TablePort/Construction.lean::tableFrom]
supersedes: []
follows: 0663
context: Julian saw the four zeros as making a shape, a spiral, and the same spiral as the zeta zeros' terms in the rows; two runs tested whether the four zeros sit at one angle on it; exploratory, with no target, no prereg and no verdict
sealed: false
---

**Question.** Do the four zeros of the π table sit at one angle on the spiral that the zeta zeros trace through the rows?

**What ran.** Two scripts, through `run/run.sh` and `lab run`, on the π list of unit 0662. A zeta zero `ρ` adds to row `m` the term `−2 Re[Ei(mρ log 2) − Ei((m−1)ρ log 2)]`, and its share of a cell is the backward difference of that term over the rows. Its angle at a cell is the argument of that complex share. `run/spiral.py` takes the first `K = 60` zeta zeros one at a time, with the smooth part from `li`. `run/spiral_family.py` takes the first `spiral_family.zeros_used` 2000 zeros from `imported/twin_count/zeros1.txt`, adds the harmonic family of unit 0609 (the zeros with `cos(γ log 2) < 0`, `spiral_family.family_size` 1106 of them) into one combined spiral, and takes the smooth part from Riemann's `R`. Both were first run in scratch and are copied with the output path made an argument; `run/spiral.py` also writes the first zero's angles to its output. EXPLORATORY: no prereg, no decision rule, no verdict. The random cells are one draw.

**The first zero's spiral.** Its angle, in radians, is `spiral.first_zero.2_1.angle` 1.615 at (`2`,`1`), `spiral.first_zero.4_1.angle` 2.688 at (`4`,`1`), `spiral.first_zero.8_3.angle` 3.893 at (`8`,`3`) and `spiral.first_zero.20_6.angle` 1.654 at (`20`,`6`). At the near misses it is `spiral.first_zero.13_5.angle` 2.321 at (`13`,`5`), `spiral.first_zero.15_4.angle` 3.24 at (`15`,`4`) and `spiral.first_zero.17_5.angle` 3.83 at (`17`,`5`). Forty random cells spread from `spiral.first_zero_random_angles[0]` 0.05 to `spiral.first_zero_random_angles[39]` 6.24. (`2`,`1`) and (`20`,`6`) both sit near a quarter turn, where a spiral adds little to the real part: at (`20`,`6`) the first zero's share has size `spiral.first_zero.20_6.amp` 460.31 and points almost sideways.

**What cancels the smooth part at (`20`,`6`), one zero at a time.** The smooth part is `spiral.zeros.20_6.smooth` 453.43. The sixty zeros add `spiral.zeros.20_6.zero_sum` -409.22, leaving `spiral.zeros.20_6.recon` 44.22. The three largest shares belong to zeros `spiral.zeros.20_6.top[0][0]` 1, `spiral.zeros.20_6.top[1][0]` 7 and `spiral.zeros.20_6.top[2][0]` 10, of sizes `spiral.zeros.20_6.top[0][1]` 460.31, `spiral.zeros.20_6.top[1][1]` 178.25 and `spiral.zeros.20_6.top[2][1]` 147.12.

**The harmonic family's spiral.** The combined angle is `spiral_family.4_1.near_angle` 4.277 at (`4`,`1`), `spiral_family.8_3.near_angle` 2.805 at (`8`,`3`) and `spiral_family.20_6.near_angle` 2.439 at (`20`,`6`). At the near misses it is `spiral_family.13_5.near_angle` 1.798, `spiral_family.15_4.near_angle` 3.383 and `spiral_family.17_5.near_angle` 4.095. Sixty random cells spread from `spiral_family.random_angles[0]` 0.15 to `spiral_family.random_angles[59]` 6.14. At (`2`,`1`) the family's size is `spiral_family.2_1.near_abs` 6958.13 against a cell of nothing: the cell reads row `1`, where each zero's term carries a fixed constant, so its angle there says nothing.

**What the family carries at (`20`,`6`).** Against the smooth part `spiral_family.20_6.smooth` 453.42, the family adds `spiral_family.20_6.near_re` -389.38 and the other zeros add `spiral_family.20_6.far_re` -3.76. The family's share is `spiral_family.20_6.near_re_over_smooth` -0.859 of the smooth part, against `spiral_family.4_1.near_re_over_smooth` -0.844 at (`4`,`1`) and `spiral_family.8_3.near_re_over_smooth` -2.189 at (`8`,`3`). The reconstruction leaves `spiral_family.20_6.recon` 60.28 where the cell is `spiral_family.20_6.cell` 0, so the first two thousand zeros do not reach the cell's exact value.

**What it shows.** The four zeros share no angle, on the first zero's spiral or on the family's, and their angles sit inside the spread of ordinary cells. Two of them, (`2`,`1`) and (`20`,`6`), sit near a quarter turn of the first zero's spiral. At (`20`,`6`) the cancelling of the smooth part comes from the harmonic family, with the rest of the zeros adding almost nothing. Exploratory; no outcome marked.
