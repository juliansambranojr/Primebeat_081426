---
id: 0694
date: 2026-12-01
type: run
title: "The band truncations against zeta, bands 1 to 8: with its first rounding term each truncation has zeta's zero count and a margin above 158 at every extremum; the bare truncation does not"
refs: [none]
supersedes: []
follows: 0688
context: table_to_proof.md names the next step as the wobble written through the truncation at its own band; this run compares, band by band, the truncation of the Riemann-Siegel sum with zeta, bare and with its first rounding term; it is the measurement behind units 0687 to 0691; exploratory, eight bands, no prereg, no verdict; it computed the bare truncation on the line in bands 6 to 8, which the draft prereg sediment_bands_v1 lists as blind
sealed: false
---

**Question.** In band `M`, heights `2π·M²` to `2π·(M+1)²`, does the truncation of `M` terms have the zeros of zeta, and how large is it at its extrema against its remainder?

**What ran.** `run/band.py` twice and `run/extrema.py`, through `run/run.sh` and `lab run`, for bands `1` to `8`, heights to `508.94`, `band_M8.zeros_total` 276 zeros of zeta from `mpmath`. `band.py` finds the real zeros of the truncation in its band, and at every extremum the margin: the size of the truncation over the size of zeta's Hardy function less the truncation. The second call adds the first Riemann-Siegel term, a function of the rounding `√(t/2π) − M`. `extrema.py` reads the size of that corrected truncation at its own extrema.

**The bare truncation.** Its zero count differs from zeta's in bands `1`, `2`, `5` and `8`: `band_M8.bands.1.zeros_trunc` 2 against `band_M8.bands.1.zeros_zeta` 3, `band_M8.bands.2.zeros_trunc` 8 against `band_M8.bands.2.zeros_zeta` 9, `band_M8.bands.5.zeros_trunc` 36 against `band_M8.bands.5.zeros_zeta` 38, and `band_M8.bands.8.zeros_trunc` 71 against `band_M8.bands.8.zeros_zeta` 73. Its least margin is `band_M8.bands.5.margin_min` 0.089, in band `5`.

**With the rounding term.** The count equals zeta's in every band, `band_M8_c0.bands.5.zeros_trunc` 38 in band `5` and `band_M8_c0.bands.8.zeros_trunc` 73 in band `8`. The least margin is `band_M8_c0.bands.1.margin_min` 158.785 in band `1`, `band_M8_c0.bands.2.margin_min` 247.343 in band `2`, `band_M8_c0.bands.5.margin_min` 343.259 in band `5` and `band_M8_c0.bands.8.margin_min` 573.359 in band `8`. Replacing zeta's zeros by the truncations' zeros moves the zeros' term of the residual at row `12` by `band_M8_c0.rows.12.diff_over_sqrt` 0.0005 in units of `√N`, against `band_M8.rows.12.diff_over_sqrt` 0.0611 for the bare truncation.

**The size at the extrema.** The least size of the corrected truncation at one of its extrema is `extrema_M8.1.min_abs_at_extremum` 1.46087 in band `1`, over `extrema_M8.1.extrema` 3 extrema; `extrema_M8.4.min_abs_at_extremum` 0.32106 in band `4`, over `extrema_M8.4.extrema` 27; and `extrema_M8.8.min_abs_at_extremum` 0.19602 in band `8`, over `extrema_M8.8.extrema` 72.

**What it does not reach.** Eight bands. The zeros of zeta and its Hardy function come from `mpmath`, with no certified error. The extrema are found on a grid. Nothing here is a bound.

**The prereg.** The draft `preregs/sediment_bands_v1_20261126.md` lists the bare truncation in bands `6` to `12` as blind. This run computed it on the line in bands `6`, `7` and `8` and I have seen its real-zero counts there. Bands `9` to `12` were not computed.

What remains: the margin for every band is unit 0691's open goal.
