# Scope — a deep engine for testing base 2's edge excess on its own

Julian, 2026-11-28: "Test base 2 on its own then", then "Scope". EXPLORATORY scoping; nothing here is a result.

## Why base 2 needs a new engine

- Units 0650 and 0651: against one random phase per zero shared by all cells, one base's near-zero edge count spreads
  by about four tenths of itself. Base 2 alone stood highest in O103 (130 against 72.8, p 0.066) but cannot be tested
  at that spread.
- `analysis/2026-11-28/o104_base2_deep/deep_design_output.json` (synthetic heights only): on base-2 edges at depths
  601–1500, never computed on the true zeros, the three windows 601–900, 901–1200, 1201–1500 are uncorrelated under
  the shared-phase null (median correlation 0.02). Deeper windows are fresh replicates, because the comb's leading
  zero changes with depth. But each window spreads widely, so three windows give 0.44 and the rule catches an excess
  of four fifths in one set of six.
- To bring base 2's spread to about 0.1, the spread O103 had, needs about fifty such windows: base-2 edges out to
  depth about 15000. The present engine builds each cell from its full binomial sum, O(d) per cell and per zero, and
  its weights overflow double precision long before that depth.

## The engine: one closed form per zero and cell

For an edge cell `(r, d)` with `q = r − d ≥ 2` (every row it uses is at least 2), write each row as
`Ei(mz) − Ei((m−1)z) = ∫_{m−1}^{m} e^{tz}/t dt`, `z = ρ log 2`, and sum the binomials under the integral. The cell's
term for one zero is exactly

    term(r, d) = −2 ∫₀^∞ exp φ(z − u) du,   φ(y) = r y + (d+1) log(1 − e^{−y}) − log y.

The integrand is smooth and falls off from the endpoint `u = 0`; the saddles of `φ` sit at `e^{−y} = r/(q − 1)`, far
below the cell's scale. The endpoint expansion to third order,

    term ≈ −2 e^{φ(z)} [1/A + B/A³ + 3B²/A⁵ − C/A⁴],   A, B, C = φ′(z), φ″(z), φ‴(z),

cannot break down here: `Re A ≥ r − 0.414 (d+1) > 0.586 d`. Computed in logarithms, it never overflows.

**Checked against the exact engine** (`analysis/2026-11-28/o104_base2_deep/asymptotic_check.py`, base 2, edges
`q = 2, 8, 32`, depths 200, 600, 1500, heights 14.13 to 9878): wherever the exact term is above 1e-12 of the cell's
scale, the closed form agrees to 8.2e-6 relative; below that the two differ by at most 3.0e-17 of the scale, which
is the exact engine's own floating-point noise. The closed form is the more accurate of the two there.

## Plan

1. **Engine** (`O104_…`, guarded): the closed form, vectorised over zeros and cells, in log space; complex64 terms
   streamed in chunks of zeros, each chunk multiplied by the shared phase block and accumulated, so no cells × zeros
   matrix is held.
2. **Validation before any power study:** against the exact engine on every base-2 edge cell `q ∈ {2, …, 32}`,
   depths 17–1500, with the first 10000 zeros, through the near-zero classification at `t = 0.05`; locked
   criterion: no cell classified differently, and every term within 1e-5 relative where it exceeds 1e-12 of scale.
   Also the q = 1 edge is dropped (it reaches row 1, where the integral form does not hold).
3. **Power, synthetic heights only:** depth windows to about 15000, their between-window correlation, the pooled
   spread, and the rule's rates at excesses of a third, two thirds and four fifths. Go on only if an excess of four
   fifths is caught most of the time.
4. **Prereg:** blind arm = base-2 edges `q ≥ 2` at depths 601 up, never computed on the true zeros; depths 17–600 and
   base 2's O103 share disclosed as seen. Julian locks.
5. **Run.**

## Cost

Edges `q ∈ {2, 3, 4, 6, 8, 12, 16, 24, 32}` to depth 15000 are about 130000 cells. With the first 10000 zeros:
about 1.3e9 closed-form terms (a minute or two vectorised) and, for 1000 shared-phase draws, 1.3e12 complex
multiply-adds (tens of minutes on four cores). With 100000 zeros, ten times that, a few hours. The build, with its
validation, is about half a day of work.

## Risks

- The windows' independence may not hold all the way to 15000: past depth about 5000 the leader is the zero at
  276.45, and fewer zeros near the harmonics carry the cells; the power study measures it.
- Truncating at 10000 zeros: unit 0642's counts were stable from 100000 to 2001052 zeros but higher at 10000; the
  test compares like with like (observed and null on the same zeros), and the run can use 100000 if time allows.
- The quantity is the zeros' sum on the edges with the smooth part left out, as in units 0642 and 0651; on base-2
  edges the smooth part is negligible past depth 17.
