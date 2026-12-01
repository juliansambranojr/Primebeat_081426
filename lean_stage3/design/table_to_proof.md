# table_to_proof.md — from Julian's table to the proof

Written 2026-11-26 on Julian's word ("Sure design it and then check it against
everything you already tried"). Every name below was opened in the tree this
session. Each line is marked PROVED (a Lean theorem, standard axioms),
MEASURED (a unit, exploratory), or OPEN.

## The chain, in the table's own objects

**T0. The goal is a statement about the table.** PROVED.
`CellResidual.RH_iff_cells : RiemannHypothesis ↔ ∃ C r₀, CellsSqrt C r₀`, and
`OneChain.one_chain` joins it to the spiral link. `CellsSqrt`: every cell's
residual is at most `C · cellSize r d`, the square-root size of its window.

**T1. Depth carries the bound; it does not make it.** PROVED.
`CellResidual.stencilR_abs_le`: if the values a stencil reads shrink by a factor
`t` per step down its window, the cell is at most the top bound times `(1+t)^n`.
`cells_of_schoenfeldWeak` and `schoenfeldWeak_of_cells`: the cells at square-root
size are the count's residual `π(x) − Li(x)` at square-root size, at every `x`. The depth axis transports whatever
the row has; it adds no cancellation of its own (`Euler-Factor-Chain.md` C3).

**T2. The row is carried by its half.** PROVED.
`HalfSieve.resid_step : resid N = resid (√N) − wobble N`. The count at `N` is
fixed by the primes up to `√N` (`SieveExact`, R2, "the half carries the row"); the
residual at `N` is the residual at `√N` less the sieve's wobble, the Möbius-signed
rounding of the primes up to `√N` less its smooth part
(`wobble N = netRounding N − smoothNet N`).

**T3. The halves telescope.** PROVED.
`HalfSieve.resid_of_wobble`: if `|wobble N| ≤ C·√N·log N` for every `N ≥ 2`, then
`|resid N| ≤ K·√N·log N` for every `N ≥ 2`, some `K`; `schoenfeld_of_wobble` gives
the Schoenfeld-weak bound from the same hypothesis.

**T4. The whole goal is one line of the sieve.** PROVED as an equivalence.
`HalfSieve.spiralLink_iff_wobble : SpiralLink ↔ WobbleSqrt`, with
`WobbleSqrt := ∃ C N₀, ∀ N ≥ N₀, |wobble N| ≤ C · √N · log N`.
With T0: `RiemannHypothesis ↔ WobbleSqrt`.

**T5. The line.** OPEN.
`WobbleSqrt`: the Möbius-signed roundings of the primes up to `√N`, less their
smooth part, stay within `C · √N · log N` at every `N`.

## What each try touched, and why it did not close T5

| try | where in the chain | what stopped it |
|---|---|---|
| sizes of the roundings (unit 0475) | T5 by absolute values | at r = 24 the roundings, each below one, have mass 1.17 million, above the count; the net is 2.7% of the mass |
| the log-factorials (R13 `NoHoles`) | the row, another route | the bound from sizes alone grows like N log N, a lost factor |
| the doubling across scales (R15 `Doubling`, unit 0506) | T5 by alternating scales | the induction loses the count of scales; needs the alternating residuals to cancel among themselves |
| the scales N/m (unit 0492) | T5 by adding scales | pieces large and of one sign; the residual is a small difference of them |
| the rounding remembers the primes (unit 0499) | MEASURED inside T5 | neighbouring steps correlate 0.998; the net rounding reaches 7.75 √x against 0.63 for random signs, larger than chance; the residual narrows only where the smooth part meets the roundings |
| the no-holes errors, Möbius-signed (unit 0504) | MEASURED, R13's route | 0.25 √N from 10⁴ to 10⁷ while their sizes sum to 1.37 N; no proof that they must |
| Levinson and Conrey floors (units 0551–0564) | outside the chain | count a share of zeros; no bound on a single row |
| no right zeros of V, Weil positivity, rung 5 (units 0573, 0576) | a face of T0 | each equivalent to the goal; none proved |
| the heat flow (units 0577, 0578) | a face of T0 (`Λ = 0`) | the flow's settling is the goal restated |
| the golden step (unit 0579) | none | the zeros' places in the basins are not a rotation |
| the sediment (unit 0583) | beside T2 | see below |

## The one new link

Unit 0583's truncation and T2 use the same scale. The sediment function settles
its band when its sum runs to `√(t/2π)`, the Riemann–Siegel length; the sieve
carries the row at `N` with the primes up to `√N`. Both say the half carries the
whole. In the sieve that is proved (T2); in the truncation it is measured for
`N ≤ 5` and preregistered for `N = 6..12` (`preregs/sediment_bands_v1_20261126.md`,
draft). Whether the two halves are one object is OPEN and is the next thing to
write down: the wobble of T5 as the error of the truncation at its own band.

### T6 The band margin gives the Riemann hypothesis — PROVED (unit 0687: `BandMargin.sign_of_margin`, `signChange_of_margin`, `rh_of_bandMargin`, `wobbleSqrt_of_bandMargin`, `cellsSqrt_of_bandMargin`; `StmtBandMargin` is a hypothesis of the last three)

Written 2026-12-01 on Julian's "Prove this in lean first", after the candidate past "The one new link": the truncation
of band `M` with its first rounding term, compared with ζ band by band (exploratory run, session scratchpad).

    Objects.   `LineCount.allCount`, `LineCount.lineCount`, `Defect.defect`, `completedRiemannZeta`.
               `lineRe t = (completedRiemannZeta (1/2 + t * I)).re`, the function whose sign changes
               `LineCount.signChanges_le_line_count` counts. The connection to the table: `HalfSieve.WobbleSqrt`
               through `HalfSieve.spiralLink_iff_wobble` and `SpiralLink.rh_iff_spiralLink`.
    Sizes.     No bound is taken; no factor is lost. `|x − F| < |F|` squares to `x² < 2·x·F`, so `x·F > 0`.
               By hand: `x = 3`, `F = 2`: `|3 − 2| = 1 < 2` and `3·2 = 6 > 0`; `x = −1`, `F = 2`: `|−3| = 3`, outside.
    Regime.    M1: `F` changes sign between consecutive points.  M2: the margin at every point.
               M3: `allCount T' ≤ k`.
    Defs.      lineRe (t : ℝ) : ℝ := (completedRiemannZeta (1/2 + t * I)).re
               StmtBandMargin : Prop := ∀ T : ℝ, ∃ T' : ℝ, T ≤ T' ∧ ∃ (k : ℕ) (t : Fin (k + 1) → ℝ) (F : ℝ → ℝ),
                 StrictMono t ∧ 0 < t 0 ∧ t (Fin.last k) ≤ T' ∧
                 (∀ i : Fin k, F (t i.castSucc) * F (t i.succ) < 0) ∧
                 (∀ j : Fin (k + 1), |lineRe (t j) - F (t j)| < |F (t j)|) ∧ allCount T' ≤ (k : ℤ)
    Theorems.  sign_of_margin — |x - F| < |F| — 0 < x * F
               signChange_of_margin — Fa * Fb < 0, |a - Fa| < |Fa|, |b - Fb| < |Fb| — a * b < 0
               rh_of_bandMargin — StmtBandMargin — RiemannHypothesis
               wobbleSqrt_of_bandMargin — StmtBandMargin — HalfSieve.WobbleSqrt
               cellsSqrt_of_bandMargin — StmtBandMargin — ∃ (C : ℝ) (r₀ : ℤ), CellResidual.CellsSqrt C r₀
    Composes.  `LineCount.signChanges_le_line_count`, `LineCount.lineCount_le_allCount`, `Turing.defect_mono`,
               `Defect.defect_nonneg`, `Defect.rh_iff_defect_zero`, `SpiralLink.rh_iff_spiralLink`,
               `HalfSieve.spiralLink_iff_wobble`, `CellResidual.cells_of_RH`.
    Module.    `lean_stage3/Stage3/BandMargin.lean`, namespace `BandMargin`, imports `Stage3.TuringCert`,
               `Stage3.Defect`, `Stage3.HalfSieve`; slug `t6`; pinned `signChange_of_margin`, `rh_of_bandMargin`,
               `wobbleSqrt_of_bandMargin`, `cellsSqrt_of_bandMargin`.
    Open.      `StmtBandMargin`. It is a hypothesis of the module and is not proved.

## The answer

The table reduces the Riemann hypothesis, with every step proved in Lean, to one
line: **`WobbleSqrt`** — the sieve's Möbius-signed rounding over the primes up to
`√N`, less its smooth part, stays within `C · √N · log N`. Nothing tried so far
bounds it. The measurements say the net rounding alone is larger than chance
(unit 0499) and remembers the primes before it; the bound needs the smooth part
and the roundings together.

Checked 2026-11-26 against the source: every theorem above opened, and
`#print axioms` on `RH_iff_cells`, `one_chain`, `spiralLink_iff_wobble`,
`resid_step`, `resid_of_wobble`, `stencilR_abs_le`, `cells_of_schoenfeldWeak`
reads `propext, Classical.choice, Quot.sound`. Three lines of the first draft
were wrong and are corrected: units 0475 and R13 were merged, unit 0504 was read
as the wobble, and unit 0499 was read as cancellation.
