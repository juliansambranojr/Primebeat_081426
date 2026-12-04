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

### T7 The named F and the margin of one band — PROVED (unit 0688: `BandTrunc.bandLo_nonneg`, `bandLo_le_bandHi`, `bandHi_eq_bandLo_succ`, `signChanges_of_marginAt`; `StmtBandMarginAt` is a statement, proved for no band)

Written 2026-12-01 on Julian's target "Prove StmtBandMargin for one named F". Read first, as he asked: unit 0554
ran Gram's law and Rosser's rule with mpmath's `siegelz` to height 1420 and holds no formula; unit 0577 and
`heatflow.md` name the Riemann–Siegel sum as the moving sediment, a term entering at each `t = 2πn²`, and hold no
formula; `stencil.md` S14 holds the same run and Conrey's identity through the Riemann–Siegel integral, with no
truncation of `Z`. None defines the truncation in Lean.

    Objects.   `Stage3.phaseTheta` (the continuous phase, `Stirling.lean`), `Complex.Gammaℝ`, `BandMargin.lineRe`,
               `LineCount.allCount`, `LineCount.lineCount`. The connection to the statement the rung targets:
               `BandMargin.StmtBandMargin` takes any `F`; `bandF M` is the `F` named here, band by band.
    Sizes.     Definitions and one composition; no bound. Measured, exploratory (`band.py 8 c0`, session scratchpad):
               in bands 1 to 8 `zTrunc` has zeta's zero count in every band and the least margin at an extremum is
               158.785. By hand: `bandLo 1 = 2π = 6.283`, `bandHi 1 = 8π = 25.133 = bandLo 2`.
    Regime.    B1: the run lies in `(bandLo M, bandHi M]`.  B2: `bandF M` changes sign between consecutive points.
               B3: the margin at every point.  B4: the band's zero count is at most `k`.
    Defs.      bandLo (M : ℕ) : ℝ := 2 * Real.pi * (M : ℝ) ^ 2
               bandHi (M : ℕ) : ℝ := 2 * Real.pi * ((M : ℝ) + 1) ^ 2
               mainSum (M : ℕ) (t : ℝ) : ℝ := 2 * ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta t - t * Real.log n)
               roundP (M : ℕ) (t : ℝ) : ℝ := Real.sqrt (t / (2 * Real.pi)) - M
               c0 (p : ℝ) : ℝ := Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16)) / Real.cos (2 * Real.pi * p)
               roundTerm (M : ℕ) (t : ℝ) : ℝ := (-1 : ℝ) ^ (M + 1) * (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) * c0 (roundP M t)
               zTrunc (M : ℕ) (t : ℝ) : ℝ := mainSum M t + roundTerm M t
               bandF (M : ℕ) (t : ℝ) : ℝ := ‖Gammaℝ (1 / 2 + t * I)‖ * zTrunc M t
               StmtBandMarginAt (M : ℕ) : Prop := the run of B1 to B4, as in the module
    Theorems.  bandLo_nonneg — (none) — 0 ≤ bandLo M
               bandLo_le_bandHi — (none) — bandLo M ≤ bandHi M
               bandHi_eq_bandLo_succ — (none) — bandHi M = bandLo (M + 1)
               signChanges_of_marginAt — StmtBandMarginAt M — the run with the sign changes of
                 `(completedRiemannZeta (1 / 2 + t * I)).re`, the band's count `≤ k`, and `(k : ℤ) ≤ lineCount (bandHi M)`
    Composes.  `BandMargin.signChange_of_margin`, `LineCount.signChanges_le_line_count`.
    Module.    `lean_stage3/Stage3/BandTrunc.lean`, namespace `BandTrunc`, imports `Stage3.BandMargin`; slug `t7`;
               pinned `bandHi_eq_bandLo_succ`, `signChanges_of_marginAt`.
    Open.      `StmtBandMarginAt M` for any `M`; and the band-relative count, the sign changes of a band against the
               zeros on the line with height above `bandLo M`, which adds the bands up to `StmtBandMargin`.

### T8 The polar form of the Gamma factor, and the line function through Hardy's function — PROVED (unit 0689: `BandPolar.gammaR_half_pos`, `gammaR_line_eq`, `gammaR_polar`, `lineRe_eq`)

    Objects.   `Complex.Gammaℝ`, `Stage3.phaseTheta`, `BandMargin.lineRe`, `completedRiemannZeta`.
               The connection: `BandTrunc.bandF M t = ‖Gammaℝ (1/2 + t i)‖ · zTrunc M t`, so `lineRe_eq` turns the margin
               of `StmtBandMarginAt` into `|Z(t) − zTrunc M t| < |zTrunc M t|`.
    Sizes.     Identities for every real `t`; no bound, no lost factor.
    Regime.    (none)
    Defs.      (none)
    Theorems.  gammaR_half_pos — (none) — ∃ c : ℝ, 0 < c ∧ Gammaℝ (1 / 2) = (c : ℂ)
               gammaR_line_eq — (none) — Gammaℝ (1 / 2 + t * I) = Gammaℝ (1 / 2) * exp (I * ∫ u in (0 : ℝ)..t, logDeriv Gammaℝ (1 / 2 + u * I))
               gammaR_polar — (none) — Gammaℝ (1 / 2 + t * I) = (‖Gammaℝ (1 / 2 + t * I)‖ : ℂ) * exp (I * (Stage3.phaseTheta t : ℂ))
               lineRe_eq — (none) — BandMargin.lineRe t = ‖Gammaℝ (1 / 2 + t * I)‖ * (exp (I * (Stage3.phaseTheta t : ℂ)) * riemannZeta (1 / 2 + t * I)).re
    Composes.  `LevinsonSize.gamma_part_eq`, `LevinsonTurn.hasDerivAt_line_comp`, `LevinsonTurn.continuous_line`,
               `LevinsonLine.line_facts`, `Stage3.differentiableAt_gammaR`, `Stage3.logDeriv_gammaR_comp_continuous`,
               `Stage3.completed_eq_gammaR_mul_zeta'`, `Stage3.phaseTheta_zero`.
    Module.    `lean_stage3/Stage3/BandPolar.lean`, namespace `BandPolar`, imports `Stage3.LevinsonSize`, `Stage3.BandTrunc`;
               slug `t8`; pinned `gammaR_polar`, `lineRe_eq`.
    Open.      none

### T9 A test of the objects at one point: band 1 at height 18 — PROVED (unit 0690: `BandPoint18.cos_theta_18`, `roundTerm_one_18_pos`, `one_le_abs_zTrunc_one_18`)

    Objects.   `BandTrunc.zTrunc`, `roundTerm`, `Stage3.phaseTheta`, `SignData.p18_zeta`, `SignData.sign_18`.
    Sizes.     `Re ζ ≥ 2` and `‖ζ‖ ≤ 11/4` from the ball; the cosine is at least `8/11`; the rounding term is positive.
               One point of one band, its phase from a certified ball. A test; no part of the statement for every `M`.
    Regime.    (none)
    Defs.      (none)
    Theorems.  cos_theta_18 — (none) — (7 / 10 : ℝ) ≤ Real.cos (Stage3.phaseTheta 18)
               roundTerm_one_18_pos — (none) — 0 < BandTrunc.roundTerm 1 18
               one_le_abs_zTrunc_one_18 — (none) — 1 ≤ |BandTrunc.zTrunc 1 18|
    Composes.  `BandPolar.gammaR_polar`, `SignData.p18_zeta`, `SignData.sign_18`, `HardyZ.xi_line_real`.
    Module.    `lean_stage3/Stage3/BandPoint18.lean`, namespace `BandPoint18`, imports `Stage3.BandPolar`,
               `Stage3.SignDataPt18`; slug `t9`; pinned `one_le_abs_zTrunc_one_18`.
    Open.      none; the module is a test.

### T10 The truncation at its extrema, for every M — PROVED as far as it goes (unit 0691: `BandExtrema.hasDerivAt_phaseTheta`, `hasDerivAt_mainSum`, `hasDerivAt_roundTerm`, `extremum_eq`, `extremum_identity`, `abs_zTrunc_ge_at_extremum`, `abs_Tc_le`, `abs_Ts_le`, `zTrunc_pos_of_tails`; the goal `hgoal` is OPEN)

    Objects.   `BandTrunc.zTrunc`, `mainSum`, `roundTerm`, `Stage3.phaseTheta`, `Stage3.phasePoint`. `φ_n = phaseTheta t − t·log n`,
               `ω_n = phasePoint t / 2 − log π / 2 − log n`, `θ' = ω_1`, `Tc`, `Ts` the cosine and sine sums over `n` from 2 to `M`.
    Sizes.     `extremum_identity` loses nothing. LOST FACTOR in `abs_Tc_le`: `|Tc| ≤ Σ_{2 ≤ n ≤ M} n^(−1/2)`, which is
               `0.7071 + 0.5774 = 1.2845` at `M = 3` and grows like `2√M`, against the `2·|Tc| < 2` that
               `zTrunc_pos_of_tails` needs. The route through sizes fails from `M = 3`; the signs of the terms are needed.
    Regime.    E1: 1 ≤ M.  E2: bandLo M < t.  E3: cos(2π·roundP M t) ≠ 0.  E4: deriv (zTrunc M) t = 0.
    Defs.      (none)
    Theorems.  the nine named above, statements as in the module header.
    Composes.  `Stage3.continuous_phasePoint`, `Stage3.intervalIntegrable_phasePoint`, `Finset.sum_Ioc_add_eq_sum_Icc`.
    Module.    `lean_stage3/Stage3/BandExtrema.lean`, namespace `BandExtrema`, imports `Stage3.BandTrunc`; slug `t10`;
               pinned `extremum_eq`, `extremum_identity`, `abs_zTrunc_ge_at_extremum`, `zTrunc_pos_of_tails`.
    Open.      `hgoal`, the hypothesis of `zTrunc_pos_of_tails`: `|θ'|·(|roundTerm M t| + 2·|Tc|) < 2·√(θ'² − (r'/2 − Ts)²)`.
               Mistakes on the way, kept: a first statement with the bound `(bandHi M)^(−3/4)` had no source for its
               exponent and was ended with `done` right after `unfold`, with no step taken; the extrema were taken as
               the rule though a band can hold one more zero than extrema.

### T11 The truncation where its sine sum is zero, for every M — PROVED as far as it goes (unit 0696: `BandAligned.sq_add_sq`, `double_sum_split`, `one_le_harmonic`, `log_le_harmonic`, `roundTerm_sq_le`, `log_sub_log_ge`, `abs_log_sub_log_ge`, `abs_integral_cos_le`, `abs_integral_pair_le`, `abs_integral_pairs_le`, `zTrunc_pos_of_pairs`; the goal `hgoal` is OPEN)

    Objects.   `BandTrunc.zTrunc`, `mainSum`, `roundTerm`, `bandLo`, `bandHi`, `Stage3.phaseTheta`. The pair sum: the sum
               over `m ≠ n ≤ M` of `(mn)^(−1/2)·cos(t·(log m − log n))`.
    Sizes.     The identities lose nothing and hold for any phases. `abs_integral_pairs_le` uses the integers: `m ≠ n`
               gives `|log m − log n| ≥ |m − n|/max m n`, so each pair's integral over the band is bounded.
               The rule fails the count from band 3 on (unit 0699).
    Regime.    A1: the sine sum is zero at `t`.  A2: bandLo M < t.  A3: 1 ≤ M.
    Defs.      (none)
    Theorems.  the eleven named above, statements as in the module header.
    Composes.  `log_add_one_le_harmonic`, `harmonic_eq_sum_Icc`, `intervalIntegral.integral_comp_mul_right`,
               `integral_cos`, `intervalIntegral.integral_finsetSum`, `Real.log_le_sub_one_of_pos`.
    Module.    `lean_stage3/Stage3/BandAligned.lean`, namespace `BandAligned`, imports `Stage3.BandTrunc`; slug `t11`;
               pinned `sq_add_sq`, `abs_integral_pairs_le`, `zTrunc_pos_of_pairs`.
    Open.      `hgoal`, the hypothesis of `zTrunc_pos_of_pairs`: `(roundTerm M t)²/4 − Σ 1/m < the pair sum`.
               Mistake kept: I listed four steps as the fix for the open goal before trying them; three rewrote it.

### T12 Sums over points, the reflected weights, and the extrema between zeros — PROVED as far as it goes (unit 0697: `BandPoints.two_sin_mul_sum_cos`, `abs_sum_cos_le`, `abs_sum_points_pairs_le`, `weight_reflected_lt`, `extremum_between_zeros`)

    Objects.   The pair sum of T11; `Complex.Gammaℝ`; `BandTrunc.zTrunc`.
    Sizes.     `abs_sum_points_pairs_le` does not grow with the number of points `J`. `weight_reflected_lt` uses
               `n² ≤ M² < t/2π`. No bound by sizes follows either.
    Regime.    P1: equally spaced heights `t₀ + j·δ`.  P2: 1 ≤ n ≤ M, bandLo M < t, 1/2 < σ.
    Defs.      (none)
    Theorems.  the five named above, statements as in the module header.
    Composes.  `Real.sin_sub_sin`, `Real.rpow_lt_rpow_of_neg`, `exists_deriv_eq_zero`.
    Module.    `lean_stage3/Stage3/BandPoints.lean`, namespace `BandPoints`, imports `Stage3.BandExtrema`; slug `t12`;
               pinned `abs_sum_points_pairs_le`, `weight_reflected_lt`, `extremum_between_zeros`.
    Open.      For `Re s > 1/2` and `Im s` in band `M`: `Σ_{n ≤ M} n^(−s) + Gammaℝ (1 − s) / Gammaℝ s · Σ_{n ≤ M} n^(s−1) ≠ 0`.
               Stopped after one step, `weight_reflected_lt`; it is not a theorem of the module.

### T13 The truncation at the two ends of its band — PROVED as far as it goes (unit 0698: `BandEnds.roundP_bandLo`, `roundP_bandHi`, `c0_zero`, `c0_one`, `roundTerm_bandLo`, `roundTerm_bandHi`, `zTrunc_bandLo_eq`, `zTrunc_bandHi_eq`)

    Objects.   `BandTrunc.zTrunc`, `roundTerm`, `roundP`, `c0`, `bandLo`, `bandHi`.
    Sizes.     Identities. The integer `M` is used once: `√(M²) = M`, so the rounding is 0 and 1 at the ends.
               Measured (unit 0699): the extrema plus the two ends give a full run in bands 1 to 8.
    Regime.    (none beyond 1 ≤ M at the bottom)
    Defs.      (none)
    Theorems.  the eight named above, statements as in the module header.
    Composes.  `Real.sqrt_sq`, `Real.cos_two_pi`.
    Module.    `lean_stage3/Stage3/BandEnds.lean`, namespace `BandEnds`, imports `Stage3.BandExtrema`; slug `t13`;
               pinned `roundTerm_bandLo`, `roundTerm_bandHi`, `zTrunc_bandLo_eq`.
    Open.      `0 < |zTrunc M (bandLo M)|` and the same at the top: the main sum at the one height `2π·M²` against
               the fixed number `(−1)^(M+1)·M^(−1/2)·cos(π/8)`.

### T14 The top term at the bottom of its band, and its cancellation against the rounding term — PROVED as far as it goes (unit 0700: `BandTop.exp_phaseTheta`, `cos_phaseTheta_sub`, `im_stirMain3`, `log_one_sub_bounds`, `abs_sig3_le`, `top_term_cos`, `top_plus_round`, `zTrunc_bandLo_split`, `bracket_pos`)

    Objects.   `Stage3.phaseTheta`, `Stirling.logG`, `StirlingSeries.stirMain`, `sig3`, `SignData.zz`, `BandTrunc.zTrunc`,
               `roundTerm`, `bandLo`. The connection: `BandPolar.gammaR_polar` ties `phaseTheta` to `logG` up to turns.
    Sizes.     `|E| ≤ 1/bandLo M = 1/(2π·M²)`: the four parts of `E` are at most `1/8`, `3/16`, `1/4`, `2/5` over `t`,
               together `77/80` over `t`. Lost-factor check: none; the bound shrinks with `M`.
               By hand at `M = 1`: `t = 2π = 6.283`, so `|E| ≤ 0.1592`.
    Regime.    1 ≤ M.
    Defs.      (none)
    Theorems.  the nine named above, statements as in the module header. `bracket_pos` came second, in its own
               commit: `1 ≤ M`, `|E| ≤ 1/bandLo M` give `0 < 2·cos(π/8 − E) − cos(π/8)`.
    Composes.  `StirlingSeries.im_logG_ball`, `StirlingSeries.log_zz_eq`, `StirlingSeries.stirSum3_im`,
               `StirlingSeries.stirSum3_eq`, `StirlingSeries.norm_zz_ge`, `Stirling.exp_logG`,
               `Stage3.gammaR_eq_exp_mul`, `SignData.lineS_div_two`, `BandPolar.gammaR_polar`,
               `BandEnds.roundTerm_bandLo`, `Complex.norm_log_one_add_sub_self_le`, `Real.cos_add_nat_mul_pi`.
    Module.    `lean_stage3/Stage3/BandTop.lean`, namespace `BandTop`, imports `Stage3.BandEnds`, `Stage3.BandPolar`,
               `Stage3.StirlingSeriesPhase`; slug `t14`; pinned `cos_phaseTheta_sub`, `top_term_cos`,
               `top_plus_round`, `zTrunc_bandLo_split`, `bracket_pos`.
    Open.      `0 < |zTrunc (k+1) (bandLo (k+1))|`: the main sum over `n ≤ k` at the height `2π·(k+1)²`.
               Mistake kept: earlier replies took the size of the phase to be out of the tree's reach after opening
               only `re_digamma_sub_log_le` and `theta_sub_le_sharp'`; the Stirling series was in `StirlingSeriesPhase`.
               Mistake kept: unit 0700 first said the number left has "known sign and size". Only the size was
               proved then. Julian named it; `bracket_pos` proves the sign.

### T15 The main sum at the bottom of its band, term by term, and the join of the two ends — PROVED as far as it goes (unit 0701: `BandLow.phase_bandLo`, `ends_join`, `low_term_cos`, `lowR_zero`, `lowR_nonneg`, `zTrunc_bandLo_alt`)

    Objects.   `Stage3.phaseTheta`, `BandTrunc.zTrunc`, `mainSum`, `bandLo`, `bandHi`, and the new `BandLow.lowR`.
    Sizes.     `|E| ≤ 1/bandLo M`, the same `E` for every term. `lowR M k` starts at `2π·k³/(3M)`.
               `ends_join` loses nothing that grows with `M`: its bound is `2·(M+1)^(−1/2)/(2π·(M+1)²)`.
    Regime.    1 ≤ M; k < M. `ends_join` holds for every M.
    Defs.      `lowR M k = bandLo M·(−log(1 − k/M) − k/M − (k/M)²/2)`.
    Theorems.  the six named above, statements as in the module header.
    Composes.  `BandTop.cos_phaseTheta_sub`, `BandTop.im_stirMain3`, `BandTop.log_one_sub_bounds`,
               `BandTop.abs_sig3_le`, `BandTop.zTrunc_bandLo_split`, `StirlingSeries.im_logG_ball`,
               `BandEnds.zTrunc_bandHi_eq`, `BandEnds.zTrunc_bandLo_eq`, `BandTrunc.bandHi_eq_bandLo_succ`,
               `Real.abs_cos_sub_cos_le`, `Real.cos_sub_nat_mul_two_pi`, `Real.cos_add_nat_mul_pi`,
               `Finset.sum_Ico_reflect`, `Real.hasSum_pow_div_log_of_abs_lt_one`.
    Module.    `lean_stage3/Stage3/BandLow.lean`, namespace `BandLow`, imports `Stage3.BandTop`; slug `t15`;
               pinned `phase_bandLo`, `ends_join`, `low_term_cos`, `zTrunc_bandLo_alt`.
    Open.      `0 < |zTrunc M (bandLo M)|`: the sum over `k < M` of `(−1)^k·(M − k)^(−1/2)·cos(π/8 − E − lowR M k)`.
               The top end of band `M`: it follows from the bottom end of band `M+1` only where that one is above
               the bound of `ends_join`.
               The extrema (`hgoal` of `BandExtrema.zTrunc_pos_of_tails`): no step in this block.
               The other half of the margin: the tree holds `ZetaEM.zeta_eq_em` (a sum to any `N` with
               Euler–Maclaurin terms) and `ApproxShift.approxFE` (a product of two zetas); a grep of `map/ALL.md`
               found no formula for zeta with a sum of length `M` at height `2π·M²`. No step in this block.
    Sources.   Opened 2026-12-02, for item 3 (the bottom end), before any proof.
               Elkies, Math 259, "Exponential sums III: the van der Corput inequalities"
               (people.math.harvard.edu/~elkies/M259.06/vdc.pdf, text read with pdftotext). It states three
               inequalities for `S = Σ_{n=1..N} e(f(n))`. I (Kuzmin): `f'` monotonic and continuous with
               `‖f'(x)‖ > λ1` on `[1, N]` gives `S ≪ 1/λ1`. II: `cλ2 < f'' < Cλ2` gives
               `S ≪ N·λ2^(1/2) + λ2^(−1/2)`. III: `cλ3 < f''' < Cλ3` gives `S ≪ N·λ3^(1/6) + N^(1/2)·λ3^(−1/6)`.
               Each is an upper bound with an unnamed constant. The notes state no lower bound for a sum.
               Item 3 needs a lower bound on the sum of `zTrunc_bandLo_alt`. No opened source gives one.
               Not opened: Titchmarsh ch. 5, Graham–Kolesnik ch. 2. Not confirmed: arXiv 2610.03728 (the fetch
               gave its abstract only; an agent's summary of the rest is no reading).
               Support and limit, from unit 0699 (`ends_nomask_M8.json`, key `zTrunc_at_bandLo`): the value at the
               bottom of bands 1 to 8 reads −0.92641, 0.15904, −0.23301, 2.20993, −0.83671, −3.87404, 4.08952,
               0.62769. A run, eight bands, no bound.

### T16 A zero of the table, carried down the doublings — PROVED (unit 0702: `ZeroInherit.resid_double`, `resid_doublings`, `zero_inherits`, with `tableFrom_diff`, `rowN_eq`, `piRow_nat`)

Written 2026-12-03 on Julian's "if the table four zeros is at the upstream of the integers it must contribute a bound of
some sort or at least a property of inheritance to the lower rows", then "Ok add it to lean".

    Objects.   `Construction.tableFrom`, `TableRoute.rowN`, `HalfSieve.resid`, `HalfSieve.wobble`, `Stage3.Li`.
               `R(m) = resid (2^m)`, `W(m) = wobble (2^m)`, `c_k = (−1)^k·C(d+1, k)`, `L(r,d) = Σ_{k ≤ d+1} c_k·Li(2^(r−k))`.
               The rows below a zero are the rows `2r, 4r, …`: `HalfSieve.resid_step` is the tree's one exact link from
               row `m` to a later row, `2m`, where `√(2^(2m)) = 2^m`. The Pascal recurrence brings in a new row each step.
    Sizes.     Identities; no bound is taken and no factor is lost. Measured, exploratory (unit 0702, `run/inherit.log`):
               the carried term `L` stays fixed while the residual cell grows with the rows; at (20,6), `L = 453.43`,
               the residual cell on rows 26..40 is −90274.70 and on rows 52..80 is 1.5471·10¹⁰; at each depth the
               residual cell is almost all the new wobble cell. By hand at (4,1): `P = 6, 4, 2` at rows 4, 3, 2, and
               `6 − 2·4 + 2 = 0`.
    Regime.    Z1: `d + 2 ≤ r` (every row `r − k` is at least 1).  Z2: `tableFrom rowN r d = 0`.  D1: `1 ≤ m`.
    Defs.      piRow (m : ℤ) : ℤ := (Nat.primeCounting ⌊(2 : ℝ) ^ (m : ℝ)⌋₊ : ℤ)
    Theorems.  tableFrom_diff — (none) — tableFrom (fun m => P m - P (m - 1)) r d = tableFrom P r (d + 1)
               rowN_eq — (none) — TableRoute.rowN m = piRow m - piRow (m - 1)
               piRow_nat — (none) — piRow (n : ℤ) = (Nat.primeCounting (2 ^ n) : ℤ)
               resid_double — D1 — resid (2 ^ (2 * m)) = resid (2 ^ m) - wobble (2 ^ (2 * m))
               resid_doublings — D1 — resid (2 ^ (2 ^ j * m)) = resid (2 ^ m) - ∑ i ∈ Icc 1 j, wobble (2 ^ (2 ^ i * m))
               zero_inherits — Z1, Z2 — ∀ j, ∑ k ∈ range (d + 2), c_k * resid (2 ^ (2 ^ j * (r - k)))
                 = -(∑ k ∈ range (d + 2), c_k * Li ((2 ^ (r - k) : ℕ) : ℝ))
                   - ∑ i ∈ Icc 1 j, ∑ k ∈ range (d + 2), c_k * wobble (2 ^ (2 ^ i * (r - k)))
    Composes.  `HalfSieve.resid_step {N : ℕ} (hN : 2 ≤ N) : resid N = resid (Nat.sqrt N) - wobble N`;
               `Zeros.tableFrom_eq_stencil (N : ℤ → ℤ) (r : ℤ) (d : ℕ) : Construction.tableFrom N r d = stencil d (fun k => N (r - k))`;
               `Zeros.stencil (N : ℕ) (g : ℕ → ℤ) : ℤ := ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (N.choose k) * g k`;
               `Nat.sqrt_eq' (n : ℕ) : sqrt (n ^ 2) = n`; `Finset.sum_Icc_succ_top {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → M)`,
               the additive form of `prod_Icc_succ_top`; `Nat.floor_natCast (n : ℕ) : ⌊(n : R)⌋₊ = n`;
               `Real.rpow_natCast (x : ℝ) (n : ℕ) : x ^ (n : ℝ) = x ^ n`.
    Module.    `lean_stage3/Stage3/ZeroInherit.lean`, namespace `ZeroInherit`, imports `Stage3.HalfSieve`, `Stage3.TableRoute`,
               `Stage3.TablePort.ZerosStencil`; slug `t16`; pinned `resid_double`, `resid_doublings`, `zero_inherits`.
    Open.      The wobble cells, `Σ_k c_k·W(2^i·(r − k))`: the identity bounds the residual cells below a zero only through
               them, which is `WobbleSqrt` (T5). The zero (2,1): its window reads row 0, where `2^0 = 1` and
               `resid_step` needs `N ≥ 2`.

### T17 The sieve's roundings, squared down a doubling — PROVED (unit 0703: `RoundSquare.rounding_double`, `sieve_term_double`, with `fract_nat_div`, `pow_two_mod_sq`, `smallPrimes_double`)

Written 2026-12-03 on Julian's "Ok, so if the four zeros create this inheritance then what is the next inheritance?",
then "Yes ass the lean lemma".

    Objects.   `SieveExact.smallPrimes`, `SieveExact.netRounding`, `Int.fract`. A term of `netRounding N` is
               `(−1)^|T|·fract(N/∏T)` for `T ⊆ smallPrimes N`. At `N = 2^n` the rounding is `(2^n mod q)/q`, `q = ∏T`.
    Sizes.     Identities; no bound is taken and no factor is lost. The step that reads the wobble at row `4m` from
               row `2m` is the map `x ↦ fract(q·x²)` on each term; the terms with a prime in `(2^m, 2^(2m)]` are new
               at row `4m` and have no term above them. Unit 0588: splitting the wobble into parts loses a factor.
    Regime.    Q1: `0 < q`.  S1: `T ⊆ smallPrimes (2 ^ (2 * m))`.
    Theorems.  fract_nat_div — Q1 — fract ((a : ℚ) / q) = ((a % q : ℕ) : ℚ) / q
               pow_two_mod_sq — (none) — 2 ^ (2 * k) % q = (2 ^ k % q) ^ 2 % q
               rounding_double — Q1 — fract ((2 ^ (2 * k) : ℕ) / q) = fract (q * (fract ((2 ^ k : ℕ) / q)) ^ 2)
               smallPrimes_double — (none) — smallPrimes (2 ^ (2 * m)) ⊆ smallPrimes (2 ^ (2 * (2 * m)))
               sieve_term_double — S1 — T ⊆ smallPrimes (2 ^ (2 * (2 * m))) ∧
                 fract ((2 ^ (2 * (2 * m)) : ℕ) / ∏ T) = fract (∏ T * (fract ((2 ^ (2 * m) : ℕ) / ∏ T)) ^ 2)
    Composes.  `Nat.div_add_mod (m k : ℕ) : k * (m / k) + m % k = m`; `Int.fract_natCast_add (n : ℕ) (a : R)`;
               `Int.fract_eq_self : fract a = a ↔ 0 ≤ a ∧ a < 1`; `Nat.mod_lt`; `Nat.pow_mod (a b n : ℕ) :
               a ^ b % n = (a % n) ^ b % n`; `Nat.sqrt_le_sqrt (h : m ≤ n) : sqrt m ≤ sqrt n`;
               `Finset.prod_pos`; `Nat.Prime.pos`.
    Module.    `lean_stage3/Stage3/RoundSquare.lean`, namespace `RoundSquare`, imports `Stage3.HalfSieve`; slug `t17`;
               pinned `rounding_double`, `sieve_term_double`.
    Open.      The sum: `netRounding (2^(4m))` is the squared terms of row `2m` plus the terms whose sets hold a prime
               in `(2^m, 2^(2m)]`. A bound on either part, or on the wobble, is `WobbleSqrt` (T5).

### T18 Each rounding of the sieve, repeating down the rows — PROVED (unit 0704: `RoundPeriod.rounding_period`, `rounding_even`, `sieve_term_period`, with `rounding_shift`, `rounding_totient`, `coprime_prod`)

Written 2026-12-03 on Julian's "Is there another inheritance after that?", then "Write it please".

    Objects.   `SieveExact.smallPrimes`, `Int.fract`, `orderOf (2 : ZMod q)`, `Nat.totient`. The one-row step is in the
               tree already: `Saddle.fold_rounding` reads fract(2N/d) from fract(N/d); T17 is that step `n` times.
    Sizes.     Identities; no bound is taken and no factor is lost. For `q` prime to 2 the term over `q` takes at most
               `L` values down the rows, `L` the order of 2 mod `q`, `L ≤ φ(q)`. The sum mixes the periods of every
               `∏T`, and new primes join the sieve as the rows grow.
    Regime.    Q1: `0 < q`.  C1: `Nat.Coprime 2 q`.  P1: `2 ^ L % q = 1 % q`.  S1: `T ⊆ smallPrimes N`.  S2: `2 ∉ T`.
    Theorems.  rounding_shift — Q1, P1 — fract ((2 ^ (n + L) : ℕ) / q) = fract ((2 ^ n : ℕ) / q)
               rounding_period — Q1, C1 — 1 ≤ orderOf (2 : ZMod q) ∧
                 fract ((2 ^ (n + orderOf (2 : ZMod q)) : ℕ) / q) = fract ((2 ^ n : ℕ) / q)
               rounding_totient — Q1, C1 — 1 ≤ φ q ∧ fract ((2 ^ (n + φ q) : ℕ) / q) = fract ((2 ^ n : ℕ) / q)
               rounding_even — (none) — fract ((2 ^ (n + 1) : ℕ) / (2 * q : ℕ)) = fract ((2 ^ n : ℕ) / q)
               coprime_prod — S1, S2 — Nat.Coprime 2 (∏ p ∈ T, p)
               sieve_term_period — S1, S2 — 1 ≤ orderOf (2 : ZMod (∏ T)) ∧
                 fract ((2 ^ (n + orderOf (2 : ZMod (∏ T))) : ℕ) / ∏ T) = fract ((2 ^ n : ℕ) / ∏ T)
    Composes.  `RoundSquare.fract_nat_div`; `Nat.mul_mod : ∀ (a b n : ℕ), a * b % n = a % n * (b % n) % n`;
               `ZMod.unitOfCoprime : {n : ℕ} → (x : ℕ) → x.Coprime n → (ZMod n)ˣ`;
               `orderOf_units : orderOf ↑y = orderOf y`; `orderOf_pos [LeftCancelMonoid G] [Finite G] (x : G) : 0 < orderOf x`;
               `ZMod.natCast_eq_natCast_iff' : ∀ (a b c : ℕ), ↑a = ↑b ↔ a % c = b % c`;
               `pow_orderOf_eq_one (x : G) : x ^ orderOf x = 1`; `Nat.totient_pos : 0 < n.totient ↔ 0 < n`;
               `Nat.ModEq.pow_totient : x.Coprime n → x ^ n.totient ≡ 1 [MOD n]`;
               `Nat.Coprime.prod_right : (∀ i ∈ t, x.Coprime (s i)) → x.Coprime (∏ i ∈ t, s i)`;
               `Nat.coprime_primes : Nat.Prime p → Nat.Prime q → (p.Coprime q ↔ p ≠ q)`.
    Module.    `lean_stage3/Stage3/RoundPeriod.lean`, namespace `RoundPeriod`, imports `Stage3.RoundSquare`; slug `t18`;
               pinned `rounding_period`, `rounding_even`, `sieve_term_period`.
    Open.      The sum: the periods of the sets `T` differ, and the sets change as the rows grow. A bound on the wobble
               is `WobbleSqrt` (T5).

### T19 A zero-free half-plane gives the rows from below — PROVED (unit 0705: `RowsHalfPlane.rowsLower_of_zeroFree`, `rowsLower_of_sevenEighths`, with `pi_bound_no_log`, `rowsLower_of_piTheta`)

Written 2026-12-03 on Julian's "So did we prove the lemma in lean ?", then "Yes" to pinning it.

    Objects.   `TableLower.StmtRowsLower θ`, the hypothesis of `TableLandauClose.rh_of_table` for each θ in (1/2, 1)
               (`table_side.md` B7.3, line 1189). `Abscissa.StmtZeroFreeRight B`. `CellResidual.resid`, `cellResid`.
    Sizes.     The π bound at B carries `log² x`; it is spent as `x^(θ'−B)` for any θ' > B, so the result holds for
               θ' > B and not at B. No factor grows with the row.
    Regime.    Z1: `StmtZeroFreeRight B`.  Z2: `1/2 ≤ B`.  Z3: `B < 1`.  Z4: `B < θ'`.
               O1: `∀ s, 7/8 < s.re → riemannZeta s ≠ 0`.  O2: `7/8 < θ'`.
    Theorems.  pi_bound_no_log — θ < θ', StmtSchoenfeldWeakTheta θ C 2 x₀ π Li —
                 ∃ K X, 0 ≤ K ∧ 1 ≤ X ∧ ∀ x ≥ X, |π x − Li x| ≤ K x^θ'
               rowsLower_of_piTheta — 0 ≤ θ, θ < θ', the same π bound — StmtRowsLower θ'
               rowsLower_of_zeroFree — Z1, Z2, Z3, Z4 — StmtRowsLower θ'
               rowsLower_of_sevenEighths — O1, O2 — StmtRowsLower θ'
    Composes.  `ThetaPi.schoenfeldWeakTheta_of_zeroFree : StmtZeroFreeRight θ → 1/2 ≤ θ → θ < 1 →
                 ∃ C > 0, ∃ x₀, StmtSchoenfeldWeakTheta θ C 2 x₀ π Li`;
               `TableLower.cellResid_zero : cellResid a r 0 = resid a r − resid a (r − 1)`;
               `isLittleO_log_rpow_atTop`; `pow_unbounded_of_one_lt`; `Real.rpow_le_rpow_of_exponent_le`;
               `Real.mul_rpow`; `Real.rpow_mul`; `Real.rpow_add`.
    Module.    `lean_stage3/Stage3/RowsHalfPlane.lean`, namespace `RowsHalfPlane`, imports `Stage3.ThetaPi`,
               `Stage3.TableLower`; slug `t19`; pinned `rowsLower_of_zeroFree`, `rowsLower_of_sevenEighths`.
    Outside.   O1 is the statement of OpenAI's `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`
               (openai-math commit 3344da599). Its proof is not in this tree. A rebuild on this machine on
               2026-12-03 failed in the rellich-kondrachov dependency, so it was not checked here.
    Open.      `StmtRowsLower θ` for θ in (1/2, 7/8]. Liu's half-plane at 0.874957 (arXiv 2610.12234) was not opened.

### T20 One step for all the old terms, and the tower of steps — PROVED (unit 0707: `RowPattern.pattern_and_slack`, `step_dvd_rows`, `slack_split`, `mid_repeat`, `tower_step`, with `term_repeat`, `pattern_step`, `step_dvd`, `step_exists`, `shift_of_dvd`)

Written 2026-12-03 on Julian's "Ok then what come after pattern and slack what gets inherited after that?", then "Yes".
`pattern_and_slack` was proved earlier the same day in a scratch file (`analysis/2026-12-03/scratchpad/ScratchAlpoge.lean`).

    Objects.   `SieveExact.netRounding`, `SieveExact.smallPrimes`, `Int.fract`, `orderOf (2 : ZMod q)`.
               `oddCore P = ∏ (P.erase 2)`; `step P = orderOf (2 : ZMod (oddCore P))`.
               `newTerms P N`: the terms of `netRounding N` whose set holds a prime outside `P`.
               `midTerms P Q N`: the terms whose set lies in `Q` and holds a prime outside `P`.
    Sizes.     Identities; no bound is taken and no factor is lost. Measured earlier the same day (exploratory,
               `analysis/2026-12-03/scratchpad/share/`): the step of row 6 is 12, of row 8 is 60, of row 10 is 27720;
               each divides the next. The pattern's share of the sum falls from −7.5e-4 at row 18 to −8.2e-15 at row 54.
    Regime.    N1: `1 ≤ n`.  N2: `n ≤ n'`.  N3: `step (row n) ∣ n' + k·step (row n') − n`.  P1: `P ⊆ Q`.
               Q1: `∀ p ∈ Q, p.Prime`.  M1: `1 ≤ m`.  M2: `Q ⊆ smallPrimes (2 ^ m)`.
    Theorems.  pattern_step — N1 — netRounding (2^(n + k·D)) = netRounding (2^n) + newTerms P (2^(n + k·D)),
                 P = smallPrimes (2^n), D = step P
               pattern_and_slack — N1 — ∃ D, 1 ≤ D ∧ ∀ k, the same
               step_dvd — Q1, P1 — step P ∣ step Q
               step_dvd_rows — N2 — step (smallPrimes (2^n)) ∣ step (smallPrimes (2^n'))
               slack_split — P1 — newTerms P N = midTerms P Q N + newTerms Q N
               mid_repeat — Q1, M1, M2 — midTerms P Q (2^(m + k·step Q)) = midTerms P Q (2^m)
               tower_step — N1, N2, N3 — netRounding (2^(n' + k·D')) = netRounding (2^n)
                 + midTerms (row n) (row n') (2^n') + newTerms (row n') (2^(n' + k·D')), D' = step (row n')
    Composes.  `RoundPeriod.rounding_shift`, `RoundPeriod.rounding_even`, `RoundPeriod.rounding_period`;
               `Nat.ModEq.of_dvd`; `orderOf_dvd_of_pow_eq_one`; `ZMod.natCast_eq_natCast_iff`;
               `Finset.prod_dvd_prod_of_subset`; `Finset.sum_filter_add_sum_filter_not`; `Finset.filter_filter`.
    Module.    `lean_stage3/Stage3/RowTower.lean`, namespace `RowPattern`, imports `Stage3.RoundPeriod`; slug `t20`;
               pinned `pattern_and_slack`, `step_dvd_rows`, `slack_split`, `mid_repeat`, `tower_step`.
    Open.      The top slack, `newTerms` over the newest row, carries almost all of `netRounding` at rows 18 to 54;
               less the smooth part it is the wobble less a constant (`share/diff.log`), so a bound on it is the goal again.
               The goal stays `TableLower.StmtRowsLower θ` for θ in (1/2, 7/8].

### T21 The restoring force, capped: the goal of the table route — PROVED (unit 0708: `ForceCap.cap_iff_right`, `rowsLower_of_cap`, `cap_of_rowsLower`, `cap_half_iff_rh`, `cap_sevenEighths`, with `cap_iff_dist`, `zeroFree_of_cap`)

Written 2026-12-03 on Julian's "Bro gave you checked the restoring force?", then "Check and write".

    Objects.   `StencilWeil.restoringForce b ρ = |log‖b^ρ‖ − log‖b^(1−ρ)‖|` (`joints.md` T4), equal to
               `2·|Re ρ − 1/2|·log b` for `1 < b` (`restoringForce_eq`). `Kadiri.NontrivialZeros`, the zeros in
               `0 < Re s < 1`. `SpiralLink.mirrorZ`, the mirror `1 − conj ρ` of a zero, a zero with real part `1 − Re ρ`.
               `StmtForceCap b θ`: every nontrivial zero has force at most `(2θ − 1)·log b`.
    Sizes.     Equivalences; no factor. The cap at `θ` is a zero-free half-plane right of `θ`. The goal at `θ`
               gives the cap at `θ`; the cap at `θ` gives the goal at every `θ' > θ`.
    Regime.    B1: `1 < b`.  H1: `1/2 ≤ θ`.  H2: `θ < 1`.  H3: `θ < θ'`.  O1: `ζ s ≠ 0` for `7/8 < Re s`.
    Theorems.  cap_iff_dist — B1 — StmtForceCap b θ ↔ ∀ ρ, |Re ρ − 1/2| ≤ θ − 1/2
               cap_iff_right — B1 — StmtForceCap b θ ↔ ∀ ρ, Re ρ ≤ θ
               zeroFree_of_cap — B1, H1 — StmtForceCap b θ → StmtZeroFreeRight θ
               rowsLower_of_cap — B1, H1, H2, H3 — StmtForceCap b θ → TableLower.StmtRowsLower θ'
               cap_of_rowsLower — B1, H1, H2 — TableLower.StmtRowsLower θ → StmtForceCap b θ
               cap_half_iff_rh — B1 — StmtForceCap b (1/2) ↔ RiemannHypothesis
               cap_sevenEighths — B1, O1 — StmtForceCap b (7/8)
    Composes.  `StencilWeil.restoringForce_eq`; `SpiralLink.mirrorZ_re`; `ClosedLoopJoin.rh_iff_re_half`;
               `RowsHalfPlane.rowsLower_of_zeroFree` (T19); `TableLower.piLower_of_rowsLower`;
               `TableLandauClose.stmtLandauPi`; `Kadiri.nontrivialZero_ne_one`; `riemannZeta_ne_zero_of_one_le_re`.
    Module.    `lean_stage3/Stage3/ForceCap.lean`, namespace `ForceCap`, imports `Stage3.SpiralLink`,
               `Stage3.RowsHalfPlane`, `Stage3.TableLandauClose`; slug `t21`; pinned `cap_iff_right`,
               `rowsLower_of_cap`, `cap_of_rowsLower`, `cap_half_iff_rh`, `cap_sevenEighths`.
    Open.      A cap below `(3/4)·log b` at any base, the goal on (1/2, 7/8]. The reason the closed loop gives for
               the force (`closedloop.md` J2: the integers force the offset 0.5 at every doubling) is not a Lean
               argument that reaches the zeros.

### T22 The one-row recursion: the open leaf of the table route — PROVED (unit 0709: `RowRecursion.rowsLower_of_recursion`, `rh_of_recursion`, `recursion_of_rh`, `rh_iff_recursion`, `recursion_sevenEighths`, with `cell_one_eq`, `recursion_of_zeroFree`)

Written 2026-12-03 on Julian's "So then what are we trying to bound? Cause it makes perfect sense to me that it's
bounded by what came before", then "Yes" to writing the block.

    Objects.   `CellResidual.cellResid a r d`, the cell `(r, d)` on the ladder at `a`, the stencil of order `d + 1`
               on `resid a`. The depth-1 cell is the depth-0 cell less the depth-0 cell of the row before.
               `StmtRowRecursion θ`: ∃ C r₀, every ladder `1 ≤ a ≤ 2` has
               `cellResid a r 1 ≥ −(2^θ − 1)·C·2^((r − 1)θ)` for `r₀ < r`.
    Sizes.     No factor. From the first rung `r₁ = max r₀ 2` the depth-0 cell is at least `−C'·2^(r₁θ)` with
               `C' = max C 0` raised to cover `CellResidual.base_bound` at `r₁` and `r₁ − 1`; each row multiplies
               the floor by `2^θ`, since `2^(rθ) + (2^θ − 1)·2^(rθ) = 2^((r+1)θ)`. Right of a zero-free half-plane,
               `|resid a m| ≤ K·2^θ·2^(mθ)` (T19's `hres`), so the depth-1 cell is at least `−4K·2^θ·2^(rθ)`.
    Regime.    Q0: `0 < θ`.  Q1: `1/2 < θ`.  Q2: `θ < 1`.  Z1: `StmtZeroFreeRight B`, `1/2 ≤ B < 1`, `B < θ`.
               O1: `ζ s ≠ 0` for `7/8 < Re s`.
    Theorems.  cell_one_eq — (none) — cellResid a r 1 = cellResid a r 0 − cellResid a (r − 1) 0
               rowsLower_of_recursion — Q0 — StmtRowRecursion θ → TableLower.StmtRowsLower θ
               rh_of_recursion — (none) — (∀ θ, Q1 → Q2 → StmtRowRecursion θ) → RiemannHypothesis
               recursion_of_zeroFree — Z1 — StmtRowRecursion θ
               recursion_of_rh — Q1 — RiemannHypothesis → StmtRowRecursion θ
               rh_iff_recursion — (none) — RiemannHypothesis ↔ ∀ θ, Q1 → Q2 → StmtRowRecursion θ
               recursion_sevenEighths — O1, 7/8 < θ — StmtRowRecursion θ
    Composes.  `CellResidual.base_bound`; `stencilR`; `TableLandauClose.rh_of_table`;
               `RowsHalfPlane.pi_bound_no_log`; `schoenfeldWeakTheta_of_zeroFree`; `ForceCap.cap_half_iff_rh`;
               `ForceCap.zeroFree_of_cap`.
    Module.    `lean_stage3/Stage3/RowRecursion.lean`, namespace `RowRecursion`, imports `Stage3.ForceCap`; slug
               `t22`; pinned `rowsLower_of_recursion`, `rh_of_recursion`, `recursion_of_rh`, `rh_iff_recursion`,
               `recursion_sevenEighths`.
    Open.      `StmtRowRecursion θ` for θ in (1/2, 7/8]: the depth-1 cell bounded below by the row before.

### T23 The band margin gives RH, simple zeros and WobbleSqrt — PROVED (unit 0710: `ChainHalfZeros.wobble_eq`, `psi_half_step`, `signChanges_set`, `bandMargin_counts`, `bandMargin_simple`, `chain`, with `bandMargin_simple_pos`)

Written 2026-12-03 on Julian's "So fuckign prove the whole chain you laid out the last message now in lean !".

    Objects.   `HalfSieve.wobble N`, the residual's change from `√N` to `N`. `efErr y T`, the error of
               `ExplicitLeft.explicit_formula_any` at `y`, height `T`. `BandMargin.StmtBandMargin` (T6).
    Sizes.     No factor. `k` strict sign changes of `lineRe` give `k` distinct zeros on the line up to `T'`; the
               margin's count `allCount T' ≤ k` then leaves no room for a second zero or a higher order.
    Regime.    H1: `2 ≤ N`.  H2: `256 ≤ x`, `2 ≤ T`.  M: `StmtBandMargin`.
    Theorems.  wobble_eq — H1 — wobble N = resid (Nat.sqrt N) − resid N
               psi_half_step — H2 — the ψ change from √x to x is the zeros' partial sum at x less at √x, within
                 efErr x T + efErr √x T
               signChanges_set — (none) — k strict sign changes up to T give k zeros in zerosUpTo T
               bandMargin_counts — M — past every height, lineCount T' = allCount T'
               bandMargin_simple — M — every nontrivial zero has order 1
               chain — M — RiemannHypothesis ∧ every zero simple ∧ HalfSieve.WobbleSqrt
    Composes.  `HalfSieve.resid_step`; `ExplicitLeft.explicit_formula_any`; `LineCount.strictSignChange_zero_on_line`,
               `signChanges_le_line_count`; `BandMargin.rh_of_bandMargin`, `wobbleSqrt_of_bandMargin`;
               `riemannZeta_order_conj`.
    Module.    `lean_stage3/Stage3/ChainHalfZeros.lean`, namespace `ChainHalfZeros`, imports `Stage3.BandMargin`,
               `Stage3.ExplicitLeft`; slug `t23`; pinned the six theorems above.
    Open.      `StmtBandMargin` itself.

### T24 The margin band by band, and the Riemann–Siegel bound with a run per band — PROVED (unit 0711: `BandAssembly.band_good`, `all_good`, `rh_of_bands`, `chain_bands`, `marginAt_of_run`, `chain_floor`, with `mem_slab`, `zerosUpTo_mono`, `allCount_sub`, `band_set`, `exists_band`)

Written 2026-12-03 on Julian's "Give me worn that fucking closes namdmargin simple then and don't jsut say it's hard or
nobody has. Thats why im fucking asking", then "Fucking write the lean"; the floor statements on his "Go" after
"that floor closes the chain.".

    Objects.   `BandTrunc.StmtBandMarginAt M` (T7), the margin of band `M` alone, `F = bandF M`. The slab of zeros
               with height in `(bandLo M, bandHi M]`. `StmtRSBound E`: `|lineRe t − bandF M t| ≤ E t` on every band.
               `StmtBandRun E M`: a run in band `M` where `bandF M` changes sign, `E < |bandF M|` at each point, and
               the band's zero count is at most the run's sign changes.
    Sizes.     No factor. Each band settles its own zeros: the run's sign changes are distinct zeros of the slab, and
               the slab's count bounds them; the bands cover `(0, ∞)`.
    Regime.    B: `∀ M, StmtBandMarginAt M`.  R: `StmtRSBound E`.  U: `∀ M, StmtBandRun E M`.
    Theorems.  band_good — StmtBandMarginAt M — every zero of the slab is on the line and simple
               all_good — B — every nontrivial zero is on the line and simple (below the axis by the conjugate)
               rh_of_bands — B — RiemannHypothesis
               chain_bands — B — RiemannHypothesis ∧ every zero simple ∧ HalfSieve.WobbleSqrt
               marginAt_of_run — R, StmtBandRun E M — StmtBandMarginAt M
               chain_floor — R, U — RiemannHypothesis ∧ every zero simple ∧ HalfSieve.WobbleSqrt
    Composes.  `BandTrunc.signChanges_of_marginAt`, `bandHi_eq_bandLo_succ`; `LineCount.rh_iff_line_count`;
               `riemannZeta_order_conj`; `BandMargin.wobbleSqrt_of_bandMargin` through RH.
    Module.    `lean_stage3/Stage3/BandAssembly.lean`, namespace `BandAssembly`, imports `Stage3.BandTrunc`,
               `Stage3.BandMargin`; slug `t24`; pinned the six theorems above.
    Open.      `StmtRSBound E` for an explicit `E` (Gabcke's remainder is not in Lean); `StmtBandRun E M` at every
               band.
    Source.    Confirmed 2026-12-03, opened this session. Bober–Hiary, arXiv 1607.00709, (6)–(8): for t > 2π,
               a = √(t/2π), N = ⌊a⌋, z = a − N, M(t) = Σ_{n ≤ N} n^(−1/2+it),
               `Z(t) = 2 Re e^(−iθ(t)) M(t) + C_m(t) + R_m(t)`, `C_0(t) = (−1)^(N+1) a^(−1/2) F(z)`,
               `F(u) = cos(2π(u² − u − 1/16))/cos(2πu)`. Hiary, arXiv 1507.01261, (11): `|R_0(t)| < 0.127 t^(−3/4)`
               for t ≥ 200, citing Gabcke 1979, page 9; β = max |F| = cos(π/8), Gabcke page 65. Gabcke's thesis was
               not opened: the Göttingen repository refused the download (HTTP 403).
               Read against the tree: on `[bandLo M, bandHi M)`, N = M and z = `roundP M t`, so `2 Re e^(−iθ)M(t)`
               is `mainSum M t` and `C_0` is `roundTerm M t`: `zTrunc M t` is the Riemann–Siegel formula with one
               correction term, and `Z(t) − zTrunc M t = R_0(t)`. θ enters only through cos and e^(iθ), so the
               branch of `Stage3.phaseTheta` does not matter. With `BandPolar.lineRe_eq`, `StmtRSBound E` holds with
               `E t = ‖Γℝ(1/2 + t i)‖ · 0.127 t^(−3/4)` at every t ≥ 200 below a band top; the top `t = bandHi M`
               (N = M + 1 there) follows by continuity of both sides in t. Below t = 200 the source gives no constant.
    Proved.    2026-12-04, unit 0714, in the scratchpad (`analysis/2026-12-03/scratchpad/RSFinal.lean`,
               `RSFinal.rsBound : BandAssembly.StmtRSBound E`), without RH, axioms `propext`, `Classical.choice`,
               `Quot.sound`. Route: PNT+'s long sum at a half-integer `A` (`proposition_dadaro`), its Poisson summation
               on `(M + 1/2, A]` (`lemma_abadusepoisson`), the Mellin identity for the mirror term, and first- and
               second-derivative bounds per frequency. `E t = ‖Γℝ(1/2 + t i)‖ · (errB t M + |roundTerm M t|)`: the
               rounding term enters `E` as its size. `errB` is about 40·(t/2π)^(−1/4) at every
               height (Gabcke: 0.127·t^(−3/4)). So `StmtBandRun E M` with this `E` can hold only at large heights;
               the constant comes mostly from the three frequencies next to the cut (the term 12·x/√c).

### T25 The prime part of the floor — PROVED (unit 0712: `PrimeFloor.term_norm_le`, `sum_rpow_le`, `norm_PX_ge`)

Written 2026-12-03 on Julian's "Ok go", to "Next I write the prime part in Lean, the lower bound for |P_X| from the
table's primes."

    Objects.   `PX X s = exp(Σ_{1 ≤ n ≤ X} Λ(n)/(n^s log n))`, the partial Euler product of Gonek–Hughes–Keating
               (Duke 2007, Theorem 1, unconditional: `ζ = P_X·Z_X·(1 + error)`).
    Sizes.     `Λ(n) ≤ log n`, so each term is at most `n^(−1/2)` on the line; `Σ_{n ≤ X} n^(−1/2) ≤ 2√X`, the step
               `1/√(X+1) ≤ 2(√(X+1) − √X)`.
    Regime.    (none).
    Theorems.  term_norm_le — (none) — ‖Λ(n)/(n^(1/2+it) log n)‖ ≤ n^(−1/2)
               sum_rpow_le — (none) — Σ_{1 ≤ n ≤ X} n^(−1/2) ≤ 2√X
               norm_PX_ge — (none) — exp(−2√X) ≤ ‖P_X(1/2 + it)‖
    Composes.  Mathlib only: `vonMangoldt_le_log`, `Complex.norm_natCast_cpow_of_pos`, `Complex.norm_exp`.
    Module.    `lean_stage3/Stage3/PrimeFloor.lean`, namespace `PrimeFloor`, imports `Mathlib`; slug `t25`; pinned the
               three theorems above.
    Open.      The zero part `Z_X` of the floor, and Theorem 1 of Gonek–Hughes–Keating itself, are not in Lean.

### T26 RH with simple zeros gives the band margin — PROVED (unit 0713: `BandConverse.flip`, `run_of`, `bandMargin_of_rh_simple`, `bandMargin_iff`, with `xi_eq`, `lineRe_eq_zero`, `lineRe_ne_zero`, `run_snoc`)

Written 2026-12-03 on Julian's "Go", to "Next I write that converse in Lean: RH ∧ simple → `StmtBandMargin`. That
makes the band route exactly your goal in the tree."

    Objects.   `zl t = 1/2 + t i`. `Run T k`: `k + 1` points up to `T`, ending at `T`, `lineRe` nonzero at each and
               changing sign between neighbours. `F = lineRe` in `StmtBandMargin`, so the margin is `lineRe ≠ 0`.
    Sizes.     No factor. Near a zero of order one, `ζ(s) = (s − ρ)·g(s)` with `g(ρ) ≠ 0`
               (`meromorphicOrderAt_eq_int_iff`), so `lineRe t = −(t − γ)·Im H(zl t)` with `H = Γℝ·g`; `Λ` real on
               the line gives `Re H(ρ) = 0`, so `Im H(ρ) ≠ 0`.
    Regime.    R: `RiemannHypothesis`.  S: every nontrivial zero has order 1.
    Theorems.  flip — Re ρ = 1/2, order ρ = 1 — ∃ ε > 0, lineRe a · lineRe b < 0 for a in (γ − ε, γ), b in (γ, γ + ε)
               run_of — R, S — a run as long as (zerosUpTo T).card ends at every T > 0 with lineRe T ≠ 0
               bandMargin_of_rh_simple — R, S — BandMargin.StmtBandMargin
               bandMargin_iff — (none) — StmtBandMargin ↔ RiemannHypothesis ∧ every zero simple
    Composes.  `HardyZ.xi_line_real`; `LineCount.strictSignChange_zero_on_line`, `mem_zerosUpTo`;
               `ClosedLoopJoin.rh_iff_re_half`; `riemannZeta_analyticAt_nontrivialZero`;
               `differentiable_Gammaℝ_inv`; `ChainHalfZeros.bandMargin_simple`.
    Module.    `lean_stage3/Stage3/BandConverse.lean`, namespace `BandConverse`, imports `Stage3.BandMargin`,
               `Stage3.ClosedLoopJoin`, `Stage3.ChainHalfZeros`; slug `t26`; pinned the four theorems above.
    Open.      None in the block. With `F` free the band margin is the goal itself, RH with simple zeros; the band
               route has content only with `F = bandF`, through T24's `StmtRSBound` and `StmtBandRun`.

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
