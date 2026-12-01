# table_side.md — the proof started from the table

Written 2026-11-28 in Julian's loop, after his question "the proof starts from the table
correct?". Blocks B6.1–B6.2 start from `LandauWindow.G`; this file starts from the
table's cells, `CellResidual.cellResid`. Every name below was grepped in `lean_stage3`.
Marks: PROVED, READING (derived by hand here, nothing proved), OPEN.

## The side of the bound. READING.

`G y = y·((1 + γ) + ∫_{(1,y]} E/t²)`, `E = ψ − t` (from `WindowsOfRH.rampSum_eq_integral`).
In `D = π − Li` (u ≥ e), `∫_{(1,y]} (θ(t) − t)/t² = const + ∫_e^y D(u)·k(u) du + (1/y)·∫_e^y D(u)/u du`,
`k(u) = (log u − 1)/u² > 0`. So `Target` (G from above) needs `D` from below past `y`
(through `∫_y^∞ D·k`, after `c₀ = 0`) and `D` from above below `y` (the `(1/y)` term).
A one-sided bound on the table's π does not carry to `Target`.

The table's own Dirichlet series is `Σ_p p^(−s)`, with nonnegative coefficients and
`log((s − 1)ζ(s))` as its main part. Landau's lemma applies to it directly: if
`π(x) − Li(x) ≥ −C·x^θ` for all large `x`, then `∫ (C x^θ + D(x)) x^(−s−1) dx` has a
nonnegative integrand, is analytic on the real line right of `θ` (`(s − 1)ζ(s) > 0` there),
so is analytic on `Re s > θ`, and `log((s − 1)ζ(s))` has no branch point there: no zero.
The table's route is therefore a π-form Landau criterion, one side, on the table's own
count. Its rung is B7.2.

## Blocks

### B7.1 The rows from below give π from below — PROVED (unit 0629: `TableLower.cellResid_zero`, `resid_telescope`, `piLower_of_rowsLower`, with `rows_sum_le`; `θ < 1` is not used by the proof)

    Objects.   `CellResidual.resid a m = π(⌊a·2^m⌋₊) − Li(a·2^m)`;
               `CellResidual.cellResid a r 0 = stencilR 1 (resid a) r
               = resid a r − resid a (r − 1)`, the residual of the row (a·2^(r−1), a·2^r]
               of the ladder `a` (from `Nonvanishing.stencilR`'s definition at n = 1).
    Sizes.     Telescoping from `r₀`: `resid a r = resid a r₀ + Σ_{k=r₀+1}^{r} cellResid a k 0
               ≥ −M − C·Σ_{k ≤ r} 2^(kθ) ≥ −M − C·2^(rθ)·2^θ/(2^θ − 1)`.
               `M` uniform in `a ∈ [1,2]`: `|resid a r₀| ≤ π(2^(r₀+1)) + |Li(a·2^r₀)|`,
               a finite range. With `x = a·2^r`, `2^(rθ) ≤ x^θ`. Lost-factor check:
               the geometric sum loses `2^θ/(2^θ − 1) ≤ 1/(1 − 2^(−1/2)) < 3.42` for θ ≥ 1/2,
               a constant; none grows.
               By hand, θ = 3/4: 2^θ = 1.6818, 2^θ/(2^θ − 1) = 1.6818/0.6818 = 2.467.
    Regime.    R1: 1/2 ≤ θ.  R2: θ < 1.  R3: r₀ ≤ r.  R4: a ∈ [1, 2].  R5: 2^r₀ ≤ x.
    Defs.      StmtRowsLower (θ : ℝ) : Prop :=
                 ∃ C : ℝ, ∃ r₀ : ℤ, ∀ a ∈ Set.Icc (1 : ℝ) 2, ∀ r : ℤ, r₀ ≤ r →
                   -(C * (2 : ℝ) ^ ((r : ℝ) * θ)) ≤ CellResidual.cellResid a r 0
               StmtPiLower (θ : ℝ) : Prop :=
                 ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
                   -(C * x ^ θ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) - Stage3.Li x
    Theorems.  cellResid_zero — (none) — CellResidual.cellResid a r 0
                 = CellResidual.resid a r - CellResidual.resid a (r - 1)
               resid_telescope — R3 — CellResidual.resid a (r₀ + n)
                 = CellResidual.resid a r₀ + ∑ k ∈ Finset.range n, CellResidual.cellResid a (r₀ + k + 1) 0
               piLower_of_rowsLower — R1, R2, StmtRowsLower θ — StmtPiLower θ
    Proof.     cellResid_zero: unfold `cellResid`, `Nonvanishing.stencilR`; `Finset.sum_range_succ`
               twice, `Nat.choose`, `ring`. resid_telescope: `Finset.sum_range_sub` (the additive
               `Finset.prod_range_div`) on `f k = resid a (r₀ + k)`, with cellResid_zero and
               `push_cast; ring_nf` on the indices. piLower: take C, r₀ (wlog r₀ ≥ 1 by `max`);
               M := sup over a ∈ [1,2] bounded by `π(2^(r₀+1)) + max of |Li| on [2^r₀, 2^(r₀+1)]`
               — use the crude `|Li y| ≤ 2y` for y ≥ 2 if the tree has it, else carry
               `|resid a r₀| ≤ M₀` as the one ASSUMED-free lemma `resid_bdd` proved from
               `Nat.primeCounting ⌊y⌋₊ ≤ y` and continuity of `Li` on a compact interval
               (`IsCompact.exists_bound_of_continuousOn`). For x ≥ 2^r₀: r := ⌊logb 2 x⌋,
               a := x / 2^r ∈ [1, 2), so `⌊a·2^r⌋₊ = ⌊x⌋₊` and `a·2^r = x`. Sum bound by
               `geom_sum_eq` at 2^θ. Final: `-(M + 3.42·C)·x^θ ≤ …` using `x^θ ≥ 1`.
    Composes.  def resid (a : ℝ) (m : ℤ) : ℝ :=
                 (Nat.primeCounting ⌊a * (2 : ℝ) ^ (m : ℝ)⌋₊ : ℝ) - Stage3.Li (a * (2 : ℝ) ^ (m : ℝ))
               def cellResid (a : ℝ) (r : ℤ) (d : ℕ) : ℝ := stencilR (d + 1) (resid a) r
               noncomputable def Nonvanishing.stencilR (n : ℕ) (g : ℤ → ℝ) (r : ℤ) : ℝ :=
                 ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k) * g (r - k)
               def Stage3.Li (x : ℝ) : ℝ := x / Real.log x + ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2
               Finset.prod_range_div (f : ℕ → G) (n : ℕ) :
                 (∏ i ∈ range n, f (i + 1) / f i) = f n / f 0   (additive: Finset.sum_range_sub)
               geom_sum_eq (h : x ≠ 1) (n : ℕ) : ∑ i ∈ range n, x ^ i = (x ^ n - 1) / (x - 1)
               Nat.monotone_primeCounting : Monotone primeCounting
    Module.    `Stage3/TableLower.lean`, namespace `TableLower`; import `Stage3.CellResidual`.
               Pinned: cellResid_zero, resid_telescope, piLower_of_rowsLower.
    Open.      none. Next: B7.2.

### B7.2 The π-form Landau criterion — PROVED (units 0630, 0632–0640, 0642: `TableLandauClose.stmtLandauPi` proves `TableLandauPi.StmtLandauPi`; `TableLandauClose.rh_of_table` gives RH from `∀ θ ∈ (1/2, 1), StmtRowsLower θ`)

`StmtPiLower θ → ∀ s, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0`, for `θ ∈ [1/2, 1)`; then
`∀ θ ∈ (1/2,1), StmtPiLower θ` gives `RiemannHypothesis` by `LandauWindow.rh_of_zeroFree_half`'s
pattern. It is `LandauCriterion.stmtLandauWindow`'s argument with `log((s − 1)ζ(s))` in the
place of `−ζ'/ζ`: the Taylor coefficients at a real `σ₀ > 1` read twice, from the table
(nonnegative integrand) and from the zero (a logarithmic singularity). Slices to be priced
against `design/landau.md`'s blocks 1–7, which built the `−ζ'/ζ` version.

Priced 2026-11-28 against `design/landau.md`, whose `−ζ'/ζ` version took 16 modules
(units 0384–0399). Reused as they stand: blocks 4a–4b (the kernel), 5–5b (crude bounds,
to be restated for `π`), 6 (the exponential sum), 7c (the rates). New: the Mellin form
of the table, `∫ π(x) x^(−s−1) dx = P(s)/s`, `P` the prime zeta function (in place of
2–2c); the local form `log((s − 1)ζ(s)) = m·log(s − ρ) + (analytic)` near a zero of
order `m`, on a slit disc, with Taylor coefficients of size `m·(k − 1)!/|σ₀ − ρ|^k`
(in place of 3a–3b2, poles of size `m·k!/|σ₀ − ρ|^(k+1)`); 7a, 7b, 7d restated with
that size. Lost-factor check against 7b: the log's coefficients carry `(k−1)!` for the
pole's `k!` and one power of `|σ₀ − ρ|` less; with `k` of the order `(σ₀ − 1)⁻¹` that is
a factor `k·|σ₀ − ρ|`, bounded above and below on the block of `k` that 7b uses. None
grows. First slice B7.2.1.

### B7.2.1 The π-form criterion as a statement, and RH from it — PROVED (unit 0630: `TableLandauPi.zeroFree_half_of_piLower`, `rh_of_piLower`, `rh_of_rowsLower`; `StmtLandauPi` is a hypothesis of all three)

    Objects.   `TableLower.StmtPiLower θ` (B7.1). `LandauWindow.rh_of_zeroFree_half`.
    Sizes.     none; a reduction.
    Regime.    Q1: 1/2 < θ.  Q2: θ < 1.
    Defs.      StmtLandauPi : Prop :=
                 ∀ θ : ℝ, 1 / 2 ≤ θ → θ < 1 → TableLower.StmtPiLower θ →
                   ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0
    Theorems.  zeroFree_half_of_piLower (hL : StmtLandauPi)
                 (hP : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → TableLower.StmtPiLower θ) :
                 ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0
               rh_of_piLower (hL : StmtLandauPi)
                 (hP : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → TableLower.StmtPiLower θ) :
                 RiemannHypothesis
               rh_of_rowsLower (hL : StmtLandauPi)
                 (hR : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → TableLower.StmtRowsLower θ) :
                 RiemannHypothesis
    Proof.     As `LandauWindow.zeroFree_half_of_window`: for `s` with `1 ≤ s.re` use
               `riemannZeta_ne_zero_of_one_le_re`; else θ := (1/2 + s.re)/2, so
               1/2 < θ < s.re < 1, and `s ≠ 1` from `s.re < 1`. rh: `rh_of_zeroFree_half`.
               rowsLower: `TableLower.piLower_of_rowsLower` at each θ (its R1 from Q1).
    Composes.  theorem LandauWindow.rh_of_zeroFree_half
                 (h : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) : RiemannHypothesis
                 (`Stage3/LandauWindow.lean:114`)
               lemma riemannZeta_ne_zero_of_one_le_re ⦃s : ℂ⦄ (hs : 1 ≤ s.re) :
                 riemannZeta s ≠ 0          (Mathlib `NumberTheory/LSeries/Nonvanishing.lean:410`)
               theorem TableLower.piLower_of_rowsLower {θ : ℝ} (hθ1 : 1 / 2 ≤ θ) (hθ2 : θ < 1)
                 (h : StmtRowsLower θ) : StmtPiLower θ       (`Stage3/TableLower.lean:99`)
               The case split is `LandauWindow.zeroFree_half_of_window`'s proof
               (`Stage3/LandauWindow.lean:140–149`), with `hL θ (le_of_lt hθ1) hθ3 (hP θ hθ1 hθ3)
               s hθ2 (s ≠ 1)` in place of its last line; `s ≠ 1` from `s.re < 1`
               (`fun h => by rw [h] at h1'; simp at h1'`).
    Module.    `Stage3/TableLandauPi.lean`, namespace
               `TableLandauPi`, slug `b721`; imports `Stage3.TableLower`, `Stage3.LandauWindow`.
               Pinned: zeroFree_half_of_piLower, rh_of_piLower, rh_of_rowsLower.
    Open.      none. Depends on B7.1 committed. Next: B7.2.2, the Mellin form of the table.

### B7.2.2 Riemann's count above the table's, and its Mellin form — PROVED (unit 0632: `TablePiR.pi_le_PiR`, `piRLower_of_piLower`, `mellin_PiR`, with `lz_le_one`; `1 ≤ x` is not used, and summability is from `lz ≤ 1`, the Λ-term comparison fails at n = 2)

The simplification: Riemann's prime-power count `Π(x) = Σ_{n ≤ x} Λ(n)/log n`
(`Λ(p^k)/log p^k = 1/k`) is at least `π(x)`, so the table's lower bound passes to `Π`
for free, and `Π`'s Mellin transform is `L(Λ/log, s)/s`, whose exponential is `ζ(s)`
(B7.2.3). No prime zeta function is needed.

    Objects.   `TableLower.StmtPiLower θ` (B7.1). `Λ` is `ArithmeticFunction.vonMangoldt`.
    Sizes.     `0 ≤ Λ(n)/log n ≤ 1` for `n ≥ 2` (`vonMangoldt_le_log`), so
               `‖term‖ ≤ ‖Λ-term‖` and summability is `LSeriesSummable_vonMangoldt`'s.
               `∫_{(n,∞)} y^(−σ−1) dy = n^(−σ)/σ`. Lost-factor check: none.
               By hand at x = 10: Π(10) = 4 (primes 2,3,5,7) + 1/2 + 1/2 (4, 9) + 1/3 (8) = 5.3333 ≥ π(10) = 4.
    Regime.    M1: 1 < s.re.  M2: 1 ≤ x.
    Defs.      lz (n : ℕ) : ℝ := Λ n / Real.log n
               PiR (x : ℝ) : ℝ := ∑ n ∈ Finset.range (⌊x⌋₊ + 1), lz n
    Theorems.  lz_nonneg — (none) — 0 ≤ lz n
               lz_prime — (hp : n.Prime) — lz n = 1
               pi_le_PiR — M2 — (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ PiR x
               piRLower_of_piLower — TableLower.StmtPiLower θ —
                 ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → -(C * x ^ θ) ≤ PiR x - Stage3.Li x
               mellin_PiR — M1 — ∫ y in Set.Ioi (1 : ℝ), (PiR y : ℂ) * (y : ℂ) ^ (-s - 1)
                 = LSeries (fun n => (lz n : ℂ)) s / s
    Proof.     lz_prime: `vonMangoldt_apply_prime`, `Real.log_pos` (p ≥ 2), `div_self`.
               pi_le_PiR: `primesLE_card_eq_primeCounting` gives π ⌊x⌋₊ as the card of
               `primesLE ⌊x⌋₊`; it is a subset of `range (⌊x⌋₊ + 1)`; `Finset.sum_le_sum_of_subset_of_nonneg`
               with lz_nonneg, and the sum over the primes is its card by lz_prime.
               piRLower: same C, x₀ (take x₀ ≥ 1); `linarith` with pi_le_PiR.
               mellin_PiR: as `LandauMellin.mellin_rampSum`, with the kernel
               `K n y = (Set.indicator (Ici n) (fun y => (y : ℂ) ^ (-s - 1))) y` for `n ≥ 1`
               (n = 0 contributes `lz 0 = 0`): `∫_{Ioi 1} K n = n^(−s)/s` by
               `integral_Ioi_cpow_of_lt` at `a = −s − 1` (re < −2 < −1), `c = n`, over `Ioi n`
               (`n ≥ 1` so `Ioi n ⊆ Ioi 1` up to the null point); norms `n^(−σ)/σ`;
               `hasSum_integral_of_summable_integral_norm`; pointwise `Σ' n, lz n · K n y
               = PiR y · y^(−s−1)` by `tsum_eq_sum` off `range (⌊y⌋₊ + 1)`.
    Composes.  theorem LandauMellin.mellin_rampSum {s : ℂ} (hs : 1 < s.re) :
                 ∫ y in Ioi (1 : ℝ), (LandauWindow.rampSum y : ℂ) * (y : ℂ) ^ (-s - 1)
                   = -deriv riemannZeta s / riemannZeta s / (s * (s - 1))
                 (`Stage3/LandauMellin.lean:174`; the proof to copy, lines 174–230)
               ArithmeticFunction.vonMangoldt_apply_prime {p : ℕ} (hp : p.Prime) : Λ p = Real.log p
               ArithmeticFunction.vonMangoldt_nonneg {n : ℕ} : 0 ≤ Λ n
               ArithmeticFunction.vonMangoldt_le_log : Λ n ≤ Real.log (n : ℝ)
               ArithmeticFunction.LSeriesSummable_vonMangoldt {s : ℂ} (hs : 1 < s.re) : LSeriesSummable ↗Λ s
               Nat.primesLE_card_eq_primeCounting (n : ℕ) : #(primesLE n) = π n
               integral_Ioi_cpow_of_lt {a : ℂ} (ha : a.re < -1) {c : ℝ} (hc : 0 < c) :
                 (∫ t : ℝ in Ioi c, (t : ℂ) ^ a) = -(c : ℂ) ^ (a + 1) / (a + 1)
               MeasureTheory.hasSum_integral_of_summable_integral_norm (hF_int : ∀ i, Integrable (F i) μ)
                 (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) : HasSum (fun i ↦ ∫ a, F i a ∂μ) (∫ a, ∑' i, F i a ∂μ)
    Module.    `Stage3/TablePiR.lean`, namespace `TablePiR`, slug `b722`; imports
               `Stage3.TableLower`, `Stage3.LandauMellin`. Pinned: pi_le_PiR,
               piRLower_of_piLower, mellin_PiR.
    Open.      none. Depends on B7.1 committed. Next: B7.2.3, `exp (L(lz, s)) = ζ(s)` for re s > 1.

### B7.2.3 The exponential of Riemann's count's L-series is ζ — PROVED (unit 0635: `TableLogZeta.logMul_lz`, `zeta_mul_exp_eq_one`, `exp_LSeries_lz`, with `abscissa_lz_le`, `deriv_zeta_mul_exp`; `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` is `ArithmeticFunction.`-qualified)

The table's count, through `Π`, has Dirichlet series `L(lz, s)` with `exp L(lz, s) = ζ(s)`.
So `L(lz, s) = log ζ(s)` has nonnegative coefficients and a logarithmic singularity at
each zero of ζ: the π-form of Landau's lemma (B7.2.4 onward) reads zeros off it. The proof
differentiates instead of regrouping prime powers: `F(s) = ζ(s)·exp(−L(lz, s))` has
`F' = 0` on `re s > 1`, and `F(σ) → 1` as `σ → ∞`.

    Objects.   `TablePiR.lz n = Λ n / Real.log n` (B7.2.2); `↗Λ` is `fun n => (Λ n : ℂ)`.
               `LSeries.logMul f n = Complex.log n * f n` (an abbrev). The key identity
               `logMul lz = ↗Λ` holds at every `n`: for `n ∈ {0, 1}` both sides are 0
               (`Real.log n = 0` and `Λ n ≤ log n`, `Λ n ≥ 0`).
               U := {s : ℂ | 1 < s.re}.
    Sizes.     `‖lz n‖ ≤ 1` for `n ≠ 0`, so the abscissa is ≤ 1. No size is estimated.
               Lost-factor check: none; an identity.
               By hand at s = 2: `L(lz, 2) = Σ_p −log(1 − p^(−2))`; p = 2, 3, 5, 7, 11, 13 give
               0.28768 + 0.11778 + 0.04082 + 0.02062 + 0.00830 + 0.00593 = 0.48113, and the
               primes from 17 on add about Σ p^(−2) = 0.45225 − 0.43569 = 0.01656, so 0.4977;
               `log ζ(2) = log(π²/6) = log 1.64493 = 0.49770`.
    Regime.    Z1: 1 < s.re.
    Defs.      none
    Theorems.  logMul_lz :
                 LSeries.logMul (fun n => (TablePiR.lz n : ℂ)) = fun n => (Λ n : ℂ)
               abscissa_lz_le : LSeries.abscissaOfAbsConv (fun n => (TablePiR.lz n : ℂ)) ≤ 1
               deriv_zeta_mul_exp {s : ℂ} (hs : 1 < s.re) :
                 HasDerivAt (fun z => riemannZeta z
                     * Complex.exp (-LSeries (fun n => (TablePiR.lz n : ℂ)) z)) 0 s
               zeta_mul_exp_eq_one {s : ℂ} (hs : 1 < s.re) :
                 riemannZeta s * Complex.exp (-LSeries (fun n => (TablePiR.lz n : ℂ)) s) = 1
               exp_LSeries_lz {s : ℂ} (hs : 1 < s.re) :
                 Complex.exp (LSeries (fun n => (TablePiR.lz n : ℂ)) s) = riemannZeta s
    Proof.     logMul_lz: `funext n`; `simp only [LSeries.logMul, TablePiR.lz]`; push the cast
               (`Complex.ofReal_div`) and rewrite `Complex.log n` as `(Real.log n : ℂ)` by
               `← Complex.natCast_log`. Case `Real.log n = 0`: then `Λ n = 0` by `le_antisymm`
               (`vonMangoldt_le_log` and `vonMangoldt_nonneg`), both sides `0` by `simp`. Else
               `mul_div_cancel₀` with `Complex.ofReal_ne_zero`.
               abscissa_lz_le: `LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => _⟩`;
               `‖(lz n : ℂ)‖ = |lz n|` (`Complex.norm_real`, `Real.norm_eq_abs`), `0 ≤ lz n`
               (`div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n)`), and
               `lz n ≤ 1` by `div_le_one_of_le₀ vonMangoldt_le_log (Real.log_natCast_nonneg n)`.
               deriv_zeta_mul_exp: `habs : abscissaOfAbsConv lz < s.re` from abscissa_lz_le and
               Z1 (`EReal.coe_lt_coe_iff`, `lt_of_le_of_lt`). `hL := LSeries_hasDerivAt habs`,
               `hζ := (differentiableAt_riemannZeta hs1).hasDerivAt` with `s ≠ 1` from Z1
               (`fun h => by simp [h] at hs`). `(hζ.mul hL.neg.cexp)` has derivative
               `ζ' · e + ζ · (e · −(−L(logMul lz, s)))`; rewrite `logMul_lz`, then
               `LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs`, and the expression is 0 by
               `field_simp` with `riemannZeta_ne_zero_of_one_le_re hs.le`, then `ring`.
               Conclude with a typed `have h2 : HasDerivAt (fun z => riemannZeta z *
               Complex.exp (-LSeries _ z)) (<the built derivative>) s := hζ.mul hL.neg.cexp`, then
               `h2.congr_deriv`; never `convert`, since `.neg` builds a Pi negation (TRAPS 4, 41;
               unit 0631).
               zeta_mul_exp_eq_one: F := the function above. U is open
               (`isOpen_lt continuous_const Complex.continuous_re`) and preconnected
               (`(convex_halfSpace_re_gt 1).isPreconnected`); F is differentiable on U and
               `deriv F = 0` on U, both from deriv_zeta_mul_exp. `IsOpen.exists_is_const_of_deriv_eq_zero`
               gives `c` with `F z = c` on U. The limit along real σ: `L(lz, σ) → lz 1 = 0`
               (`LSeries.tendsto_atTop`, abscissa ≤ 1 < ⊤; `lz 1 = 0` by `Real.log_one`,
               `div_zero`); `ζ(σ) → 1` because `ζ σ = LSeries 1 σ` for σ > 1
               (`LSeries_one_eq_riemannZeta`, eventually in atTop) and
               `LSeries.tendsto_atTop` on `1` gives `→ (1 : ℕ → ℂ) 1 = 1`. Hence
               `F σ → 1 · exp(−0) = 1`. F σ = c eventually, so `F σ → c`; `tendsto_nhds_unique`
               gives `c = 1`, and `F s = c = 1`.
               exp_LSeries_lz: `exp L = exp L · (ζ · exp(−L)) = ζ · (exp L · exp(−L)) = ζ`
               by zeta_mul_exp_eq_one, `← Complex.exp_add`, `add_neg_cancel`, `Complex.exp_zero`.
    Composes.  lemma LSeries_vonMangoldt_eq_deriv_riemannZeta_div {s : ℂ} (hs : 1 < s.re) :
                 L ↗Λ s = - deriv riemannZeta s / riemannZeta s        (LSeries/Dirichlet.lean:434)
               lemma LSeries_hasDerivAt {f : ℕ → ℂ} {s : ℂ} (h : abscissaOfAbsConv f < s.re) :
                 HasDerivAt (LSeries f) (-LSeries (logMul f) s) s          (LSeries/Deriv.lean:80)
               noncomputable abbrev LSeries.logMul (f : ℕ → ℂ) (n : ℕ) : ℂ := log n * f n  (:42)
               lemma LSeries.tendsto_atTop {f : ℕ → ℂ} (ha : abscissaOfAbsConv f < ⊤) :
                 Tendsto (fun x : ℝ ↦ LSeries f x) atTop (nhds (f 1))   (LSeries/Injectivity.lean:123)
               lemma LSeries.abscissaOfAbsConv_le_of_le_const {f : ℕ → ℂ}
                 (h : ∃ C, ∀ n ≠ 0, ‖f n‖ ≤ C) : abscissaOfAbsConv f ≤ 1  (LSeries/Convergence.lean:108)
               lemma LSeries_one_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) : L 1 s = riemannZeta s
                 (LSeries/Dirichlet.lean:307)
               theorem differentiableAt_riemannZeta {s : ℂ} (hs' : s ≠ 1) :
                 DifferentiableAt ℂ riemannZeta s                  (LSeries/RiemannZeta.lean:139)
               lemma riemannZeta_ne_zero_of_one_le_re ⦃s : ℂ⦄ (hs : 1 ≤ s.re) : riemannZeta s ≠ 0
                 (LSeries/Nonvanishing.lean:410)
               theorem HasDerivAt.cexp (hf : HasDerivAt f f' x) :
                 HasDerivAt (fun x => Complex.exp (f x)) (Complex.exp (f x) * f') x
               theorem IsOpen.exists_is_const_of_deriv_eq_zero (hs : IsOpen s)
                 (hs' : IsPreconnected s) (hf : DifferentiableOn 𝕜 f s)
                 (hf' : s.EqOn (deriv f) 0) : ∃ a, ∀ x ∈ s, f x = a   (Calculus/MeanValue.lean:761)
               theorem convex_halfSpace_re_gt : Convex ℝ { c : ℂ | r < c.re }
                 (Analysis/Complex/Convex.lean:57)
               lemma Complex.natCast_log {n : ℕ} : Real.log n = log n
               ArithmeticFunction.vonMangoldt_le_log : ∀ {n : ℕ}, Λ n ≤ Real.log (n : ℝ)
               ArithmeticFunction.vonMangoldt_nonneg {n : ℕ} : 0 ≤ Λ n
    Module.    `Stage3/TableLogZeta.lean`, namespace `TableLogZeta`, slug `b723`; imports
               `Stage3.TablePiR` (B7.2.2). Opens `scoped LSeries.notation
               ArithmeticFunction.vonMangoldt` as `Stage3/LandauMellin.lean:40` does.
               Pinned: logMul_lz, zeta_mul_exp_eq_one, exp_LSeries_lz.
    Open.      none. Depends on B7.2.2 committed. Next: B7.2.4, the π-form of Landau's lemma.

### B7.2 re-priced, 2026-11-28 — the full-range route (replaces the window pricing above)

`StmtPiLower θ` holds for every `x ≥ x₀`, with no windows. So the classical Landau
argument applies, and none of `landau.md`'s 4a–7d (kernel, exponential sums, rates) is
needed. The zero is read for its sign only; no Taylor coefficient of a zero is bounded.
Lost-factor check: none, since no size is compared.

With `H y = PiR y − Li y + C·y^θ ≥ 0` on `[x₀, ∞)` and `M(s) = ∫_{(x₀,∞)} H y·y^(−s−1)`:

1. On `re s > 1`: `s·M(s) = L(lz, s) − J(s) + R(s)`, where `J(s) = ∫_{(2,∞)} y^(−s)/log y`
   is the Mellin form of `Li` (by parts, `Li' = 1/log`, `Stage3/PsiToPi.lean:43`), and
   `R` is holomorphic on `re s > θ` (the `C/(s − θ)` term and the finite range `(1, x₀]`).
2. `J(s) + log(s − 1) = E(s)` on `re s > 1`, with `E` entire: both sides have the derivative
   `dslope (fun s => 1 − 2^(1−s)) 1`, which is entire (`differentiableOn_dslope`), and `E` is
   its primitive (`Differentiable.isExactOn_univ`).
3. So `Φ(s) := s·M(s) − R(s) + E(s)` has `exp Φ = (s − 1)·ζ(s)` on `re s > 1` (B7.2.3).
4. Let `σ_c` be the infimum of the real `σ > θ` at which `H·y^(−σ−1)` is integrable. Suppose
   `σ_c > θ`. On `re s > σ_c`, M is holomorphic (LandauTaylor's pattern with `H` for `G`), so
   `exp Φ = (s − 1)ζ` there by the identity theorem; hence ζ has no zero with `re s > σ_c`.
5. The sign. For real `σ ↓ σ_c`, `M(σ) ≥ 0` because `H ≥ 0`, so `re Φ(σ) ≥ −|R(σ)| − |E(σ)|`
   is bounded below (R, E continuous at `σ_c`), and `|(σ_c − 1)ζ(σ_c)| = lim |exp Φ(σ)|
   = lim exp(re Φ(σ)) > 0`. So `(s − 1)ζ(s) ≠ 0` on a disc around `σ_c`. A real zero at
   `σ_c` would send `re Φ(σ) → −∞`, which the sign forbids.
6. On that disc, `((s−1)ζ)'/((s−1)ζ)` has a primitive (`DifferentiableOn.isExactOn_ball`), so
   M extends holomorphically across `σ_c`.
7. Landau's lemma: at `σ₁ = σ_c + r/4`, `iteratedDeriv k M σ₁ = (−1)^k ∫ H (log y)^k y^(−σ₁−1)`
   (LandauTaylor's `iteratedDeriv_Phi` pattern), and `Complex.hasSum_taylorSeries_on_ball` at
   `z = σ₁ − r/2` sums nonnegative terms `(r/2)^k/k! ∫ H (log y)^k y^(−σ₁−1)`. Monotone
   convergence turns the sum into `∫ H y^(−(σ₁ − r/2) − 1) < ∞`, at `σ₁ − r/2 < σ_c`:
   a contradiction. So `σ_c ≤ θ`, and ζ has no zero with `re s > θ`, `s ≠ 1`: `StmtLandauPi`.

Slices (re-cut 2026-11-28 when step 1 was written out): B7.2.4 `J`, `E` and step 2;
B7.2.5 a Mellin integral over a finite range is entire (for `R`'s pieces); B7.2.6 `Li`'s
Mellin form by parts; B7.2.7 the Mellin form of `H` and step 1, with `R` holomorphic on
`re s > θ`; B7.2.8 M's holomorphy and its derivatives on `re s > σ_c` (LandauTaylor with `H`);
B7.2.9 Landau's lemma, step 7, for a general nonnegative `H`; B7.2.10 steps 3–6 and
`StmtLandauPi`.

Step 1 written out, with `x₀ ≥ 2` and `P₀(s) = ∫_{(1,x₀]} PiR·y^(−s−1)`,
`J₀(s) = ∫_{(2,x₀]} y^(−s)/log y`:
`∫_{(x₀,∞)} PiR·y^(−s−1) = L(lz,s)/s − P₀(s)` (B7.2.2);
`∫_{(x₀,∞)} Li·y^(−s−1) = (Li(x₀)·x₀^(−s) + J(s) − J₀(s))/s` (by parts, `Li' = 1/log`);
`∫_{(x₀,∞)} C·y^θ·y^(−s−1) = C·x₀^(θ−s)/(s − θ)`. So `s·M(s) = L(lz,s) − J(s) + R(s)` with
`R(s) = −s·P₀(s) − Li(x₀)·x₀^(−s) + J₀(s) + s·C·x₀^(θ−s)/(s − θ)`, holomorphic off `s = θ`
(P₀ and J₀ by B7.2.5).
With B7.2.1 that gives `rh_of_rowsLower`: RH from the table's rows from below. What remains
then is B7.3.

### B7.2.4 The Mellin form of Li: `J`, and `J + log(s − 1)` entire — PROVED (unit 0633: `TableLiMellin.K_differentiable`, `hasDerivAt_J`, `J_eq`, with `hasDerivAt_Eprim`, `K_of_ne`, `J_integrable`)

    Objects.   `J s = ∫_{(2,∞)} y^(−s)/log y`, the part of `Li`'s Mellin transform that is
               not holomorphic at 1 (step 1 of the re-pricing; `Stage3.Li`,
               `Stage3/PsiToPi.lean:43`, has `Li' = 1/log`, used in B7.2.5).
               `K = dslope (z ↦ 1 − 2^(1−z)) 1`, entire, `K s = (1 − 2^(1−s))/(s − 1)` off 1.
               `Eprim` a primitive of K on ℂ; `Eent = Eprim + (J 2 − Eprim 2)`.
    Sizes.     `‖y^(−s)/log y‖ = y^(−σ)/log y ≤ y^(−σ)/log 2` on `y > 2`; `∂_s` of the integrand is
               `−y^(−s)`, of norm `y^(−σ)`. Lost-factor check: none; identities.
               By hand: `J'(2) = 2^(−1)/(1 − 2) = −1/2`, and directly `−∫_{(2,∞)} y^(−2) = −1/2`.
               `D' = 2^(1−s)/(1−s) + 1/(s−1) − (1 − 2^(1−s))/(s−1)
                   = (−2^(1−s) + 1 − 1 + 2^(1−s))/(s−1) = 0`.
    Regime.    J1: 1 < s.re.
    Defs.      J (s : ℂ) : ℂ := ∫ y in Set.Ioi (2 : ℝ), (y : ℂ) ^ (-s) / (Real.log y : ℂ)
               K (s : ℂ) : ℂ := dslope (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) 1 s
               Eprim : ℂ → ℂ := Classical.choose (Differentiable.isExactOn_univ K_differentiable)
               Eent (s : ℂ) : ℂ := Eprim s + (J 2 - Eprim 2)
               (K_differentiable is a theorem stated before Eprim.)
    Theorems.  K_differentiable : Differentiable ℂ K
               hasDerivAt_Eprim (s : ℂ) : HasDerivAt Eprim (K s) s
               K_of_ne {s : ℂ} (hs : s ≠ 1) : K s = (1 - (2 : ℂ) ^ (1 - s)) / (s - 1)
               J_integrable {s : ℂ} (hs : 1 < s.re) :
                 IntegrableOn (fun y : ℝ => (y : ℂ) ^ (-s) / (Real.log y : ℂ)) (Set.Ioi 2)
               hasDerivAt_J {s : ℂ} (hs : 1 < s.re) :
                 HasDerivAt J ((2 : ℂ) ^ (1 - s) / (1 - s)) s
               J_eq {s : ℂ} (hs : 1 < s.re) : J s = Eent s - Complex.log (s - 1)
    Proof.     K_differentiable: `f := fun z => 1 - (2:ℂ)^(1 - z)` is differentiable
               (`(differentiableAt_const _).sub (((differentiableAt_const _).sub
               differentiableAt_id).const_cpow (Or.inl two_ne_zero))` at each z);
               `(differentiableOn_dslope Filter.univ_mem).2 hf.differentiableOn`, then
               `differentiableOn_univ.1`. hasDerivAt_Eprim: `Classical.choose_spec (…) s (Set.mem_univ s)`.
               K_of_ne: `dslope_of_ne _ hs`, `slope_def_field`, and `f 1 = 0` (`sub_self`, `cpow_zero`).
               J_integrable: on Ioi 2, `0 < log y` (`Real.log_pos`, 1 < y) and `log 2 ≤ log y`;
               `‖·‖ = y^(−σ)/log y` (`norm_div`, `Complex.norm_cpow_eq_rpow_re_of_pos`, `Complex.norm_real`)
               `≤ (log 2)⁻¹ · y^(−σ)`, integrable by `(integrableOn_Ioi_rpow_of_lt (−σ < −1) two_pos).const_mul`;
               measurability by `ContinuousOn.aestronglyMeasurable … measurableSet_Ioi` (cpow with
               base `y > 0` and `log y ≠ 0` are continuous on Ioi 2). `Integrable.mono'`.
               hasDerivAt_J: `LandauTaylor.mellinLog_hasDerivAt`'s proof (`Stage3/LandauTaylor.lean:104–144`)
               with μ := `volume.restrict (Ioi 2)`, F x y := `(y:ℂ)^(-x) / (Real.log y : ℂ)`,
               F' x y := `-(y:ℂ)^(-x)`, the ball of radius `(s.re − 1)/2` (its `hball` verbatim),
               bound := `y ^ (-(1 + (s.re - 1)/2))` (integrable by `integrableOn_Ioi_rpow_of_lt`);
               the pointwise derivative is `((hasDerivAt_id x).neg.const_cpow (Or.inl hyC)).div_const`
               with `Complex.ofReal_log` and `div_self` on `log y ≠ 0`. Then `key.2` is
               `HasDerivAt J (∫ F' s)`, and `∫_{Ioi 2} -(y:ℂ)^(-s) = -(-(2:ℂ)^(-s+1)/(-s+1))` by
               `integral_neg` and `integral_Ioi_cpow_of_lt (a := -s) (by simp; linarith) two_pos`;
               `-s + 1 = 1 - s` by `ring`.
               J_eq: D z := `J z + Complex.log (z - 1) - Eent z` on U := `{z | 1 < z.re}`.
               `HasDerivAt D 0 z` on U: `hasDerivAt_J`, `((hasDerivAt_id z).sub_const 1).clog`
               (slit plane: `Complex.mem_slitPlane_iff.2 (Or.inl _)`, `(z − 1).re > 0`), and
               `hasDerivAt_Eprim`, whose sum is 0 by `K_of_ne` (z ≠ 1), `field_simp` (z − 1 ≠ 0,
               1 − z ≠ 0) and `ring`. U open (`isOpen_lt continuous_const Complex.continuous_re`),
               preconnected (`(convex_halfSpace_re_gt 1).isPreconnected`);
               `IsOpen.is_const_of_deriv_eq_zero` gives `D s = D 2`, and `D 2 = J 2 + log 1 − Eent 2 = 0`
               (`Complex.log_one`, `Eent`, `ring`). Rearrange.
    Composes.  theorem _root_.Differentiable.isExactOn_univ (hf : Differentiable ℂ f) : IsExactOn f univ
               def IsExactOn (f : ℂ → E) (U : Set ℂ) : Prop := ∃ g, ∀ z ∈ U, HasDerivAt g (f z) z
                 (both `Analysis/Complex/HasPrimitives.lean:309, :115`)
               theorem differentiableOn_dslope {f : ℂ → E} {s : Set ℂ} {c : ℂ} (hc : s ∈ 𝓝 c) :
                 DifferentiableOn ℂ (dslope f c) s ↔ DifferentiableOn ℂ f s
                 (`Analysis/Complex/RemovableSingularity.lean:60`)
               theorem dslope_of_ne (f : 𝕜 → E) (h : b ≠ a) : dslope f a b = slope f a b
               theorem slope_def_field (f : k → k) (a b : k) : slope f a b = (f b - f a) / (b - a)
               theorem DifferentiableAt.const_cpow (hf : DifferentiableAt ℂ f x) (h0 : c ≠ 0 ∨ f x ≠ 0) :
                 DifferentiableAt ℂ (fun x => c ^ f x) x
               theorem HasDerivAt.clog {f : ℂ → ℂ} {f' x : ℂ} (h₁ : HasDerivAt f f' x)
                 (h₂ : f x ∈ slitPlane) : HasDerivAt (fun t => log (f t)) (f' / f x) x
               lemma Complex.mem_slitPlane_iff {z : ℂ} : z ∈ slitPlane ↔ 0 < z.re ∨ z.im ≠ 0
               theorem hasDerivAt_integral_of_dominated_loc_of_deriv_le (hs : s ∈ 𝓝 x₀)
                 (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ) (hF_int : Integrable (F x₀) μ)
                 (hF'_meas : AEStronglyMeasurable (F' x₀) μ) (h_bound …) (bound_integrable …)
                 (h_diff …) : Integrable (F' x₀) μ ∧ HasDerivAt (fun n => ∫ a, F n a ∂μ) (∫ a, F' x₀ a ∂μ) x₀
                 (`Analysis/Calculus/ParametricIntegral.lean:288`; used as LandauTaylor uses it)
               theorem integral_Ioi_cpow_of_lt {a : ℂ} (ha : a.re < -1) {c : ℝ} (hc : 0 < c) :
                 (∫ t : ℝ in Ioi c, (t : ℂ) ^ a) = -(c : ℂ) ^ (a + 1) / (a + 1)
               theorem integrableOn_Ioi_rpow_of_lt {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
                 IntegrableOn (fun t : ℝ ↦ t ^ a) (Ioi c)
               theorem Complex.norm_cpow_eq_rpow_re_of_pos {x : ℝ} (hx : 0 < x) (y : ℂ) :
                 ‖(x : ℂ) ^ y‖ = x ^ y.re
               theorem IsOpen.is_const_of_deriv_eq_zero (hs : IsOpen s) (hs' : IsPreconnected s)
                 (hf : DifferentiableOn 𝕜 f s) (hf' : s.EqOn (deriv f) 0) {x y : 𝕜} (hx : x ∈ s)
                 (hy : y ∈ s) : f x = f y            (`Analysis/Calculus/MeanValue.lean:767`)
               theorem convex_halfSpace_re_gt : Convex ℝ { c : ℂ | r < c.re };
               protected theorem Convex.isPreconnected (h : Convex ℝ s) : IsPreconnected s
    Module.    `Stage3/TableLiMellin.lean`, namespace `TableLiMellin`, slug `b724`; `import Mathlib`
               (as `Stage3/Abscissa.lean` does). Pinned: K_differentiable, hasDerivAt_J, J_eq.
    Open.      none. No dependency. Next: B7.2.5, a finite-range Mellin integral is entire.

### B7.2.5 A Mellin integral over a finite range is entire — PROVED (unit 0634: `TableFinMellin.cpow_norm_le`, `finMellin_hasDerivAt`, `finMellin_differentiable`, with `log_abs_le`, `re_abs_le_of_ball`)

    Objects.   For `f` bounded and measurable on `Ioc a b`, `0 < a`:
               `Fin f a b z = ∫_{(a,b]} f y · y^(−z)`. B7.2.7 uses it for `P₀` (f = PiR, the
               exponent `z = s + 1`) and `J₀` (f = 1/log y on `(2, x₀]`).
    Sizes.     On `|re x| ≤ T` and `y ∈ (a, b]`: `‖y^(−x)‖ = y^(−re x) ≤ a^(−T) + b^T`, and
               `|log y| ≤ |log a| + |log b|`. The bound is a constant on a set of finite measure.
               Lost-factor check: none.
               By hand, a = 1/2, b = 4, T = 2: at y = 1/2, x = 2: y^(−2) = 4 ≤ (1/2)^(−2) + 4^2
               = 20; at y = 4, x = −2: 4^2 = 16 ≤ 20.
    Regime.    F1: 0 < a.  F2: `∀ y ∈ Ioc a b, ‖f y‖ ≤ B`.  F3: 0 ≤ T.
    Defs.      none
    Theorems.  cpow_norm_le {a b T y : ℝ} (ha : 0 < a) (hy : y ∈ Set.Ioc a b) (hT : 0 ≤ T)
                 {x : ℂ} (hx : |x.re| ≤ T) : ‖(y : ℂ) ^ (-x)‖ ≤ a ^ (-T) + b ^ T
               log_abs_le {a b y : ℝ} (ha : 0 < a) (hy : y ∈ Set.Ioc a b) :
                 |Real.log y| ≤ |Real.log a| + |Real.log b|
               finMellin_hasDerivAt {f : ℝ → ℂ} {a b B : ℝ} (ha : 0 < a)
                 (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
                 (hB : ∀ y ∈ Set.Ioc a b, ‖f y‖ ≤ B) (s : ℂ) :
                 HasDerivAt (fun z : ℂ => ∫ y in Set.Ioc a b, f y * (y : ℂ) ^ (-z))
                   (∫ y in Set.Ioc a b, f y * (-(Real.log y : ℂ)) * (y : ℂ) ^ (-s)) s
               finMellin_differentiable {f : ℝ → ℂ} {a b B : ℝ} (ha : 0 < a)
                 (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
                 (hB : ∀ y ∈ Set.Ioc a b, ‖f y‖ ≤ B) :
                 Differentiable ℂ (fun z : ℂ => ∫ y in Set.Ioc a b, f y * (y : ℂ) ^ (-z))
    Proof.     cpow_norm_le: `Complex.norm_cpow_eq_rpow_re_of_pos` (0 < y from F1), `Complex.neg_re`.
               If y ≤ 1: `y^(−re x) ≤ y^(−T)` (`Real.rpow_le_rpow_of_exponent_ge`, −T ≤ −re x from
               `abs_le`) `≤ a^(−T)` (`Real.rpow_le_rpow_of_nonpos ha hy.1.le`, −T ≤ 0); add
               `b^T ≥ 0` (`Real.rpow_nonneg`, b > 0). If 1 ≤ y: `y^(−re x) ≤ y^T`
               (`Real.rpow_le_rpow_of_exponent_le`) `≤ b^T` (`Real.rpow_le_rpow`, y ≤ b, F3); add
               `a^(−T) ≥ 0`. log_abs_le: `Real.log_le_log` both ways gives
               `log a ≤ log y ≤ log b`; `abs_le` and `le_abs_self`, `neg_abs_le`, `linarith`.
               finMellin_hasDerivAt: `hasDerivAt_integral_of_dominated_loc_of_deriv_le` with
               μ := `volume.restrict (Ioc a b)`, ball `Metric.ball s 1`, T := `|s.re| + 1`
               (`|x.re| ≤ |s.re| + 1` on the ball by `Complex.abs_re_le_norm` on `x − s` and
               `abs_sub_abs_le_abs_sub`), bound := the constant
               `B * (|Real.log a| + |Real.log b|) * (a ^ (-T) + b ^ T)`, integrable by
               `integrableOn_const` (`measure_Ioc_lt_top.ne`). The F-integrability at each x:
               `Integrable.mono'` of the constant `B * (a^(−T) + b^T)`. Measurability of
               `y ↦ f y * (y:ℂ)^(-x)`: `hf.mul` of the measurable `y ↦ (y:ℂ)^(-x)`, which is
               `(Complex.measurable_ofReal.pow_const (-x)).aestronglyMeasurable`
               (grep `Measurable.pow_const` before use; TRAPS first). Pointwise derivative:
               `((hasDerivAt_id x).neg.const_cpow (Or.inl hyC)).const_mul (f y)`, then
               `congr_deriv` with `Complex.ofReal_log hy0.le` and `ring` — as in
               `LandauTaylor.mellinLog_hasDerivAt` (`Stage3/LandauTaylor.lean:134–143`). `key.2`.
               finMellin_differentiable: `fun s => (finMellin_hasDerivAt ha hf hB s).differentiableAt`.
    Composes.  theorem hasDerivAt_integral_of_dominated_loc_of_deriv_le (hs : s ∈ 𝓝 x₀)
                 (hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) μ) (hF_int : Integrable (F x₀) μ)
                 {F' : 𝕜 → α → E} (hF'_meas : AEStronglyMeasurable (F' x₀) μ) (h_bound …)
                 (bound_integrable …) (h_diff …) :
                 Integrable (F' x₀) μ ∧ HasDerivAt (fun n => ∫ a, F n a ∂μ) (∫ a, F' x₀ a ∂μ) x₀
                 (`Analysis/Calculus/ParametricIntegral.lean:288`; the call pattern is
                 `Stage3/LandauTaylor.lean:114–144`, open those lines only)
               theorem Complex.norm_cpow_eq_rpow_re_of_pos {x : ℝ} (hx : 0 < x) (y : ℂ) :
                 ‖(x : ℂ) ^ y‖ = x ^ y.re
               theorem Real.rpow_le_rpow_of_exponent_ge (hx0 : 0 < x) (hx1 : x ≤ 1) (hyz : z ≤ y) :
                 x ^ y ≤ x ^ z
               lemma Real.rpow_le_rpow_of_nonpos (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) : y ^ z ≤ x ^ z
               theorem Real.rpow_le_rpow_of_exponent_le (hx : 1 ≤ x) (hyz : y ≤ z) : x ^ y ≤ x ^ z
               Real.rpow_le_rpow (h : 0 ≤ x) (h₁ : x ≤ y) (h₂ : 0 ≤ z) : x ^ z ≤ y ^ z
               theorem integrableOn_const {C : ε'} (hs : μ s ≠ ∞ := by finiteness)
                 (hC : ‖C‖ₑ ≠ ∞ := by finiteness) : IntegrableOn (fun _ ↦ C) s μ
               theorem Integrable.mono' (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ)
                 (h : ∀ᵐ a ∂μ, ‖f a‖ ≤ g a) : Integrable f μ
    Module.    `Stage3/TableFinMellin.lean`, namespace `TableFinMellin`, slug `b725`;
               `import Mathlib`. Pinned: cpow_norm_le, finMellin_hasDerivAt,
               finMellin_differentiable.
    Open.      none. No dependency. Next: B7.2.6, `Li`'s Mellin form by parts.

### B7.2.6 Li's Mellin form, by parts — PROVED (unit 0636: `TableLiPart.Li_mellin_integrable`, `Li_mul_cpow_tendsto`, `mellin_Li`, with `logKernel_integrable`; the block's `s ≠ 0` hint `simp [h] at hs` leaves `1 < 0`, closed by `rw [h, Complex.zero_re] at hs; linarith`)

    Objects.   `Stage3.Li` (`Stage3/PsiToPi.lean:43`), with `Stage3.hasDerivAt_Li`
               (`Stage3/RowLeaves.lean:42`, `Li' = 1/log` on `y > 1`) and `HalfClean.Li_bounds`
               (`Stage3/HalfClean.lean:18`, `0 ≤ Li x ≤ 4x` on `x ≥ 2`). The parts pair:
               u y = `(Li y : ℂ)`, u' y = `((1 / Real.log y : ℝ) : ℂ)`,
               v y = `(y : ℂ) ^ (-s - 1 + 1) / (-s - 1 + 1)` (= −y^(−s)/s), v' y = `(y : ℂ) ^ (-s - 1)`.
    Sizes.     `‖u·v'‖ ≤ 4y · y^(−σ−1) = 4·y^(−σ)`, integrable on `(x₀, ∞)` at σ > 1;
               `‖u'·v‖ ≤ y^(−σ)/(log 2 · ‖s‖)`; `‖u·v‖ ≤ (4/‖s‖)·y^(1−σ) → 0`.
               Lost-factor check: none; an identity.
               By hand, the formula's shape with u y = y (u' = 1), s = 2:
               `∫_{(x₀,∞)} y · y^(−3) = 1/x₀`, and `(u(x₀)·x₀^(−2) + ∫_{(x₀,∞)} y^(−2))/2
               = (1/x₀ + 1/x₀)/2 = 1/x₀`.
    Regime.    L1: 2 ≤ x₀.  L2: 1 < s.re.
    Defs.      none
    Theorems.  Li_mellin_integrable {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s : ℂ} (hs : 1 < s.re) :
                 IntegrableOn (fun y : ℝ => (Stage3.Li y : ℂ) * (y : ℂ) ^ (-s - 1)) (Set.Ioi x₀)
               logKernel_integrable {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s : ℂ} (hs : 1 < s.re) :
                 IntegrableOn (fun y : ℝ => (y : ℂ) ^ (-s) / (Real.log y : ℂ)) (Set.Ioi x₀)
               Li_mul_cpow_tendsto {s : ℂ} (hs : 1 < s.re) :
                 Tendsto (fun y : ℝ => (Stage3.Li y : ℂ) * ((y : ℂ) ^ (-s - 1 + 1) / (-s - 1 + 1)))
                   atTop (𝓝 0)
               mellin_Li {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s : ℂ} (hs : 1 < s.re) :
                 ∫ y in Set.Ioi x₀, (Stage3.Li y : ℂ) * (y : ℂ) ^ (-s - 1)
                   = ((Stage3.Li x₀ : ℂ) * (x₀ : ℂ) ^ (-s)
                       + ∫ y in Set.Ioi x₀, (y : ℂ) ^ (-s) / (Real.log y : ℂ)) / s
    Proof.     Common: on `y ≥ 2`, `0 < y`, `log 2 ≤ log y`, `0 < log y`; `s ≠ 0` from L2
               (`fun h => by simp [h] at hs`), so `-s - 1 ≠ -1`; `-s - 1 + 1 = -s` by `ring`.
               Norms by `norm_mul`, `Complex.norm_real`, `Complex.norm_cpow_eq_rpow_re_of_pos`,
               with `(-s - 1).re = -s.re - 1` (`simp`). Measurability: Li is continuous on
               `Ioi 1` (`(Stage3.hasDerivAt_Li h).continuousAt.continuousWithinAt`), and so is
               `y ↦ (y:ℂ)^w` there; `ContinuousOn.aestronglyMeasurable measurableSet_Ioi`.
               Li_mellin_integrable: `Integrable.mono'` with `4 * y ^ (-s.re)`, integrable by
               `(integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)).const_mul 4`; pointwise
               `|Li y| · y^(−σ−1) ≤ 4y · y^(−σ−1) = 4·y^(−σ)` (`HalfClean.Li_bounds`,
               `Real.rpow_add_one` or `← Real.rpow_natCast`-free `y * y^(−σ−1) = y^(−σ)` by
               `Real.rpow_add` with `1 + (−σ − 1) = −σ`).
               logKernel_integrable: `Integrable.mono'` with `(Real.log 2)⁻¹ * y ^ (-s.re)`;
               `y^(−σ)/log y ≤ y^(−σ)/log 2` by `div_le_div_of_nonneg_left`.
               Li_mul_cpow_tendsto: `squeeze_zero_norm'` with `a y = 4 / ‖s‖ * y ^ (1 - s.re)`,
               eventually (y ≥ 2, `Filter.eventually_ge_atTop 2`); the bound by `Li_bounds` and
               `y · y^(−σ) = y^(1−σ)`; `a → 0` by `(tendsto_rpow_neg_atTop (by linarith :
               0 < s.re - 1)).const_mul _` after `1 - s.re = -(s.re - 1)` (`neg_sub`), and
               `mul_zero`.
               mellin_Li: `integral_Ioi_mul_deriv_eq_deriv_mul` with a := x₀, the pair above.
               hu: `(Stage3.hasDerivAt_Li (by linarith)).ofReal_comp`. hv:
               `hasDerivAt_ofReal_cpow_const' (ne_of_gt …) (r := -s - 1) (by …)`. huv' is
               Li_mellin_integrable (after `Pi.mul_def` / `funext`). hu'v is
               logKernel_integrable times the constant `(-s)⁻¹`
               (`.const_mul`, then `IntegrableOn.congr_fun` with `field_simp`).
               h_zero: `tendsto_nhdsWithin_of_tendsto_nhds` of
               `((hu x₀ _).continuousAt.mul (hv x₀ _).continuousAt).tendsto` (hu, hv at x₀ itself,
               since 1 < x₀), with a' = `u x₀ * v x₀`. h_infty: Li_mul_cpow_tendsto, b' = 0.
               The result `∫ u v' = 0 − u x₀ · v x₀ − ∫ u' v`; rewrite
               `v x₀ = −x₀^(−s)/s`, `∫ u' v = −(1/s)·∫ y^(−s)/log y` (`integral_mul_left`
               after `setIntegral_congr_fun` with `field_simp`), and close by `field_simp`, `ring`.
    Composes.  theorem Stage3.hasDerivAt_Li {y : ℝ} (hy : 1 < y) : HasDerivAt Li (1 / Real.log y) y
               theorem HalfClean.Li_bounds {x : ℝ} (hx : 2 ≤ x) : 0 ≤ Stage3.Li x ∧ Stage3.Li x ≤ 4 * x
               theorem integral_Ioi_mul_deriv_eq_deriv_mul
                 (hu : ∀ x ∈ Ioi a, HasDerivAt u (u' x) x) (hv : ∀ x ∈ Ioi a, HasDerivAt v (v' x) x)
                 (huv' : IntegrableOn (u * v') (Ioi a)) (hu'v : IntegrableOn (u' * v) (Ioi a))
                 (h_zero : Tendsto (u * v) (𝓝[>] a) (𝓝 a')) (h_infty : Tendsto (u * v) atTop (𝓝 b')) :
                 ∫ (x : ℝ) in Ioi a, u x * v' x = b' - a' - ∫ (x : ℝ) in Ioi a, u' x * v x
                 (`MeasureTheory/Integral/IntegralEqImproper.lean:1350`, A a complete normed ring)
               theorem hasDerivAt_ofReal_cpow_const' {x : ℝ} (hx : x ≠ 0) {r : ℂ} (hr : r ≠ -1) :
                 HasDerivAt (fun y : ℝ => (y : ℂ) ^ (r + 1) / (r + 1)) (x ^ r) x
               theorem HasDerivAt.ofReal_comp {f : ℝ → ℝ} {u : ℝ} (hf : HasDerivAt f u z) :
                 HasDerivAt (fun y : ℝ => ↑(f y) : ℝ → ℂ) u z
               theorem squeeze_zero_norm' {f : α → E} {a : α → ℝ} {t₀ : Filter α}
                 (h : ∀ᶠ n in t₀, ‖f n‖ ≤ a n) (h' : Tendsto a t₀ (𝓝 0)) : Tendsto f t₀ (𝓝 0)
                 (the `to_additive` of `squeeze_one_norm'`, `Analysis/Normed/Group/Continuity.lean:96`)
               theorem tendsto_rpow_neg_atTop {y : ℝ} (hy : 0 < y) :
                 Tendsto (fun x : ℝ => x ^ (-y)) atTop (𝓝 0)
               theorem tendsto_nhdsWithin_of_tendsto_nhds (h : Tendsto f (𝓝 a) l) : Tendsto f (𝓝[s] a) l
               theorem integrableOn_Ioi_rpow_of_lt {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
                 IntegrableOn (fun t : ℝ ↦ t ^ a) (Ioi c)
               theorem Complex.norm_cpow_eq_rpow_re_of_pos {x : ℝ} (hx : 0 < x) (y : ℂ) :
                 ‖(x : ℂ) ^ y‖ = x ^ y.re
    Module.    `Stage3/TableLiPart.lean`, namespace `TableLiPart`, slug `b726`; imports
               `Stage3.HalfClean` (which carries `Stage3.Li`, `Stage3.hasDerivAt_Li` through
               `Stage3.HalfSieve`; grepped: HalfClean.lean:11 `import Stage3.HalfSieve`, and
               HalfSieve.lean:169 uses `Stage3.hasDerivAt_Li`). Pinned: Li_mellin_integrable,
               Li_mul_cpow_tendsto, mellin_Li.
    Open.      none. No dependency outside committed modules. Next: B7.2.7, H's Mellin form.

### B7.2.7 The Mellin form of H, step 1 — PROVED (unit 0638: `TableHMellin.PiR_mellin_integrable`, `H_mellin_integrable`, `mellin_H`, with `PiR_nonneg`, `PiR_le`, `PiR_measurable`, `rpow_mellin`, `H_nonneg`; the last step closes by `linear_combination` against `s * s⁻¹ = 1`, and the block's `integral_mul_left` is `integral_const_mul`)

    Objects.   `TablePiR.PiR`, `TablePiR.lz` (B7.2.2), `Stage3.Li`, `TableLiMellin.J` (B7.2.4),
               `TableLiPart.mellin_Li` (B7.2.6). The table's bound enters as the hypothesis
               form of `TablePiR.piRLower_of_piLower`: `∀ x, x₀ ≤ x → -(C * x ^ θ) ≤ PiR x - Li x`.
               `H C θ y = PiR y − Li y + C·y^θ`, nonnegative on `[x₀, ∞)`; `X ≥ max x₀ 2` is
               where its Mellin integral starts. `P₀`, `J₀` are written in B7.2.5's shape
               `∫_{(a,b]} f y · y^(−z)` so that B7.2.8 can quote `finMellin_differentiable`.
    Sizes.     `0 ≤ PiR y ≤ y + 1` (`lz ≤ 1`, `⌊y⌋₊ + 1` terms), so `‖PiR·y^(−s−1)‖ ≤ 2·y^(−σ)`
               on `y ≥ 1`. The C-term needs `θ < σ`; at σ > 1 > θ it holds.
               Lost-factor check: none; identities.
               By hand, the C-term at θ = 1/2, X = 4, s = 2: `∫_{(4,∞)} y^(1/2)·y^(−3) = ∫ y^(−5/2)
               = 4^(−3/2)/(3/2) = (1/8)·(2/3) = 1/12`, and `X^(θ−s)/(s−θ) = 4^(−3/2)/(3/2) = 1/12`.
    Regime.    H1: 2 ≤ X.  H2: θ < 1.  H3: 1 < s.re.  H4: θ < s.re (from H2, H3 in the identity).
    Defs.      H (C θ : ℝ) (y : ℝ) : ℝ := TablePiR.PiR y - Stage3.Li y + C * y ^ θ
               M (C θ X : ℝ) (s : ℂ) : ℂ := ∫ y in Set.Ioi X, (H C θ y : ℂ) * (y : ℂ) ^ (-s - 1)
               P₀ (X : ℝ) (s : ℂ) : ℂ :=
                 ∫ y in Set.Ioc 1 X, (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-(s + 1))
               J₀ (X : ℝ) (s : ℂ) : ℂ :=
                 ∫ y in Set.Ioc 2 X, ((Real.log y)⁻¹ : ℂ) * (y : ℂ) ^ (-s)
               R (C θ X : ℝ) (s : ℂ) : ℂ :=
                 -s * P₀ X s - (Stage3.Li X : ℂ) * (X : ℂ) ^ (-s) + J₀ X s
                   + s * C * (X : ℂ) ^ ((θ : ℂ) - s) / (s - θ)
    Theorems.  PiR_nonneg (y : ℝ) : 0 ≤ TablePiR.PiR y
               PiR_le {y : ℝ} (hy : 0 ≤ y) : TablePiR.PiR y ≤ y + 1
               PiR_measurable : Measurable TablePiR.PiR
               PiR_mellin_integrable {s : ℂ} (hs : 1 < s.re) :
                 IntegrableOn (fun y : ℝ => (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1)) (Set.Ioi 1)
               rpow_mellin {θ X : ℝ} (hX : 0 < X) {s : ℂ} (hθs : θ < s.re) :
                 IntegrableOn (fun y : ℝ => ((y ^ θ : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1)) (Set.Ioi X) ∧
                   ∫ y in Set.Ioi X, ((y ^ θ : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1)
                     = (X : ℂ) ^ ((θ : ℂ) - s) / (s - θ)
               H_nonneg {C θ x₀ : ℝ}
                 (hC : ∀ x : ℝ, x₀ ≤ x → -(C * x ^ θ) ≤ TablePiR.PiR x - Stage3.Li x)
                 {y : ℝ} (hy : x₀ ≤ y) : 0 ≤ H C θ y
               H_mellin_integrable {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
                 IntegrableOn (fun y : ℝ => (H C θ y : ℂ) * (y : ℂ) ^ (-s - 1)) (Set.Ioi X)
               mellin_H {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
                 s * M C θ X s
                   = LSeries (fun n => (TablePiR.lz n : ℂ)) s - TableLiMellin.J s + R C θ X s
    Proof.     PiR_nonneg: `Finset.sum_nonneg` with `TablePiR.lz_nonneg`.
               PiR_le: `Finset.sum_le_sum` against the constant 1 (`TablePiR.lz_le_one`), then
               `Finset.sum_const`, `Finset.card_range`, `nsmul_eq_mul`, `mul_one`, `Nat.cast_add`,
               and `(⌊y⌋₊ : ℝ) + 1 ≤ y + 1` by `Nat.floor_le hy`.
               PiR_measurable: `PiR = (fun n : ℕ => ∑ k ∈ range (n + 1), lz k) ∘ Nat.floor`
               (`funext`, `rfl`); `measurable_from_nat.comp Nat.measurable_floor`.
               PiR_mellin_integrable: `Integrable.mono'` with `2 * y ^ (-s.re)`
               (`integrableOn_Ioi_rpow_of_lt (by linarith) one_pos` `.const_mul 2`); pointwise on
               y > 1: `‖·‖ = PiR y · y^(−σ−1)` (`Complex.norm_real`, `abs_of_nonneg PiR_nonneg`,
               `Complex.norm_cpow_eq_rpow_re_of_pos`) `≤ (y + 1)·y^(−σ−1) ≤ 2y·y^(−σ−1) = 2y^(−σ)`
               (`y * y^(−σ−1) = y^(−σ)` by `Real.rpow_add` with `1 + (−σ−1) = −σ`, `Real.rpow_one`).
               Measurability: `(Complex.measurable_ofReal.comp PiR_measurable).mul
               (Complex.measurable_ofReal.pow_const _)`, `.aestronglyMeasurable`.
               rpow_mellin: on y > 0, `((y^θ : ℝ) : ℂ) = (y:ℂ)^(θ:ℂ)` (`Complex.ofReal_cpow`) and
               `(y:ℂ)^θ * (y:ℂ)^(-s-1) = (y:ℂ)^((θ:ℂ) - s - 1)` (`← Complex.cpow_add`, y ≠ 0, `ring_nf`);
               `setIntegral_congr_fun measurableSet_Ioi`, then `integral_Ioi_cpow_of_lt` at
               `a = θ − s − 1` (re `= θ − σ − 1 < −1`), giving `-(X)^(θ - s)/(θ - s)`
               `= X^(θ−s)/(s−θ)` (`neg_div`, `div_neg`, `neg_sub`). Integrability likewise by
               `integrableOn_Ioi_cpow_of_lt` (`MeasureTheory/…/ImproperIntegrals.lean:190`, grep
               its statement before use) and `IntegrableOn.congr_fun`.
               H_nonneg: `simp only [H]; linarith [hC y hy]`.
               H_mellin_integrable: H's integrand is `PiR·k − Li·k + C·(y^θ·k)` with
               `k = y^(−s−1)` (`push_cast`, `ring`); the three pieces by `PiR_mellin_integrable`
               (`.mono_set (Set.Ioi_subset_Ioi (by linarith))`), `TableLiPart.Li_mellin_integrable hX hs`,
               `(rpow_mellin (by linarith) (by linarith)).1 .const_mul C`; `.sub`, `.add`,
               `IntegrableOn.congr_fun`.
               mellin_H: `M = ∫PiR·k − ∫Li·k + C·∫y^θ·k` (`integral_add`, `integral_sub`,
               `integral_mul_left`, after the same `congr_fun`). Then:
               (i) `∫_{Ioi X} PiR·k = L(lz,s)/s − P₀ X s`: `TablePiR.mellin_PiR hs` and
               `setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi` on
               `Set.Ioc_union_Ioi_eq_Ioi (1 ≤ X)` — as `WindowsOfRH.G_eq`'s `hsplit`
               (`Stage3/WindowsOfRH.lean:377–380`); `-s - 1 = -(s + 1)` by `ring` inside P₀.
               (ii) `∫_{Ioi X} Li·k = (Li X·X^(−s) + J s − J₀ X s)/s`: `TableLiPart.mellin_Li hX hs`,
               and `∫_{Ioi X} y^(−s)/log y = J s − J₀ X s` by the same split of `Ioi 2` at X with
               `TableLiMellin.J_integrable hs`; J₀'s integrand is `y^(−s)/log y` after
               `div_eq_inv_mul`, `Complex.ofReal_inv`.
               (iii) `∫_{Ioi X} y^θ·k = X^(θ−s)/(s−θ)`: `(rpow_mellin _ _).2`.
               Multiply by s (`s ≠ 0`), `field_simp` (s ≠ 0, s − θ ≠ 0 from H4 via `re`), `ring`.
    Composes.  def TablePiR.PiR (x : ℝ) : ℝ := ∑ n ∈ Finset.range (⌊x⌋₊ + 1), lz n
               theorem TablePiR.lz_nonneg (n : ℕ) : 0 ≤ lz n
               theorem TablePiR.lz_le_one (n : ℕ) : lz n ≤ 1
               theorem TablePiR.mellin_PiR {s : ℂ} (hs : 1 < s.re) :
                 ∫ y in Set.Ioi (1 : ℝ), (PiR y : ℂ) * (y : ℂ) ^ (-s - 1)
                   = LSeries (fun n => (lz n : ℂ)) s / s          (`Stage3/TablePiR.lean:163`)
               def TableLiMellin.J (s : ℂ) : ℂ :=
                 ∫ y in Set.Ioi (2 : ℝ), (y : ℂ) ^ (-s) / (Real.log y : ℂ)
               theorem TableLiMellin.J_integrable {s : ℂ} (hs : 1 < s.re) :
                 IntegrableOn (fun y : ℝ => (y : ℂ) ^ (-s) / (Real.log y : ℂ)) (Set.Ioi 2)
               TableLiPart.Li_mellin_integrable, TableLiPart.mellin_Li (B7.2.6, statements there)
               theorem Nat.measurable_floor : Measurable (Nat.floor : R → ℕ)
               theorem measurable_from_nat {f : ℕ → α} : Measurable f
               theorem Complex.ofReal_cpow {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
                 ((x ^ y : ℝ) : ℂ) = (x : ℂ) ^ (y : ℂ)
               theorem Complex.cpow_add {x : ℂ} (y z : ℂ) (hx : x ≠ 0) : x ^ (y + z) = x ^ y * x ^ z
               theorem Set.Ioc_union_Ioi_eq_Ioi (h : a ≤ b) : Ioc a b ∪ Ioi b = Ioi a
               theorem integral_Ioi_cpow_of_lt {a : ℂ} (ha : a.re < -1) {c : ℝ} (hc : 0 < c) :
                 (∫ t : ℝ in Ioi c, (t : ℂ) ^ a) = -(c : ℂ) ^ (a + 1) / (a + 1)
               theorem Nat.floor_le (ha : 0 ≤ a) : (⌊a⌋₊ : R) ≤ a
    Module.    `Stage3/TableHMellin.lean`, namespace `TableHMellin`, slug `b727`; imports
               `Stage3.TablePiR`, `Stage3.TableLiMellin`, `Stage3.TableLiPart`.
               Pinned: PiR_mellin_integrable, H_mellin_integrable, mellin_H.
    Open.      none. Depends on B7.2.6 committed. Next: B7.2.8, M holomorphic on `re s > σ_c`
               and R holomorphic off θ.

### B7.2.8 A Mellin transform is holomorphic right of a point of integrability — PROVED (unit 0637: `TableMellinHolo.Mk_integrable`, `Mk_hasDerivAt`, `iteratedDeriv_Mk`, `Mk_real`, with `logpow_rpow_le`, `integrand_norm_le`, `Mk_differentiableOn`; first build clean)

Generic in `H`, so it needs nothing of the rung and B7.2.9 (Landau's lemma) quotes it as is.
`Mk H X 0` is B7.2.7's `M` when `H = TableHMellin.H C θ` (`pow_zero`, `mul_one`), read in B7.2.10.

    Objects.   H : ℝ → ℝ with `(H · : ℂ)` a.e.-strongly measurable on `Ioi X`, `1 ≤ X`, and one
               real σ₀ with `y ↦ H y · y^(−σ₀−1)` integrable on `Ioi X`.
               `Mk H X k s = ∫_{(X,∞)} H y · (−log y)^k · y^(−s−1)`; the k-th derivative of `Mk 0`.
               The pattern is `Stage3/LandauTaylor.lean` (mellinLog for G), with the crude
               bound on G replaced by the integrability at σ₀.
    Sizes.     At `re z ≥ σ₀ + δ`: `‖H y (−log y)^k y^(−z−1)‖ = |H y| y^(−σ₀−1) · (log y)^k y^(−(re z − σ₀))
               ≤ ((k/δ)^k + 1) · |H y| y^(−σ₀−1)`, since `(log y)^k ≤ (k/δ)^k y^δ` on y ≥ 1
               (`Real.log_le_rpow_div` at ε = δ/k). Lost-factor check: the factor `(k/δ)^k` grows
               with k, but k is fixed in each lemma; nothing here sums over k (B7.2.9 sums the
               Taylor series through Mathlib's `hasSum_taylorSeries_on_ball`, which needs no bound
               on the derivatives). None lost.
               By hand, k = 2, δ = 1, y = e²: `(log y)² y^(−1) = 4/e² = 0.541 ≤ (2/1)² + 1 = 5`;
               the maximum over y is `(k/(eδ))^k = (2/e)² = 0.541`.
    Regime.    K1: 1 ≤ X.  K2: `AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Ioi X))`.
               K3: `IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Ioi X)`.  K4: σ₀ < s.re.  K5: 0 < δ.
    Defs.      Mk (H : ℝ → ℝ) (X : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
                 ∫ y in Set.Ioi X, (H y : ℂ) * (-(Real.log y : ℂ)) ^ k * (y : ℂ) ^ (-s - 1)
    Theorems.  logpow_rpow_le {k : ℕ} {δ y : ℝ} (hδ : 0 < δ) (hy : 1 ≤ y) :
                 Real.log y ^ k * y ^ (-δ) ≤ ((k : ℝ) / δ) ^ k + 1
               Mk_integrable {H : ℝ → ℝ} {X σ₀ : ℝ} (hX : 1 ≤ X)
                 (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
                 (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Set.Ioi X))
                 (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
                 IntegrableOn (fun y : ℝ => (H y : ℂ) * (-(Real.log y : ℂ)) ^ k * (y : ℂ) ^ (-s - 1))
                   (Set.Ioi X)
               Mk_hasDerivAt (hX hm hint as above) (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
                 HasDerivAt (Mk H X k) (Mk H X (k + 1) s) s
               Mk_differentiableOn (hX hm hint as above) :
                 DifferentiableOn ℂ (Mk H X 0) {s : ℂ | σ₀ < s.re}
               iteratedDeriv_Mk (hX hm hint as above) (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
                 iteratedDeriv k (Mk H X 0) s = Mk H X k s
               Mk_real (H : ℝ → ℝ) (X : ℝ) (hX : 0 ≤ X) (σ : ℝ) (k : ℕ) :
                 Mk H X k (σ : ℂ) = (-1) ^ k *
                   ((∫ y in Set.Ioi X, H y * Real.log y ^ k * y ^ (-σ - 1) : ℝ) : ℂ)
    Proof.     logpow_rpow_le: k = 0: `pow_zero, one_mul`, `y^(−δ) ≤ 1` (`Real.rpow_le_one_of_one_le_of_nonpos`),
               and `1 ≤ 0^0 + 1 = 2`. k ≥ 1: ε := δ/k > 0; `Real.log_le_rpow_div (y ≥ 0) hε` gives
               `log y ≤ (k/δ)·y^(δ/k)`; `pow_le_pow_left₀ (log_nonneg) _ k`; `mul_pow`;
               `(y^(δ/k))^k = y^δ` by `← Real.rpow_natCast`, `← Real.rpow_mul`, `(δ/k)·k = δ`
               (`field_simp`); then `y^δ·y^(−δ) = 1` by `← Real.rpow_add`, `add_neg_cancel`,
               `Real.rpow_zero`; add `0 ≤ 1`.
               Mk_integrable: δ := s.re − σ₀. `Integrable.mono'` with `((k/δ)^k + 1) * ‖H y * y^(−σ₀−1)‖`
               (`hint.norm.const_mul`); measurability `hm.mul` of the measurable
               `y ↦ (−log y)^k · y^(−s−1)` (`Real.measurable_log`, `Complex.measurable_ofReal`,
               `Measurable.pow_const`, as unit 0633 did). Pointwise on y > X ≥ 1: `norm_mul`,
               `norm_pow`, `norm_neg`, `Complex.norm_real`, `Complex.norm_cpow_eq_rpow_re_of_pos`;
               `y^(−σ−1) = y^(−σ₀−1) · y^(−δ)` (`← Real.rpow_add`, `ring_nf` on the exponent);
               then logpow_rpow_le, factorwise `mul_le_mul_of_nonneg_left` (DESIGN § 2: no nlinarith).
               Mk_hasDerivAt: `LandauTaylor.mellinLog_hasDerivAt`'s proof (`Stage3/LandauTaylor.lean:104–144`)
               with μ := `volume.restrict (Ioi X)`, the ball of radius `δ/2` with δ := s.re − σ₀
               (`hball`: every x in it has `σ₀ + δ/2 ≤ x.re`, its proof verbatim with `1` read as σ₀),
               bound := `((((k+1 : ℕ) : ℝ) / (δ/2)) ^ (k+1) + 1) * ‖H y * y ^ (-σ₀ - 1)‖`, its
               integrability `hint.norm.const_mul _`. The pointwise derivative is that file's
               lines 134–143 verbatim (typed `h1 : HasDerivAt (fun z : ℂ => -z - 1) (-1) x`, then
               `const_cpow`, `const_mul`, `congr_deriv`, `Complex.ofReal_log`, `ring`).
               Mk_differentiableOn: `fun s hs => (Mk_hasDerivAt … 0 hs).differentiableAt.differentiableWithinAt`.
               iteratedDeriv_Mk: `LandauTaylor.iteratedDeriv_Phi`'s proof (`:148–163`), base case
               `iteratedDeriv_zero`, step with the open set `{z | σ₀ < z.re}`
               (`isOpen_lt continuous_const Complex.continuous_re`), `Filter.EventuallyEq.deriv_eq`,
               and `(Mk_hasDerivAt … k hs).deriv`.
               Mk_real: `LandauTaylor.mellinLog_real`'s proof (`:165–176`) verbatim with `Ioi X`
               and `H` for `G`; `0 ≤ y` from `X ≥ 0`.
    Composes.  lemma Real.log_le_rpow_div {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) : log x ≤ x ^ ε / ε
               Real.rpow_mul {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) : x ^ (y * z) = (x ^ y) ^ z
               Real.rpow_natCast (x : ℝ) (n : ℕ) : x ^ (n : ℝ) = x ^ n   (grep before use)
               Real.rpow_add (hx : 0 < x) (y z : ℝ) : x ^ (y + z) = x ^ y * x ^ z
               pow_le_pow_left₀ (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n (grep before use)
               theorem hasDerivAt_integral_of_dominated_loc_of_deriv_le (… as quoted in B7.2.4)
               theorem Complex.norm_cpow_eq_rpow_re_of_pos {x : ℝ} (hx : 0 < x) (y : ℂ) :
                 ‖(x : ℂ) ^ y‖ = x ^ y.re
               theorem Integrable.mono' (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ)
                 (h : ∀ᵐ a ∂μ, ‖f a‖ ≤ g a) : Integrable f μ
               (open `Stage3/LandauTaylor.lean` lines 104–176 only, for the three proofs copied)
    Module.    `Stage3/TableMellinHolo.lean`, namespace `TableMellinHolo`, slug `b728`; `import Mathlib`.
               Pinned: Mk_integrable, Mk_hasDerivAt, iteratedDeriv_Mk, Mk_real.
    Open.      none. No dependency. Next: B7.2.9, Landau's lemma for a nonnegative H.

### B7.2.9 Landau's lemma for a nonnegative H — PROVED (unit 0639: `TableLandauLemma.moment_integrable`, `iteratedDeriv_eq_Mk`, `landau_extend`, with `exp_series_pointwise`; `iteratedDeriv_eq_Mk` drops P6, unused (TRAPS row 20), and the block's `integral_mul_left` is `integral_const_mul`)

If H ≥ 0, its Mellin integral converges right of σc, and the transform continues
holomorphically to a disc around σc, then it converges somewhat left of σc. Generic in H;
it uses B7.2.8 only.

    Objects.   `TableMellinHolo.Mk H X k` (B7.2.8). σ₁ := σc + r/4 (the Taylor centre),
               t := r/2, z := σ₁ − t = σc − r/4 (the point left of σc). The real moments
               `I n = ∫_{(X,∞)} H y · (log y)^n · y^(−σ₁−1) ≥ 0`, and
               `a n = t^n/n! · I n`. The functions `Fn n y = H y · y^(−σ₁−1) · (t·log y)^n / n!`,
               each ≥ 0 on `Ioi X` with `∫ Fn n = a n`, and `Σ_n Fn n y = H y · y^(−z−1)`.
    Sizes.     `|z − σ₁| = r/2 < 3r/4`, and `ball σ₁ (3r/4) ⊆ ball σc r` since `3r/4 + r/4 ≤ r`.
               The Taylor terms at z are `(n!)⁻¹(−t)^n · Mk n σ₁ = (n!)⁻¹(−t)^n(−1)^n I n = a n ≥ 0`
               (`Mk_real`), so the complex Taylor sum is a sum of nonnegative reals.
               Lost-factor check: none; the sum is exact (no bound on I n is used).
               By hand, H ≡ 1, X = 1: `I n = n!/σ₁^(n+1)`, so `Σ a n = (1/σ₁)·Σ (t/σ₁)^n
               = 1/(σ₁ − t)`, which is `∫_{(1,∞)} y^(−(σ₁−t)−1)`. With σ₁ = 1, t = 1/2: `Σ = 2`,
               and `∫_1^∞ y^(−3/2) = 2`.
    Regime.    P1: 1 ≤ X.  P2: `AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Ioi X))`.
               P3: `∀ y ∈ Ioi X, 0 ≤ H y`.  P4: `∀ σ : ℝ, σc < σ → IntegrableOn
               (fun y => H y * y ^ (-σ - 1)) (Ioi X)`.  P5: 0 < r.
               P6: `DifferentiableOn ℂ F (Metric.ball (σc : ℂ) r)`.
               P7: `∀ s ∈ Metric.ball (σc : ℂ) r, σc < s.re → F s = TableMellinHolo.Mk H X 0 s`.
    Defs.      none
    Theorems.  moment_integrable (P1 P2 P3) (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1))
                 (Set.Ioi X)) (n : ℕ) {σ : ℝ} (hσ : σ₀ < σ) :
                 IntegrableOn (fun y : ℝ => H y * Real.log y ^ n * y ^ (-σ - 1)) (Set.Ioi X)
               iteratedDeriv_eq_Mk (P1 P2 P4 P6 P7 as above) (n : ℕ) {s : ℂ}
                 (hs : s ∈ Metric.ball (σc : ℂ) r) (hre : σc < s.re) :
                 iteratedDeriv n F s = TableMellinHolo.Mk H X n s
               exp_series_pointwise (H : ℝ → ℝ) {y : ℝ} (hy : 0 < y) (t σ : ℝ) :
                 HasSum (fun n : ℕ => H y * y ^ (-σ - 1) * (t * Real.log y) ^ n / n.factorial)
                   (H y * y ^ (-(σ - t) - 1))
               landau_extend {H : ℝ → ℝ} {X σc r : ℝ} {F : ℂ → ℂ} (P1 … P7) :
                 ∃ σ : ℝ, σ < σc ∧ IntegrableOn (fun y : ℝ => H y * y ^ (-σ - 1)) (Set.Ioi X)
               (every theorem states P1–P7 by name and type in full, as on the Regime line)
    Proof.     moment_integrable: `(TableMellinHolo.Mk_integrable P1 P2 hint n (s := (σ:ℂ)) (by simpa)).norm`
               and `IntegrableOn.congr_fun` with the norm `= H y · (log y)^n · y^(−σ−1)` on Ioi X
               (`norm_mul`, `norm_pow`, `norm_neg`, `Complex.norm_real`, `abs_of_nonneg` P3 and
               `Real.log_nonneg` (y ≥ 1), `Complex.norm_cpow_eq_rpow_re_of_pos`, `(-(σ:ℂ) - 1).re = -σ - 1`).
               iteratedDeriv_eq_Mk: U := `ball (σc:ℂ) r ∩ {s | σc < s.re}`, open
               (`Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)`).
               Induction on n generalizing s, as `TableMellinHolo.iteratedDeriv_Mk`: base `iteratedDeriv_zero`
               and P7; step `iteratedDeriv_succ`, `heq : iteratedDeriv n F =ᶠ[𝓝 s] Mk H X n` by
               `filter_upwards [hU.mem_nhds ⟨hs, hre⟩]` and the hypothesis of induction,
               `heq.deriv_eq`, and `(TableMellinHolo.Mk_hasDerivAt P1 P2 (P4 σ' _) n _).deriv` at any
               σ' ∈ (σc, s.re), e.g. σ' := (σc + s.re)/2.
               exp_series_pointwise: `NormedSpace.expSeries_div_hasSum_exp (t * Real.log y)` with
               `← Real.exp_eq_exp_ℝ`, then `.mul_left (H y * y ^ (-σ - 1))` and `mul_div_assoc`;
               the value: `Real.exp (t * log y) = y ^ t` (`Real.rpow_def_of_pos hy`, `mul_comm`) and
               `y^(−σ−1) · y^t = y^(−(σ−t)−1)` (`← Real.rpow_add hy`, `ring_nf`).
               landau_extend: σ₁, t, z as in Objects; σ' := σc + r/8 for the integrability (P4).
               (1) `hF' : DifferentiableOn ℂ F (ball (σ₁:ℂ) (3*r/4)) := P6.mono (ball_subset_ball' _)`,
               `dist (σ₁:ℂ) σc = r/4` (`Complex.dist_eq`, `Complex.ofReal_sub`, `Complex.norm_real`).
               (2) `hT := Complex.hasSum_taylorSeries_on_ball hF' (hz : (z:ℂ) ∈ ball (σ₁:ℂ) (3*r/4))`.
               (3) Each term equals `((a n : ℝ) : ℂ)`: `iteratedDeriv_eq_Mk` at σ₁ (in the ball, re > σc),
               `TableMellinHolo.Mk_real H X (by linarith) σ₁ n`, `(z:ℂ) − σ₁ = ((−t : ℝ) : ℂ)`,
               `smul_eq_mul`, `push_cast`, `(−t)^n·(−1)^n = t^n` (`← mul_pow`, `neg_mul_neg`, `mul_one`),
               `ring`. So `Summable a` by `Complex.summable_ofReal.mp hT.summable` (after `funext`).
               (4) `∫ Fn n = a n`: `Fn n y = (t^n / n!) * (H y * log y ^ n * y^(−σ₁−1))` (`mul_pow`, `ring`),
               `integral_mul_left`; `Fn n` integrable from moment_integrable (σ₀ := σ', σ := σ₁).
               (5) g y := H y * y^(−z−1). On Ioi X, `g y = ∑' n, Fn n y` (`(exp_series_pointwise …).tsum_eq.symm`,
               z = σ₁ − t). Integrable: measurability of the real H from P2 by
               `hm' : AEStronglyMeasurable H _ := by simpa using Complex.continuous_re.comp_aestronglyMeasurable P2`
               (`Complex.ofReal_re` closes the `simpa`), times the measurable `y ↦ y^(−z−1)` by
               `(measurable_id.pow_const _).aestronglyMeasurable`. Finite integral: `hasFiniteIntegral_iff_ofReal` (g ≥ 0 a.e.);
               `∫⁻ ofReal (g y) = ∫⁻ ∑' ofReal (Fn n y)` (`ENNReal.ofReal_tsum_of_nonneg`, pointwise
               summable from (5)), `= ∑' ∫⁻ ofReal (Fn n y)` (`lintegral_tsum`, `AEMeasurable.ennreal_ofReal`),
               `= ∑' ofReal (a n)` (`ofReal_integral_eq_lintegral_ofReal` with (4)),
               `= ofReal (∑' a n) < ∞` (`ENNReal.ofReal_tsum_of_nonneg` with `Summable a`, `ENNReal.ofReal_lt_top`).
               Then `⟨z, by linarith, ⟨meas, finite⟩⟩` on `volume.restrict (Ioi X)`.
    Composes.  (from `Stage3/TableMellinHolo.lean`, unit 0637, namespace `TableMellinHolo`)
               def Mk (H : ℝ → ℝ) (X : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
                 ∫ y in Set.Ioi X, (H y : ℂ) * (-(Real.log y : ℂ)) ^ k * (y : ℂ) ^ (-s - 1)
               theorem Mk_integrable {H : ℝ → ℝ} {X σ₀ : ℝ} (hX : 1 ≤ X)
                 (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
                 (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Set.Ioi X))
                 (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
                 IntegrableOn (fun y : ℝ => (H y : ℂ) * (-(Real.log y : ℂ)) ^ k * (y : ℂ) ^ (-s - 1))
                   (Set.Ioi X)
               theorem Mk_hasDerivAt (hX hm hint as Mk_integrable) (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
                 HasDerivAt (Mk H X k) (Mk H X (k + 1) s) s
               theorem Mk_real (H : ℝ → ℝ) (X : ℝ) (hX : 0 ≤ X) (σ : ℝ) (k : ℕ) :
                 Mk H X k (σ : ℂ) = (-1) ^ k *
                   ((∫ y in Set.Ioi X, H y * Real.log y ^ k * y ^ (-σ - 1) : ℝ) : ℂ)
               (open `Stage3/TableMellinHolo.lean` at `iteratedDeriv_Mk` only, for its induction)
               lemma Complex.hasSum_taylorSeries_on_ball ⦃f : ℂ → E⦄ ⦃c : ℂ⦄ ⦃r : ℝ⦄
                 (hf : DifferentiableOn ℂ f (Metric.ball c r)) ⦃z : ℂ⦄ (hz : z ∈ Metric.ball c r) :
                 HasSum (fun n : ℕ ↦ (n ! : ℂ)⁻¹ • (z - c) ^ n • iteratedDeriv n f c) (f z)
                 (`Analysis/Complex/TaylorSeries.lean:45`)
               theorem NormedSpace.expSeries_div_hasSum_exp (x : 𝔸) : HasSum (fun n => x ^ n / n !) (exp x)
               theorem Real.exp_eq_exp_ℝ : Real.exp = NormedSpace.exp
               theorem Complex.summable_ofReal {f : α → ℝ} :
                 (Summable (fun x => (f x : ℂ)) L) ↔ Summable f L       (`Analysis/Complex/Basic.lean:603`)
               theorem Metric.ball_subset_ball' (h : ε₁ + dist x y ≤ ε₂) : ball x ε₁ ⊆ ball y ε₂
               theorem ENNReal.ofReal_tsum_of_nonneg {f : α → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n)
                 (hf : Summable f) : ENNReal.ofReal (∑' n, f n) = ∑' n, ENNReal.ofReal (f n)
               theorem MeasureTheory.lintegral_tsum [Countable β] {f : β → α → ℝ≥0∞}
                 (hf : ∀ i, AEMeasurable (f i) μ) : ∫⁻ a, ∑' i, f i a ∂μ = ∑' i, ∫⁻ a, f i a ∂μ
               theorem MeasureTheory.ofReal_integral_eq_lintegral_ofReal {f : α → ℝ}
                 (hfi : Integrable f μ) (f_nn : 0 ≤ᵐ[μ] f) :
                 ENNReal.ofReal (∫ x, f x ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ
               theorem MeasureTheory.hasFiniteIntegral_iff_ofReal {f : α → ℝ} (h : 0 ≤ᵐ[μ] f) :
                 HasFiniteIntegral f μ ↔ (∫⁻ a, ENNReal.ofReal (f a) ∂μ) < ∞
               theorem Continuous.comp_aestronglyMeasurable {g : β → γ} {f : α → β} (hg : Continuous g)
                 (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x => g (f x)) μ
               theorem Measurable.pow_const (hf : Measurable f) (c : γ) : Measurable fun x => f x ^ c
    Module.    `Stage3/TableLandauLemma.lean`, namespace `TableLandauLemma`, slug `b729`; imports
               `Stage3.TableMellinHolo`. Pinned: moment_integrable, iteratedDeriv_eq_Mk, landau_extend.
    Open.      none. Depends on B7.2.8 committed. Next: B7.2.10, the assembly.

### B7.2.10 Φ, and ζ ≠ 0 wherever H's Mellin integral converges — PROVED (unit 0640: `TablePhi.Z_differentiable`, `exp_Phi`, `exp_Phi_of_integrable`, `zeta_ne_zero_of_integrable`, with `Z_eq`, `Z_differentiableAt_of_ne`, `H_aesm`, `H_aesm_ofReal`, `M_eq_Mk`, `R_differentiableOn`, `Eent_differentiable`, `Phi_differentiableOn`; first build clean, and the copied `zetaE_differentiableAt_of_ne` is a theorem off the Theorems line)

Steps 2–4 of the re-pricing. If `H·y^(−σ−1)` is integrable on `(X, ∞)` for every σ > σ₀ ≥ θ,
then `exp Φ = (s − 1)ζ(s)` on `re s > σ₀`, so ζ has no zero there except at s = 1.

    Objects.   `TableHMellin.H, M, R` (B7.2.7), `TableLiMellin.J, Eent, J_eq` (B7.2.4),
               `TableLogZeta.exp_LSeries_lz` (B7.2.3), `TableMellinHolo.Mk` (B7.2.8).
               `Z` is `(s − 1)ζ(s)` with the value 1 filled in at s = 1: `Slice3.zetaE`
               (`Stage3/LineBound.lean:369`), copied with its two proofs, since LineBound's
               imports are heavy. `Phi C θ X s = s·M(s) − R(s) + Eent(s)`. On `re s > 1`:
               `Phi = L(lz,s) − J(s) + Eent(s) = L(lz,s) + log(s − 1)` (mellin_H, J_eq), so
               `exp Phi = ζ(s)·(s − 1) = Z s`. The connecting lemma to the rung is
               zeta_ne_zero_of_integrable, which is `StmtLandauPi`'s conclusion once B7.2.11
               gives the integrability for every σ > θ.
    Sizes.     None compared; identities and the identity theorem. Lost-factor check: none.
               By hand, s = 2: `log(s − 1) = 0`, so `exp L(lz, 2) = ζ(2) = π²/6 = 1.6449`;
               `L(lz, 2) = log 1.6449 = 0.4977`, and its first terms `1/4 + 1/9 + 1/32 + 1/25
               + 1/49 + 1/192 + 1/162 = 0.4643` increase toward it.
    Regime.    F1: 2 ≤ X.  F2: θ < 1.  F3: θ ≤ σ₀.
               F4: `∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1))
               (Set.Ioi X)`.  F5: 1 ≤ X (measurability only).
    Defs.      Z : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
               Phi (C θ X : ℝ) (s : ℂ) : ℂ :=
                 s * TableHMellin.M C θ X s - TableHMellin.R C θ X s + TableLiMellin.Eent s
    Theorems.  Z_eq {s : ℂ} (hs : s ≠ 1) : Z s = (s - 1) * riemannZeta s
               Z_differentiable : Differentiable ℂ Z
               H_aesm {C θ X : ℝ} (hX : 1 ≤ X) :
                 AEStronglyMeasurable (TableHMellin.H C θ) (volume.restrict (Set.Ioi X))
               H_aesm_ofReal {C θ X : ℝ} (hX : 1 ≤ X) :
                 AEStronglyMeasurable (fun y => (TableHMellin.H C θ y : ℂ)) (volume.restrict (Set.Ioi X))
               M_eq_Mk (C θ X : ℝ) (s : ℂ) :
                 TableHMellin.M C θ X s = TableMellinHolo.Mk (TableHMellin.H C θ) X 0 s
               R_differentiableOn {C θ X : ℝ} (hX : 2 ≤ X) :
                 DifferentiableOn ℂ (TableHMellin.R C θ X) {s : ℂ | θ < s.re}
               Eent_differentiable : Differentiable ℂ TableLiMellin.Eent
               exp_Phi {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
                 Complex.exp (Phi C θ X s) = Z s
               Phi_differentiableOn {C θ X σ₀ : ℝ} (hX : 2 ≤ X) (hσ₀ : θ ≤ σ₀)
                 (hint : ∀ σ : ℝ, σ₀ < σ →
                   IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X)) :
                 DifferentiableOn ℂ (Phi C θ X) {s : ℂ | σ₀ < s.re}
               exp_Phi_of_integrable {C θ X σ₀ : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hσ₀ : θ ≤ σ₀)
                 (hint : as Phi_differentiableOn, written out) {s : ℂ} (hs : σ₀ < s.re) :
                 Complex.exp (Phi C θ X s) = Z s
               zeta_ne_zero_of_integrable {C θ X σ₀ : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hσ₀ : θ ≤ σ₀)
                 (hint : as Phi_differentiableOn, written out) {s : ℂ} (hs : σ₀ < s.re)
                 (hs1 : s ≠ 1) : riemannZeta s ≠ 0
               (the module states `hint` in full on each line; "as" here only saves the block's width)
    Proof.     Z_eq, Z_differentiable: `Slice3.zetaE_eq`, `zetaE_differentiableAt_of_ne`,
               `zetaE_differentiable` (`Stage3/LineBound.lean:372–396`), verbatim with `Z` for
               `zetaE` and `riemannZeta` for `ζ` (open those lines only).
               H_aesm: `H C θ` is `fun y => PiR y − Li y + C * y ^ θ` (`rfl`/`show`); then
               `(TableHMellin.PiR_measurable.aestronglyMeasurable.sub hLi).add
               ((measurable_id.pow_const θ).aestronglyMeasurable.const_mul C)`, with
               `hLi := (ContinuousOn Stage3.Li (Ioi X)).aestronglyMeasurable measurableSet_Ioi` from
               `fun y hy => (Stage3.hasDerivAt_Li (by linarith [hy.out])).continuousAt.continuousWithinAt`
               (as `TableLiPart.lean:42–43`). H_aesm_ofReal: `Complex.continuous_ofReal.comp_aestronglyMeasurable`.
               M_eq_Mk: `simp only [TableHMellin.M, TableMellinHolo.Mk, pow_zero, mul_one]`.
               R_differentiableOn: unfold R. `P₀ X` is `fun z => ∫ y in Ioc 1 X, (PiR y : ℂ) * y^(−z)`
               at `z = s + 1` (`-(s + 1)` is P₀'s own exponent): `TableFinMellin.finMellin_differentiable
               one_pos _ (B := X + 1)` with the bound `‖(PiR y : ℂ)‖ = PiR y ≤ y + 1 ≤ X + 1`
               (`Complex.norm_real`, `abs_of_nonneg (PiR_nonneg y)`, `TableHMellin.PiR_le`), composed
               with `differentiable_id.add_const 1`. `J₀ X` likewise at `z = s` with `a = 2`,
               `f y = ((Real.log y)⁻¹ : ℂ)`, bound `(Real.log 2)⁻¹` (`inv_le_inv₀`, `Real.log_le_log`,
               `Real.log_pos`, y > 2). Measurability: `(Complex.measurable_ofReal.comp
               TableHMellin.PiR_measurable).aestronglyMeasurable` and
               `(Complex.measurable_ofReal.comp Real.measurable_log.inv).aestronglyMeasurable`
               (`Complex.ofReal_inv` under `simp`). `X^(−s)`, `X^(θ−s)`: `DifferentiableAt.const_cpow`
               with `Or.inl (X ≠ 0)`. Division by `s − θ`: nonzero since `(s − θ).re = s.re − θ > 0`.
               Assemble with `.mul`, `.sub`, `.add`, `.div` at each point, `DifferentiableAt.differentiableWithinAt`.
               Eent_differentiable: `fun s => ((TableLiMellin.hasDerivAt_Eprim s).differentiableAt).add_const _`
               after `show` of `Eent`'s body (`Eent s = Eprim s + (J 2 − Eprim 2)`).
               exp_Phi: `s ≠ 1` and `s − 1 ≠ 0` from re; `Phi = L − J + Eent` by `TableHMellin.mellin_H` and
               `ring`; `J_eq hs` turns it into `L + log(s − 1)`; `Complex.exp_add`,
               `TableLogZeta.exp_LSeries_lz hs`, `Complex.exp_log`, `Z_eq`, `mul_comm`.
               Phi_differentiableOn: at s with σ₀ < re s, σ' := (σ₀ + s.re)/2; `M_eq_Mk` (funext) and
               `TableMellinHolo.Mk_differentiableOn (by linarith) (H_aesm_ofReal _) (hint σ' _)` on the
               open `{z | σ' < z.re}` (`isOpen_lt continuous_const Complex.continuous_re`), `.differentiableAt`
               by `IsOpen.mem_nhds`; `R_differentiableOn hX` at s (θ ≤ σ₀ < re s), also by `.differentiableAt`
               on the open `{z | θ < z.re}`; `Eent_differentiable s`. Then `differentiableAt_id.mul`, `.sub`, `.add`.
               exp_Phi_of_integrable: U := `{z | σ₀ < z.re}`, preconnected by `(convex_halfSpace_re_gt σ₀).isPreconnected`,
               open. f := `fun z => Complex.exp (Phi C θ X z)`, analytic on U by
               `(Phi_differentiableOn …).cexp.analyticOnNhd hU` (`DifferentiableOn.cexp`); g := Z by
               `Z_differentiable.differentiableOn.analyticOnNhd hU`. z₀ := `((|σ₀| + 2 : ℝ) : ℂ)`, in U and
               with re > 1 (`le_abs_self`). `f =ᶠ[𝓝 z₀] g`: `filter_upwards [(isOpen_lt continuous_const
               Complex.continuous_re).mem_nhds (_ : (1:ℝ) < z₀.re)]` and `exp_Phi`. Then
               `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hU' h₀ hfg hs`.
               zeta_ne_zero_of_integrable: `Z s ≠ 0` from `exp_Phi_of_integrable` and `Complex.exp_ne_zero`;
               `Z_eq hs1`; `right_ne_zero_of_mul`.
    Composes.  def TableHMellin.H (C θ : ℝ) (y : ℝ) : ℝ := TablePiR.PiR y - Stage3.Li y + C * y ^ θ
               def TableHMellin.M (C θ X : ℝ) (s : ℂ) : ℂ :=
                 ∫ y in Set.Ioi X, (H C θ y : ℂ) * (y : ℂ) ^ (-s - 1)
               def TableHMellin.P₀ (X : ℝ) (s : ℂ) : ℂ :=
                 ∫ y in Set.Ioc 1 X, (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-(s + 1))
               def TableHMellin.J₀ (X : ℝ) (s : ℂ) : ℂ :=
                 ∫ y in Set.Ioc 2 X, ((Real.log y)⁻¹ : ℂ) * (y : ℂ) ^ (-s)
               def TableHMellin.R (C θ X : ℝ) (s : ℂ) : ℂ :=
                 -s * P₀ X s - (Stage3.Li X : ℂ) * (X : ℂ) ^ (-s) + J₀ X s
                   + s * C * (X : ℂ) ^ ((θ : ℂ) - s) / (s - θ)
               theorem TableHMellin.PiR_nonneg (y : ℝ) : 0 ≤ TablePiR.PiR y
               theorem TableHMellin.PiR_le {y : ℝ} (hy : 0 ≤ y) : TablePiR.PiR y ≤ y + 1
               theorem TableHMellin.PiR_measurable : Measurable TablePiR.PiR
               theorem TableHMellin.mellin_H {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
                 s * M C θ X s = LSeries (fun n => (TablePiR.lz n : ℂ)) s - TableLiMellin.J s + R C θ X s
               def TableLiMellin.Eent (s : ℂ) : ℂ := Eprim s + (J 2 - Eprim 2)
               theorem TableLiMellin.hasDerivAt_Eprim (s : ℂ) : HasDerivAt Eprim (K s) s
               theorem TableLiMellin.J_eq {s : ℂ} (hs : 1 < s.re) : J s = Eent s - Complex.log (s - 1)
               theorem TableLogZeta.exp_LSeries_lz {s : ℂ} (hs : 1 < s.re) :
                 Complex.exp (LSeries (fun n => (TablePiR.lz n : ℂ)) s) = riemannZeta s
               theorem TableFinMellin.finMellin_differentiable {f : ℝ → ℂ} {a b B : ℝ} (ha : 0 < a)
                 (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
                 (hB : ∀ y ∈ Set.Ioc a b, ‖f y‖ ≤ B) :
                 Differentiable ℂ (fun z : ℂ => ∫ y in Set.Ioc a b, f y * (y : ℂ) ^ (-z))
               def TableMellinHolo.Mk (H : ℝ → ℝ) (X : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
                 ∫ y in Set.Ioi X, (H y : ℂ) * (-(Real.log y : ℂ)) ^ k * (y : ℂ) ^ (-s - 1)
               theorem TableMellinHolo.Mk_differentiableOn {H : ℝ → ℝ} {X σ₀ : ℝ} (hX : 1 ≤ X)
                 (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
                 (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Set.Ioi X)) :
                 DifferentiableOn ℂ (Mk H X 0) {s : ℂ | σ₀ < s.re}
               theorem Stage3.hasDerivAt_Li {y : ℝ} (hy : 1 < y) : HasDerivAt Li (1 / Real.log y) y
                 (`Stage3/RowLeaves.lean:42`)
               theorem AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq {f g : E → F} {U : Set E}
                 (hf : AnalyticOnNhd 𝕜 f U) (hg : AnalyticOnNhd 𝕜 g U) (hU : IsPreconnected U)
                 {z₀ : E} (h₀ : z₀ ∈ U) (hfg : f =ᶠ[𝓝 z₀] g) : EqOn f g U
               theorem DifferentiableOn.analyticOnNhd {s : Set ℂ} {f : ℂ → E}
                 (hd : DifferentiableOn ℂ f s) (hs : IsOpen s) : AnalyticOnNhd ℂ f s
               theorem convex_halfSpace_re_gt : Convex ℝ { c : ℂ | r < c.re }
               protected theorem Convex.isPreconnected {s : Set E} (h : Convex ℝ s) : IsPreconnected s
               theorem analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt {f : ℂ → E} {c : ℂ}
                 (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z) (hc : ContinuousAt f c) : AnalyticAt ℂ f c
               lemma riemannZeta_residue_one :
                 Tendsto (fun s ↦ (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1)
               theorem Complex.exp_log {x : ℂ} (hx : x ≠ 0) : exp (log x) = x
               theorem Complex.exp_add : exp (x + y) = exp x * exp y
    Module.    `Stage3/TablePhi.lean`, namespace `TablePhi`, slug `b7210`; imports `Stage3.TableHMellin`,
               `Stage3.TableMellinHolo`, `Stage3.TableLogZeta`, `Stage3.TableFinMellin`.
               Pinned: Z_differentiable, exp_Phi, exp_Phi_of_integrable, zeta_ne_zero_of_integrable.
    Open.      none. Depends on B7.2.7 committed. Next: B7.2.11, the sign and the extension
               (steps 5–7), `StmtLandauPi`.

### B7.2.11 The sign, the extension, and `StmtLandauPi` — PROVED (unit 0642: `TableLandauClose.Z_ne_zero_at`, `extend`, `integrable_all`, `stmtLandauPi`, `rh_of_table`, with `integrable_mono`, `integrable_two`; the Proof line's `hE := TablePhi.exp_Phi_of_integrable hX hθ hσc.le hint` leaves the implicit `s` open, and the module states `hE` with its binder, TRAPS row 156)

Steps 5–7 of the re-pricing. With `I σ` for `IntegrableOn (fun y => TableHMellin.H C θ y *
y ^ (-σ - 1)) (Set.Ioi X)`: let σc be the infimum of `{σ | θ ≤ σ ∧ I σ}`. If σc > θ, the sign of
H gives `Z σc ≠ 0`, a logarithm of Z extends M across σc, and Landau's lemma (B7.2.9) puts a
point of integrability left of σc, against the infimum. So `I σ` for every σ > θ, and B7.2.10
gives `StmtLandauPi`. With B7.2.1, RH follows from the table's rows from below.

    Objects.   `TableHMellin.H, M, R, H_nonneg, H_mellin_integrable` (B7.2.7);
               `TablePhi.Z, Phi, H_aesm, H_aesm_ofReal, M_eq_Mk, R_differentiableOn,
               Eent_differentiable, Phi_differentiableOn, exp_Phi_of_integrable,
               zeta_ne_zero_of_integrable` (B7.2.10); `TableMellinHolo.Mk, Mk_real` (B7.2.8);
               `TableLandauLemma.landau_extend` (B7.2.9); `TablePiR.piRLower_of_piLower` (B7.2.2);
               `TableLandauPi.StmtLandauPi, rh_of_rowsLower` (B7.2.1). The connecting lemma to the
               rung is stmtLandauPi, whose statement is `TableLandauPi.StmtLandauPi` itself.
               `g s = −R s + Eent s`, so `Phi s = s·M(s) + g s` (`ring`).
    Sizes.     The sign: at real σ > σc, `M σ = ∫ H·y^(−σ−1) ≥ 0` (`Mk_real` at k = 0), so
               `re Phi σ = σ·M σ + re g σ ≥ −‖g σ‖ ≥ −(‖g σc‖ + 1) =: −K` once `‖g σ − g σc‖ < 1`, and
               `‖Z σ‖ = exp(re Phi σ) ≥ exp(−K)`. If `Z σc = 0`, continuity gives `‖Z σ‖ < exp(−K)` near σc.
               The radius: `r = min r₁ (σc − θ)`, so the ball has `re > θ`, avoids 0 (θ ≥ 0) and the zeros
               of Z. Lost-factor check: none; only signs and continuity, no size of a moment.
               By hand: θ = 0.6, σc = 0.8, r₁ = 0.5: r = 0.2, the ball's re lies in (0.6, 1.0), all > θ,
               σ₁ = σc + r/2 = 0.9 ∈ V. And K: `‖g σc‖ = 3` gives K = 4, `exp(−4) = 0.0183 > 0`.
    Regime.    G1: 2 ≤ X.  G2: θ < 1.  G3: 0 ≤ θ.  G4: `∀ y ∈ Set.Ioi X, 0 ≤ TableHMellin.H C θ y`.
               G5: θ < σc.  G6: `∀ σ : ℝ, σc < σ → I σ` (written out in the module).  G7: `TablePhi.Z σc ≠ 0`.
    Defs.      none
    Theorems.  (each states `I σ` written out; the block abbreviates it)
               integrable_mono {C θ X : ℝ} (hX : 1 ≤ X) (hH : G4) {σ σ' : ℝ} (hσ : σ ≤ σ')
                 (h : I σ) : I σ'
               integrable_two {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hH : G4) : I 2
               Z_ne_zero_at {C θ X σc : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hθ0 : 0 ≤ θ) (hH : G4)
                 (hσc : θ < σc) (hint : G6) : TablePhi.Z σc ≠ 0
               extend {C θ X σc : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hθ0 : 0 ≤ θ) (hσc : θ < σc)
                 (hint : G6) (hZ : TablePhi.Z σc ≠ 0) :
                 ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (σc : ℂ) r) ∧
                   ∀ s ∈ Metric.ball (σc : ℂ) r, σc < s.re →
                     F s = TableMellinHolo.Mk (TableHMellin.H C θ) X 0 s
               integrable_all {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hθ0 : 0 ≤ θ) (hH : G4) :
                 ∀ σ : ℝ, θ < σ → I σ
               stmtLandauPi : TableLandauPi.StmtLandauPi
               rh_of_table (hR : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → TableLower.StmtRowsLower θ) :
                 RiemannHypothesis
    Proof.     integrable_mono: `Integrable.mono' h` with measurability
               `(TablePhi.H_aesm hX).mul (measurable_id.pow_const (-σ' - 1)).aestronglyMeasurable` and the bound
               by `(ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => _)`:
               `Real.norm_eq_abs`, `abs_of_nonneg (mul_nonneg (hH y hy) (Real.rpow_nonneg _ _))`, then
               `mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (1 ≤ y) (by linarith)) (hH y hy)`.
               integrable_two: `hI := TableHMellin.H_mellin_integrable hX hθ (s := 2) (by norm_num)`;
               `IntegrableOn.congr_fun hI.norm _ measurableSet_Ioi`, pointwise on y > X:
               `norm_mul`, `Complex.norm_real`, `Real.norm_eq_abs`, `abs_of_nonneg (hH y hy)`,
               `Complex.norm_cpow_eq_rpow_re_of_pos (y > 0)`, and `(-(2 : ℂ) - 1).re = -2 - 1` by `norm_num`.
               Z_ne_zero_at: hE := `TablePhi.exp_Phi_of_integrable hX hθ hσc.le hint`. g is continuous at σc:
               `TablePhi.R_differentiableOn hX` is DifferentiableAt at σc on the open `{z | θ < z.re}`, and
               `TablePhi.Eent_differentiable σc`; so `Metric.continuousAt_iff` at ε = 1 gives δ₂. By contradiction
               `hZ0 : Z σc = 0`; `Metric.continuousAt_iff` for Z (`TablePhi.Z_differentiable.continuous.continuousAt`)
               at ε = `Real.exp (-K)` gives δ₁. σ := σc + min δ₁ δ₂ / 2; `dist (σ:ℂ) σc = min δ₁ δ₂ / 2`
               (`Complex.dist_eq`, `← Complex.ofReal_sub`, `Complex.norm_real`, `abs_of_pos`) `< δ₁, δ₂`.
               Then `‖Z σ‖ = ‖exp (Phi σ)‖ = Real.exp (Phi σ).re` (hE, `Complex.norm_exp`); `Phi σ = σ * M σ + g σ`
               (`simp only [TablePhi.Phi]; ring`); `M σ = ((∫ y in Ioi X, H y * y^(−σ−1) : ℝ) : ℂ)` by
               `TablePhi.M_eq_Mk`, `TableMellinHolo.Mk_real _ X (by linarith) σ 0`, `pow_zero`, `one_mul`,
               `mul_one`; so `(σ * M σ).re = σ * ∫… ≥ 0` (`← Complex.ofReal_mul`, `Complex.ofReal_re`,
               `mul_nonneg`, `setIntegral_nonneg measurableSet_Ioi`). `-(‖g σc‖ + 1) ≤ (g σ).re` from
               `(abs_le.mp (Complex.abs_re_le_norm _)).1` and `norm_sub_norm_le (g σ) (g σc)` with the δ₂ bound;
               `Complex.add_re`, `Real.exp_le_exp.2`; against `‖Z σ‖ < Real.exp (-K)` (`hZ0`, `sub_zero`): `linarith`.
               extend: r₁ from `Metric.continuousAt_iff` for Z at ε = ‖Z σc‖ (`norm_pos_iff.2 hZ`); on the ball
               `Z s ≠ 0` (if `Z s = 0` then `‖Z σc‖ < ‖Z σc‖` by `dist_comm`, `Complex.dist_eq`, `norm_sub_rev`, `sub_zero`).
               r := min r₁ (σc − θ), B := `Metric.ball (σc:ℂ) r`; `hBre : ∀ s ∈ B, θ < s.re` from
               `abs_lt.mp ((Complex.abs_re_le_norm (s - σc)).trans_lt _)` with `Complex.sub_re`, `Complex.ofReal_re`,
               `min_le_right`; `s ≠ 0` from `0 < s.re`. q := `fun s => deriv TablePhi.Z s / TablePhi.Z s`,
               DifferentiableOn on B by `(TablePhi.Z_differentiable.deriv.differentiableOn).div
               TablePhi.Z_differentiable.differentiableOn (Z ≠ 0)`; `⟨Lg, hLg⟩ := hq.isExactOn_ball`.
               V := `B ∩ {s | σc < s.re}`, open (`Metric.isOpen_ball.inter (isOpen_lt continuous_const
               Complex.continuous_re)`), preconnected (`((convex_ball _ _).inter (convex_halfSpace_re_gt σc)).isPreconnected`).
               hP := `TablePhi.Phi_differentiableOn hX hσc.le hint`. For s ∈ V, `deriv (Phi C θ X) s = q s`:
               `heq : (fun z => Complex.exp (Phi C θ X z)) =ᶠ[𝓝 s] TablePhi.Z` by `filter_upwards` on the open half
               plane and hE; `h1 := ((hP s _).differentiableAt (open mem_nhds)).hasDerivAt.cexp`; `heq.deriv_eq`
               and `h1.deriv` give `deriv Z s = exp (Phi s) * deriv Phi s`; `hE s _` and `Z s ≠ 0`;
               `eq_div_iff`, `mul_comm`. Then `IsOpen.eqOn_of_deriv_eq hV hV' (f := Lg)
               (g := fun z => Phi C θ X z + c)` with `c := Lg σ₁ − Phi C θ X σ₁`, σ₁ := `((σc + r/2 : ℝ) : ℂ) ∈ V`;
               `deriv Lg z = q z` (`(hLg z _).deriv`), `deriv (fun z => Phi z + c) z = deriv Phi z` (`deriv_add_const`);
               at σ₁ by `ring`. F := `fun s => (Lg s - c + TableHMellin.R C θ X s - TableLiMellin.Eent s) / s`.
               DifferentiableOn F B pointwise: `(hLg s hs).differentiableAt`, R by `TablePhi.R_differentiableOn hX`
               at s (open `{z | θ < z.re}`, `hBre`), `TablePhi.Eent_differentiable s`, `.div differentiableAt_id (s ≠ 0)`,
               `.differentiableWithinAt`. On V: `Lg s - c = Phi s`, `Phi s + R s − Eent s = s * M s`
               (`simp only [TablePhi.Phi]; ring`), `mul_div_cancel_left₀ _ (s ≠ 0)`, `TablePhi.M_eq_Mk`.
               integrable_all: S := `{σ : ℝ | θ ≤ σ ∧ I σ}`; `h2 : (2:ℝ) ∈ S` (`by linarith`, integrable_two);
               `hbdd : BddBelow S := ⟨θ, fun b hb => hb.1⟩`; σc := sInf S; `θ ≤ σc` by `le_csInf ⟨2, h2⟩ (fun b hb => hb.1)`;
               `hup : ∀ σ, σc < σ → I σ` by `exists_lt_of_csInf_lt ⟨2, h2⟩` and integrable_mono (`hX` gives 1 ≤ X).
               Given σ > θ: if σc < σ, hup. Else θ < σc (`lt_of_lt_of_le`). hZ := Z_ne_zero_at; `⟨r, hr, F, hF, hFM⟩ := extend`;
               `⟨σ', hσ', hI'⟩ := TableLandauLemma.landau_extend (by linarith) (TablePhi.H_aesm_ofReal (by linarith))
               hH hup hr F hF hFM`. σ'' := max σ' θ: `I σ''` (integrable_mono, `le_max_left`), `σ'' ∈ S` (`le_max_right`),
               `csInf_le hbdd _ : σc ≤ σ''`, against `max_lt hσ' hσc' : σ'' < σc`; `linarith`/`absurd`.
               stmtLandauPi: `intro θ hθ1 hθ2 hP s hs hs1`; `⟨C, x₀, hC⟩ := TablePiR.piRLower_of_piLower hP`;
               X := `max x₀ 2`; hH from `TableHMellin.H_nonneg hC ((le_max_left _ _).trans hy.out.le)`;
               `TablePhi.zeta_ne_zero_of_integrable (le_max_right _ _) hθ2 le_rfl
               (integrable_all (le_max_right _ _) hθ2 (by linarith) hH) hs hs1`.
               rh_of_table: `TableLandauPi.rh_of_rowsLower stmtLandauPi hR`.
    Composes.  def TableHMellin.H (C θ : ℝ) (y : ℝ) : ℝ := TablePiR.PiR y - Stage3.Li y + C * y ^ θ
               theorem TableHMellin.H_nonneg {C θ x₀ : ℝ}
                 (hC : ∀ x : ℝ, x₀ ≤ x → -(C * x ^ θ) ≤ TablePiR.PiR x - Stage3.Li x)
                 {y : ℝ} (hy : x₀ ≤ y) : 0 ≤ H C θ y
               theorem TableHMellin.H_mellin_integrable {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) {s : ℂ}
                 (hs : 1 < s.re) :
                 IntegrableOn (fun y : ℝ => (H C θ y : ℂ) * (y : ℂ) ^ (-s - 1)) (Set.Ioi X)
               (from `Stage3/TablePhi.lean`, unit 0640, namespace `TablePhi`)
               def Z : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
               def Phi (C θ X : ℝ) (s : ℂ) : ℂ :=
                 s * TableHMellin.M C θ X s - TableHMellin.R C θ X s + TableLiMellin.Eent s
               theorem Z_differentiable : Differentiable ℂ Z
               theorem H_aesm {C θ X : ℝ} (hX : 1 ≤ X) :
                 AEStronglyMeasurable (TableHMellin.H C θ) (volume.restrict (Set.Ioi X))
               theorem H_aesm_ofReal {C θ X : ℝ} (hX : 1 ≤ X) :
                 AEStronglyMeasurable (fun y => (TableHMellin.H C θ y : ℂ)) (volume.restrict (Set.Ioi X))
               theorem M_eq_Mk (C θ X : ℝ) (s : ℂ) :
                 TableHMellin.M C θ X s = TableMellinHolo.Mk (TableHMellin.H C θ) X 0 s
               theorem R_differentiableOn {C θ X : ℝ} (hX : 2 ≤ X) :
                 DifferentiableOn ℂ (TableHMellin.R C θ X) {s : ℂ | θ < s.re}
               theorem Eent_differentiable : Differentiable ℂ TableLiMellin.Eent
               theorem Phi_differentiableOn {C θ X σ₀ : ℝ} (hX : 2 ≤ X) (hσ₀ : θ ≤ σ₀)
                 (hint : ∀ σ : ℝ, σ₀ < σ →
                   IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X)) :
                 DifferentiableOn ℂ (Phi C θ X) {s : ℂ | σ₀ < s.re}
               theorem exp_Phi_of_integrable {C θ X σ₀ : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hσ₀ : θ ≤ σ₀)
                 (hint : ∀ σ : ℝ, σ₀ < σ →
                   IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X))
                 {s : ℂ} (hs : σ₀ < s.re) : Complex.exp (Phi C θ X s) = Z s
               theorem zeta_ne_zero_of_integrable {C θ X σ₀ : ℝ} (hX : 2 ≤ X) (hθ : θ < 1)
                 (hσ₀ : θ ≤ σ₀) (hint : as exp_Phi_of_integrable) {s : ℂ} (hs : σ₀ < s.re)
                 (hs1 : s ≠ 1) : riemannZeta s ≠ 0
               theorem TableMellinHolo.Mk_real (H : ℝ → ℝ) (X : ℝ) (hX : 0 ≤ X) (σ : ℝ) (k : ℕ) :
                 Mk H X k (σ : ℂ) = (-1) ^ k *
                   ((∫ y in Set.Ioi X, H y * Real.log y ^ k * y ^ (-σ - 1) : ℝ) : ℂ)
               theorem TableLandauLemma.landau_extend {H : ℝ → ℝ} {X σc r : ℝ} {F : ℂ → ℂ} (hX : 1 ≤ X)
                 (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
                 (hH : ∀ y ∈ Set.Ioi X, 0 ≤ H y)
                 (hint : ∀ σ : ℝ, σc < σ → IntegrableOn (fun y => H y * y ^ (-σ - 1)) (Set.Ioi X))
                 (hr : 0 < r) (hF : DifferentiableOn ℂ F (Metric.ball (σc : ℂ) r))
                 (hFM : ∀ s ∈ Metric.ball (σc : ℂ) r, σc < s.re → F s = TableMellinHolo.Mk H X 0 s) :
                 ∃ σ : ℝ, σ < σc ∧ IntegrableOn (fun y : ℝ => H y * y ^ (-σ - 1)) (Set.Ioi X)
                 (`Stage3/TableLandauLemma.lean`, unit 0639; checked word for word against the build)
               theorem TablePiR.piRLower_of_piLower {θ : ℝ} (h : TableLower.StmtPiLower θ) :
                 ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → -(C * x ^ θ) ≤ PiR x - Stage3.Li x
               def TableLandauPi.StmtLandauPi : Prop :=
                 ∀ θ : ℝ, 1 / 2 ≤ θ → θ < 1 → TableLower.StmtPiLower θ →
                   ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0
               theorem TableLandauPi.rh_of_rowsLower (hL : StmtLandauPi)
                 (hR : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → TableLower.StmtRowsLower θ) : RiemannHypothesis
               theorem Metric.continuousAt_iff [PseudoMetricSpace β] {f : α → β} {a : α} :
                 ContinuousAt f a ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃x : α⦄, dist x a < δ → dist (f x) (f a) < ε
               theorem _root_.IsOpen.eqOn_of_deriv_eq {f g : 𝕜 → G} (hs : IsOpen s)
                 (hs' : IsPreconnected s) (hf : DifferentiableOn 𝕜 f s) (hg : DifferentiableOn 𝕜 g s)
                 (hf' : s.EqOn (deriv f) (deriv g)) (hx : x ∈ s) (hfgx : f x = g x) : s.EqOn f g
               theorem _root_.DifferentiableOn.isExactOn_ball (hf : DifferentiableOn ℂ f (ball c r)) :
                 IsExactOn f (ball c r)
               def IsExactOn (f : ℂ → E) (U : Set ℂ) : Prop := ∃ g, ∀ z ∈ U, HasDerivAt g (f z) z
               theorem _root_.Differentiable.deriv {f : ℂ → E} (hf : Differentiable ℂ f) :
                 Differentiable ℂ (deriv f)
               theorem exists_lt_of_csInf_lt (hs : s.Nonempty) (hb : sInf s < b) : ∃ a ∈ s, a < b
               theorem csInf_le (h₁ : BddBelow s) (h₂ : a ∈ s) : sInf s ≤ a
                 (the `to_dual` of `le_csSup`, `Order/ConditionallyCompleteLattice/Basic.lean:197`)
               theorem le_csInf (h₁ : s.Nonempty) (h₂ : ∀ b ∈ s, a ≤ b) : a ≤ sInf s
                 (the `to_dual` of `csSup_le`, `:201`)
               theorem Complex.norm_exp (z : ℂ) : ‖exp z‖ = Real.exp z.re
               theorem Complex.abs_re_le_norm (z : ℂ) : |z.re| ≤ ‖z‖
               theorem Complex.dist_eq (z w : ℂ) : dist z w = ‖z - w‖
               theorem norm_sub_norm_le (a b : E) : ‖a‖ - ‖b‖ ≤ ‖a - b‖  (to_additive of `norm_div_norm_le'`)
               theorem convex_ball (a : E) (r : ℝ) : Convex ℝ (ball a r)  (`Analysis/Normed/Module/Convex.lean:63`)
               theorem convex_halfSpace_re_gt : Convex ℝ { c : ℂ | r < c.re }
               theorem setIntegral_nonneg (hs : MeasurableSet s) (hf : ∀ x, x ∈ s → 0 ≤ f x) :
                 0 ≤ ∫ x in s, f x ∂μ
               theorem Real.rpow_le_rpow_of_exponent_le (hx : 1 ≤ x) (hyz : y ≤ z) : x ^ y ≤ x ^ z
               theorem HasDerivAt.cexp (hf : HasDerivAt f f' x) :
                 HasDerivAt (fun x => Complex.exp (f x)) (Complex.exp (f x) * f') x
               theorem deriv_add_const (c : F) : deriv (fun y ↦ f y + c) x = deriv f x
               theorem Complex.norm_cpow_eq_rpow_re_of_pos {x : ℝ} (hx : 0 < x) (y : ℂ) :
                 ‖(x : ℂ) ^ y‖ = x ^ y.re
    Module.    `Stage3/TableLandauClose.lean`, namespace `TableLandauClose`, slug `b7211`; imports
               `Stage3.TablePhi`, `Stage3.TableLandauLemma`, `Stage3.TableLandauPi`.
               Pinned: Z_ne_zero_at, extend, integrable_all, stmtLandauPi, rh_of_table.
    Open.      none. Depends on B7.2.9 and B7.2.10 committed. Next: B7.3, the rows' bound.

### B7.3 The transfer on the table — OPEN

After B7.2 (unit 0642) this is the one open statement of the table route:
`TableLandauClose.rh_of_table (hR : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → TableLower.StmtRowsLower θ) : RiemannHypothesis`.
Measured, exploratory, unlogged (2026-11-28, rows 2–92 of `units/0596-edge-diagonal/run/pi_2pow.txt`, a = 1):
the row residual is `≥ −0.4612·2^(r/2)` at every row, and `≥ −0.0755·2^(r/2)` from row 10.

`StmtRowsLower θ` for every `θ > 1/2`: the rows of every ladder from below at size `2^(rθ)`.
This is the table-side form of `target_transfer.md` B6: what carries a row's residual
from below.

**Alpoge's parts, priced (2026-11-29, read at `riemann-hypothesis-src` 7c4ccbd).**
His repo has no file with `sorry`. It closes at `src/Main.lean:9`,
`theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh`.
Its toolchain is `v4.37.0-rc1`; ours is `v4.32.2`, so any part we take is a backport.
The chain starts from the table, so his closing theorem stays outside it; the parts we take are his mechanism.
The mechanism, from the files read:
- `New/Reduction/OneSidedBound.lean`, `Data.primeRemainder_le`:
  `R_{q₀}(x) ≤ φ(q₀)·log⁶ b / m + |R_{q₀}(x₁)| + log b·|R₁(x₁)|`, a bound from one side.
- `New/Reduction/PrimeSums.lean`, `totalRemainder_eq`: one weighted ramp sum over the places of
  `E` splits exactly into the remainder at `x` and remainders at the far scale `x₁ ≥ x^(10⁶)`.
- `New/Reduction/MainInequality.lean`, `star_inequality : D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5`:
  a covolume bounded from both sides (short vectors above, twists and the height of `Z(1)/Z(ξ)` below);
  the main amount cancels.
- `New/Reduction/Data/Sizes.lean`: `m ∈ [√x, 2√x]` gives the saving `x^(−1/2)`, and `m ^ 22 = 2 ^ s`,
  the `2^s` of the tower degree `towerDeg s = 3^c · 2^s`.
The table form of each piece is the B7.3 design: a far row near `10⁶·r` under a log saving, an exact
identity between the two rows whose main amounts cancel, and a gain near `2^(r/2)` from `m` lifts set by a power of 2.
Which table fact carries the identity is the open design question, put to Julian 2026-11-29.
Measured, exploratory, unlogged (2026-11-29, `rows_far.py` on the same rows, from row 10, `z_r = R_r / 2^(r/2)`):
pairing row `r` with row `2r` (37 pairs) gives `corr(z_r, z_2r) = 0.393` and `max(−z_r − |z_2r|) = 0.0650`;
row `3r` (21 pairs) gives `corr = −0.070` and `0.0715`. The envelope with no far row is `0.0755`.

**The table's exact cancellation, a candidate for the identity (2026-11-29, unchecked as a route).**
`EdgeDiagonal.fwdDiff_iter_two` (`lean/EdgeDiagonal.lean:43`): `(fwdDiff 1)^[d]` fixes `2^m`, so the shift
operator `E − 2` kills `2^m` exactly. `fwdDiff_iter_geom` (line 31) sends a zero's term `z^m` to `(z − 1)^d z^m`.
`ParityCell.prime_dvd_cell_prime_pow` (`lean/ParityCell.lean:63`): at depth `p^k` a cell is two rows mod `p`,
an integrality relation, the table's counterpart of a lattice's.
Measured, exploratory, unlogged (`rows_shift2.py`, rows 10–91, `T_m = N_{m+1} − 2N_m`):
`T_m / N_m` reads −0.0954, −0.0493, −0.0330, −0.0248 at m = 20, 40, 60, 80, and the Li part reads the same to
three places from m = 40; so `E − 2` takes the main term down by about `2/m`, a log factor per lift.
The residual of `T_m` against its Li part lies in `[−0.0944, 0.1494]·2^(m/2)`.

**Lifts, counted (2026-11-29).** The lifts must number about `2^(r/2)` to give the saving.
The depths at row `r` number at most `r`, so a lift per depth (the congruence at depth `p^k`) gives a log factor;
the shortfall is `2^(r/2)/r`, a size failure (CLAUDE.md, a lost factor is a design failure).
The ladders `a ∈ [1,2]` already in `StmtRowsLower` supply `2^(r/2)` sub-cells per row at spacing `2^(−r/2)`.
Measured, exploratory, unlogged (`subcells.py`, a numpy sieve to `2^25`, `a_j = 1 + j·2^(−m/2)`, c in units of `2^(m/2)`):
| m | ladders | min | mean | sd | −½(Li(2^(m/2)) − Li(2^((m−1)/2))) |
|---|---|---|---|---|---|
| 12 | 64 | −0.1385 | −0.0498 | 0.0431 | −0.0367 |
| 16 | 256 | −0.1452 | −0.0426 | 0.0333 | −0.0272 |
| 20 | 1024 | −0.0967 | −0.0286 | 0.0259 | −0.0216 |
| 24 | 4096 | −0.0826 | −0.0165 | 0.0209 | −0.0180 |
The mean over the ladders has the sign and the size of the prime-square term (last column, at a = 1).
`StmtRowsLower` asks for the minimum over ladders. In Alpoge's identity the `m` copies carry the same remainder,
so his average is each term; here the ladders carry different cells, so the average bounds the mean and
the minimum sits about four standard deviations below it.

**Paths through the stencil (2026-11-29).** `Zeros.tableFrom_eq_stencil` (`lean/ZerosStencil.lean:66`):
`tableFrom N r d = stencil d (fun k => N (r − k))`, the stencil `∑_{k ≤ d} (−1)^k (d choose k) g k` (line 55).
A cell at depth `d` is a signed sum over `2^d` Pascal paths to `d + 1` rows, and `fwdDiff_iter_two` makes the
main term `2^m` pass every path with factor one. At `d = r/2` the paths number `2^(r/2)`, the lift count the
saving needs. In `tableFrom N (r + d) d` row `r` enters with weight `(−1)^d` and row `r + d` with weight 1, the
two scales of Alpoge's `totalRemainder_eq`. The missing piece is a two-sided bound on that cell which does not
pass through the rows' residuals, the table's counterpart of his covolume. The candidates in the tree are the
cell's integrality, `CornerSign`, and the per-depth growth `log(1 + √2)` measured in unit 0596 (edge-diagonal).

**Integrality, which way it points (2026-11-29).** A nonzero cell is an integer, so `|cell| ≥ 1`. That bounds a
cell from below, which limits how far the zeros' terms can cancel. A zero right of `1/2` makes cells larger.
So `|cell| ≥ 1` alone bounds the wrong side for B7.3.
Alpoge's integrality (Theorem C) bounds a covolume from below, and his remainder enters that covolume with a
minus sign (`mainAmount ≤ … ≤ mainAmount − (n/dim)·m·rem`), so the lower bound caps `rem`.
The design target, in that shape: a quantity `Q_r ≥ 0` on the table with two evaluations,
- through the rows: `Q_r = M_r + λ_r·R_r`, with `λ_r` near `2^(r/2)` lifts;
- through a second structure: `Q_r ≥ M_r − E_r`, with `E_r ≤ C·λ_r·2^(rθ)`;
then `R_r ≥ −E_r/λ_r`, which is `StmtRowsLower θ` for every `θ > 1/2`.
The second evaluation is what Alpoge's field `E` supplies; its table counterpart is the open piece.

**Two candidates for `Q_r`, sized (2026-11-29).**
1. A sum of squares of stencil cells, `Q_r = ∑_d cell(r, d)²`. `Q_r ≥ 0` holds for every table, so it carries no
   information; the information is an upper bound on `Q_r`, which caps a weighted residual sum from above.
   That is the mirror of B7.1–B7.2 (rows from above); Landau's lemma takes either sign.
2. Legendre as the second evaluation: `Legendre.primeCounting_eq_phi` (`lean/Legendre.lean:154`) is exact,
   `π x + 1 = phi x (primesTo s) + π s` for `s² ≤ x < (s+1)²`. Measured, exploratory, unlogged
   (`legendre_main.py`, x = 2^r): its main amount `x·∏_{p ≤ √x}(1 − 1/p)` over `phi` reads 1.0135, 1.0490,
   1.0694, 1.0807 at r = 16, 24, 32, 40, climbing toward Mertens' `2e^(−γ) = 1.1229`; the fractional parts carry
   `(main − phi)/2^(r/2)` = 0.3, 12.9, 215.3, 3171.5. That term is the main term's size: the loss is about
   `2^(r/2)/r`, a size failure, so Legendre's sum over all `d ∣ P(√x)` is ruled out as `Q_r`'s second evaluation.

**Alpoge's second evaluation, read (2026-11-29, `New/Reduction/ShortAndEnough.lean`).**
The structure is a space of source forms mapped to target forms by a Poincaré map and its translates under a
finite group `Ḡ`, with theta lifts `Θ` and a seesaw identity (`New.UpperBound.Seesaw.SeesawIdentity`).
- Theorem A: the ramified source forms are spanned by integral forms whose images have short lifts and small index.
- Theorem B, `enough_forms` (line 399): a set `t` of translates with
  `#t · dim(source) ≤ 5 · d_T · log(1 + 2b²)` spans at least `(1 − 4/b²)·d_T` of the target; the proof is a
  near-isometry and second moment (`New.Spanning.SecondMoment.SpanningTheorem`).
- The primes enter as divisibility: `gainExponent l = ⌊gain_l − allowedLoss_l⌋` at the non-split primes
  `l < x₁` and the level `N`, and `invGainFactor = ∏ l^(−g_l)` rescales the forms; `log c_B` carries
  `−∑ gain_l log l`, a prime sum, into the covolume.
So the second evaluation counts short integral vectors in a lattice whose integrality is imposed prime by
prime. The table's counterpart needs the same two parts: a lattice built from the table, and a divisibility
at each prime `p` up to the far row. `ParityCell.prime_dvd_cell_prime_pow` is a divisibility at `p`; it comes
from `(p^k choose j) ≡ 0 mod p` and holds for every `N`, so it carries no prime count by itself.

**A lattice from the table, searched (2026-11-29).** No file in `lean/` or `lean_stage3/Stage3/` builds a
covolume or counts short vectors. The nearest structures:
- `lean/JointLadder.lean`: the joint grid `{2^m 3^n}`, `log_indep` (line 111), `jointAliases_iff_eq` (line 234),
  and its operator with the reciprocal Euler factors at 2 and 3 as eigenvalues;
- `exists_dyadic_alias_ne` (line 267): the dyadic ladder alone cannot tell `γ` from another alias; O18 measured
  the comb of identical peaks at spacing `2π/log 2`.
What the lattice must supply, read off Alpoge (`MainInequality.lean` header): `D.m` is the number of lifts, each
lift carries the prime sums once, so `rem` enters as `m·rem`, and the errors per dimension (`f a log⁴ b`) do not
grow with `m`. The places multiply both `rem` (by `#Φ_b`) and the errors (by `f`), and cancel. The sub-cells and the depths carry different cells
(measured above), so the table's counterpart needs a symmetry whose orbit repeats one row's residual.
The dyadic alias comb is a symmetry that repeats one zero's term with the same height; it acts on the zeros' side.
B7.3a, next: state the comb as an exact identity on the row residual (each zero `ρ` and its aliases
`ρ + 2πin/log 2` give the same row term), and size what it repeats.

**B7.3a, sized (2026-11-29): the alias comb gives no copies.** At an integer row `r`,
`2^((ρ + 2πin/log 2)·r) = 2^(ρr)·e^(2πinr) = 2^(ρr)`, so the rows identify a zero with its aliases. That folds
the zeros onto a circle of length `2π/log 2`; it repeats no row residual, so it supplies zero lifts.
Count of what the table's integer data offers: rows, depths and cells containing row `r` number at most
polynomially many in `r` (`(D choose 2)`-many cells to depth `D`); the sub-cells and the bases give `2^(r/2)` but
different values. Alpoge's copies number about `x^11` because his field has that degree (`Data/Sizes.lean`,
`2^s ≤ f ≤ q₁ ≤ x¹²`). The places cancel between the remainder and the errors, so the copies are the `m` lifts, a chain of maps each of
which carries the whole prime sum at an error that does not grow with the chain.
B7.3b, next: an iterated map on the table that carries a row's residual once per step at an error that does not
grow with the number of steps; differencing is iterated, and its stencil weights sum to `2^d`, so it is sized first.

**B7.3b, differencing sized (2026-11-29).** Measured, exploratory, unlogged (`depth_error.py`, rows 50–91): the
residual of cell `(r, d)`, `E(r,d) = ∑_k (−1)^k (d choose k) R_{r−k}`, has rms `E/2^(r/2)` = 0.0091, 0.0409,
0.2830, 2.2097 at d = 0, 4, 8, 12; the growth per depth runs 1.32 → 1.68, toward `1 + 1/√2 = 1.707`.
Row `r` enters with weight 1 at every depth, so the signal stays one copy and the error grows about `1.7^d`.
Alpoge's lifts need the reverse: the signal `m` copies and the error flat. Differencing is ruled out as the lift.
What a lift must do, stated for the table: a map `T` on row sequences with `T(R)` containing `R_r` with weight
`k` after `k` steps and the other rows' weight bounded independent of `k`.

**The lift and the second evaluation are one object (2026-11-29).** A linear map on the rows alone gives `T(R) = k·R_r`
trivially (`T = k·δ_r`), and a bound on `k·R_r` helps only if its error does not grow with `k`. That error bound is
the second evaluation. In Alpoge the `m` lifts live inside the lattice, and `m·rem` appears only in the covolume
(`star_inequality`); the lifts are a feature of the second evaluation. So B7.3 has one open object: a structure
built from the table whose size is computed a second way, carrying `m` copies of a row's residual at an error flat
in `m`, with `m` near `2^(r/2)`. Sized and ruled out as that object: depths, sub-cells, bases, the alias comb,
differencing, Legendre's formula, a sum of squares of cells (informative only from above).
Candidate 8, sized (2026-11-29): Weil's explicit formula on the stencil. `results/O37_weil_form_on_stencil_run1.log`
balances it exactly on a stencil test function: the arithmetic side (primes, archimedean, H(0), H(1)) reads
2644.06379905 and the spectral side over 200 zero pairs 2644.0608711. It is a second evaluation, and its second
side is the zeros; it bounds a row's residual only given a bound on the zeros, which is what B7.3 is for. It is the
identity B7.2 already uses through Landau. Ruled out as the flat-error evaluation.
Candidate 9, sized (2026-11-29): Weil positivity window by window, the table's depth as Connes' window.
CONTEXT.md O19/O20: a cell at depth `d` spans the value ratio `2^(d+1)`, Connes' `[λ⁻¹, λ]` spans `λ²`, so
`λ = 2^((d+1)/2)`. Weil's criterion: RH holds iff the Weil form is nonnegative on every compactly supported test
function, and each such function lies in one window. On the window of depth `d` the form's prime side uses the
prime powers up to `2^(d+1)` and its other side the archimedean term: no zeros enter. O20 measured Connes'
construction to cutoff `c = 29`. This is a second evaluation free of the zeros; it replaces B7.3's rows bound
by positivity at every depth, a statement of the same strength. Its open piece is the uniform step from each depth
to all depths; the per-depth statement is a finite matrix, checkable row by row of the table.
Candidate 9, what the depth-`d` Weil matrix reads (2026-11-29). Its prime side is
`∑_{n ≤ λ²} Λ(n) n^(−1/2) h(log n) = −∫ ψ(t) d(t^(−1/2) h(log t))`, with `h = f * f̃` for `f` supported in the
window, by parts. Since `f` has compact support, `h` is continuous, so it is never constant on a dyadic cell;
the matrix needs `ψ` at every `t ≤ 2^(d+1)`. The rows at `a = 1` alone fix `ψ` only at the powers of 2. The ladders
`a ∈ [1,2]` of `StmtRowsLower` give `π(a·2^m)` at every point, so the matrix of depth `d` is read off the table's
ladders through row `d + 1`, with `ψ` from `π` by the prime powers (`ψ = ∑_k θ(t^(1/k))`, `θ` from `π` by parts).
Candidate 9, the margin (2026-11-29, read from `results/O20_connes_cutoff_sweep_T1600.json`, N = 100, T = 1600,
dps = 150): the smallest even-sector eigenvalue `lambda_1` of the window's Weil form is positive at every cutoff and
shrinks with it: 3.127e−59, 2.435e−80, 1.582e−90, 6.941e−107, 5.230e−124 at c = 13, 17, 19, 23, 29 (d = 6.40 to 8.72
by `d = 2 log₂ c − 1`). The gap ratio `lambda_2/lambda_1` stays between 3.96e7 and 1.64e8. So positivity holds at
each depth measured with a margin that falls about 28 decimal places per unit of depth; the uniform step has no
growing margin to use, and the quantity that stays bounded is the gap ratio, Connes–van Suijlekom's Theorem 6.1
hypothesis (simple, isolated, even ground state).
Candidate 10, the comparison written before the run reads out (2026-11-29; exploratory, no prereg). The table's zeros
sit at depths 1, 1, 3, 6, so at windows `λ = 2, 2, 4, 2^3.5 ≈ 11.31`. Run: `O20_connes_cutoff_sweep.py --cutoffs
2,3,4,5,7,11 --T 1600` (integer cutoffs only). Read: the windows of the zeros (c = 2, 4, 11) against their
neighbours (c = 3, 5, 7). A zero's window stands out if its `log10 lambda_1` sits more than 2 off the least-squares
line through the neighbours and c = 13..29 against `log c`, or if its gap ratio `lambda_2/lambda_1` is the smallest or the
largest of the nine cutoffs 2..29. Otherwise the zeros' windows read as ordinary windows.
Candidate 10, read out (2026-11-29; exploratory, no prereg; the run's JSON is in the session scratchpad,
`O20_small_cutoffs.json`, T = 1600, N = 100, dps = 150). `lambda_1` at c = 2, 3, 4, 5, 7, 11: 1.319e−3, 5.447e−8,
7.384e−13, 9.378e−18, 7.117e−28, 1.055e−48; gap ratio 5.00e2, 2.65e4, 2.04e5, 5.18e5, 2.51e6, 1.80e7. `lambda_1` is
positive at all eleven cutoffs 2..29. The written rule: the line through c = 3, 5, 7, 13..29 is
`log10 lambda_1 = 64.229 − 52.444 log c`; the zeros' windows sit −30.76 (c = 2), −3.66 (c = 4), +13.55 (c = 11) off it,
and the gap ratio is smallest at c = 2. The rule also puts 6 of the 8 other cutoffs more than 2 off the same line
(c = 3 −13.88, c = 7 +10.68, c = 29 −10.91), so the line misfits the curve and the rule does not separate the zeros'
windows from the others; c = 2 is the smallest gap because it is the smallest cutoff. Read as written: the zeros' windows
read as ordinary windows under this comparison.
Candidate 11, the comparison written before the run (2026-11-29; exploratory, no prereg). Julian asked for the candidates
in the tree; three searches (units, Lean, notes) came back to Chebyshev's identity first. `SelfBound.self_bound_resid`
(`lean_stage3/Stage3/SelfBound.lean:97`): `∑_{k≤N} (ψ(N/k) − N/k) = log N! − N·H_N`, which has no prime in it and is
`−(1+γ)N + O(log N)`. At `N = 2^R` the `k` with `N/k` in row `r`'s range `(2^(r−1), 2^r]` number `c ≈ 2^(R−r)`; take
`r = round(2R/3)`, so `c ≈ 2^(r/2)`, the lift count. Split the sum: the band `B` (those `k`), the far side `F`
(`N/k > 2^r`), the near side `P` (`N/k ≤ 2^(r−1)`, plus `(1+γ)N`). Then `B + F + P = G := log N! − N·H_N + (1+γ)N`,
prime-free and `O(log N)`. Run for `R = 12..28`, each part over `c·2^(r/2)`: `b`, `f`, `p`, `g`.
Read: (a) `G` from the prime side equals its prime-free value to relative `1e−9`. (b) The flat half of the shape passes
if `|f|` and `|p|` stay at most 2 at every `R` and the least-squares slope of `|f| + |p|` against `R` is below `0.05`;
it fails by size otherwise. (c) The isolation half: if `b ≈ −(f + p)` with `g ≈ 0`, the band is pinned only by the
other scales' residuals, the same unknowns as the band (the sub-cells' circularity). Predicted on paper by sizes:
`b`, `f`, `p` of order one, so (b) passes and (c) shows the circularity.
Candidate 11, read out (2026-11-29; exploratory, no prereg; unit 0645). (a) The three parts add to the prime-free
`G` to a relative 5.9e−15 of `log N!` at every `R = 12..28`. (b) `|f| ≤ 0.143`, `|p| ≤ 0.285`, and the slope of
`|f| + |p|` against `R` is −0.0185: the flat half passes as written; the other scales shrink against the band's
`2^(r/2)` copies on this range. (c) `corr(b, −(f + p)) = 0.997` with `|g| ≤ 0.018`: the band is minus the other
scales and nothing more, the circularity the comparison named. The band is a mean over the row
(`b = −0.016` at `R = 28`, where the row's own residual reads `+0.257`). Read as written: the self-bound identity
has the size the shape asks for and lacks a second evaluation of the other scales; the open object stays a bound on
the other scales' residuals together.

Candidate 12, sized (2026-11-29; unit 0665, exploratory, no prereg): the composite split as the second evaluation,
Julian's Chebyshev move (unit 0663). `CompositeSplit.composites_no_signs` gives `π(N) = N − 1 − ∑_{p ≤ √N}(rough(N,p) − 1)`,
and for `p³ > N` a part is `π(N/p) − π(p − 1)`, a prime count of a smaller scale; at `N = 2^28`, 1783 of the 1900
parts are of that kind. Bounding each part's residual by `C·(N/p)^θ` loses `∑_{p ≤ √N} p^(−θ) ≈ N^((1−θ)/2)/log N`,
35.03 at row 28 for `θ = ½`, growing like `2^(r/4)/r`: the induction through the split closes only at `θ = 1`,
Chebyshev's strength. A size failure (CLAUDE.md), so ruled out part by part. Measured: the large parts' residuals
share the prime-square term's sign; with `li(y) − ½li(√y)` as the smooth part their signed sum is −0.178 against an
absolute sum of 0.493 (units of `2^(r/2)`, row 28), so they cancel among themselves. The open object is a bound on
the parts' residuals together, the one Candidate 11 reached.

**B7.3c, the target in Alpoge's form, read from his proof (2026-11-30).** `star_inequality`
(`New/Reduction/MainInequality.lean:93` in `riemann-hypothesis-src`) states `D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5`.
Its proof bounds one covolume from both sides:
- From above (Theorem A, `span_short_integralRamified_eq_top`, `ShortAndEnough.lean:202`): the integral source forms
  whose lifts have `normSqAt ≤ exp(mainAmount − m·totalRemainder + f·a·log⁴ b)` span the source. The remainder enters
  here, `m` times, through the norms of the lifts.
- Theorem B (`enough_forms`) gives `n ≥ (1 − 4/b²)·targetDim` independent images, and Hadamard's bound
  (`TwistedLattice.covolumeLe_of_normSqAt_le`) gives `covolume ≤ n·(mainAmount − m·rem + error)`.
- From below (Theorem C, `integral_forms_long`, `LongForms.lean:274`): `targetDim·(mainAmount − 3·f·a·log⁴ b) ≤ c + 2δ`
  for the covolume `c` and the index `δ` of any such family. The remainder does not enter.
- With `n ≤ targetDim` and `mainAmount ≥ 0` (`mainAmount_nonneg`), the main amount cancels and `n·m·rem ≤ targetDim·error`.

The target for the table, frozen here. A structure built from the table must give:
- **T1.** A lattice with a lower bound on its covolume, `log covolume ≥ dim·(M − E)`, with no residual in it.
- **T2.** A family of near-full rank in it whose vectors have `log norm² ≤ M − m·R + E`, where `R` is row `r`'s residual
  on the side the chain needs (`StmtRowsLower`: from below, so `R = −(row residual)`).
- **T3.** The same main amount `M` in T1 and T2, to leading order. Otherwise `M` does not cancel.
- **T4.** The error `E` per dimension flat in `m`, with `m` large enough that `E/m ≤ C·2^(rθ)` for every `θ > 1/2`.

Where the residual enters is the first question for any candidate. In Alpoge it enters only through T2, the norms of
the lifts; T1 holds a height and no residual.

**Candidate 13, sized (2026-11-30; unit 0674 and unit 0675): Gelfond-Schnirelman.** The integer polynomials of
degree at most `n` in each of `m` variables, with Gram matrix the `m`-th tensor power of the Hilbert matrix. T1 holds
exactly: the denominator is `lcm(1..2n+1)^m`, so every nonzero vector has `log norm² ≥ −m·ψ(2n+1)`. Here `ψ` enters
through T1, the lower bound, and T2 has no residual: the reverse of Alpoge. T3 fails: the shortest vector is a product
at every size measured, so the share per variable is the one-variable share (unit 0674), whose limit is at most
0.85992 of `ψ` (unit 0675). Its weighted form stays below the full strength of `ψ` at every fixed weight, and a sequence
of weights reaching it is Pritsker's open Problem 1.4 (unit 0675); a full answer gives the prime number theorem at most.
Ruled out as B7.3's second evaluation.

**Candidate 14, sized (2026-11-30; no run; written from recall, no source in the repo): Chebyshev's factorial ratios with weights, the form T3 asks for.** Not
yet in the repo: a grep for Diamond, Erdős, Sylvester and "factorial ratio" in this file, `map/ALL.md` and `units/`
found nothing. The integer side is `X_N = ∏_k ⌊N/k⌋!^(a_k)` with integer weights `a_k`, `Σ a_k/k = 0`. Legendre gives
`log X_N = Σ_n Λ(n)·w(N/n)` with the step function `w(t) = Σ_k a_k ⌊t/k⌋`.
- T2, where the residual enters. On the finite side: with `w = 1` on `[1, k₀)` and `w ≥ 0` past it, `ψ(N) − ψ(N/k₀)`
  is at most `log X_N`, an upper bound on one row. The residual enters once, with no factor `m`: the structure is one
  integer and has no copies.
- T3, the main amounts. Stirling gives `log X_N = A·N + O(K·log N)` with `A = −Σ a_k·log k/k`; T3 needs `A` equal to the
  row's main amount `1 − 1/k₀`. Chebyshev's weights `(1, −1, −1, −1, +1)` on `k = 1, 2, 3, 5, 30` have `w = 1` on
  `[1, 6)`, so the row's main amount is `5/6 ≈ 0.833`, and they give `A ≈ 0.921`: an overshoot of `0.088`. Weights with `A` as close to the main amount as wanted exist, but the known proof of that fact uses
  the prime number theorem (Diamond and Erdős, 1980, from my reading; the paper is not in the repo).
- T4. The positivity step drops every `n` with `w(N/n) > 0` past `k₀`, a loss of order `N` at each fixed set of
  weights. It falls only as `A` comes near the main amount, so `E/m` is not `C·2^(rθ)` for any `θ < 1`.
- The filter. Diamond, Montgomery and Vorhauer (Math. Ann. 334, 2006; from my reading, not in the repo) build a
  Beurling system whose integer count is `κx + O(x^θ)` with `θ < 1` and whose primes oscillate by more than any
  power saving. `log X_N`, `⌊N/k⌋` and `w ≥ 0` are Chebyshev identities and positivity; they hold in that system
  too. So no choice of weights gives T4 at `θ < 1`.
Ruled out by the filter. The filter also says what any candidate past Candidate 14 needs: a property of the integers
that a Beurling system lacks. Alpoge's proof has one, the characters and the field (`primeRemainder` twists by
`quadTwist ψ d`, `PrimeSums.lean` header). Candidate 13 has another, the additive structure of polynomials, and fails
T3. The table's characters are the twisted table's (B8).

**Candidate 15, sized (2026-11-30; no run; written from recall, no source in the repo): the large sieve and Selberg's sieve.** Not yet in the repo: a grep for
"large sieve", Brun, "parity problem", Vinogradov and Korobov in this file, `map/ALL.md`, `map/ROAD.md` and `units/`
found nothing; Selberg appears only in unit 0585, as the Selberg class. The facts below are from my reading; no source
is in the repo. The sieve uses the additive characters of the integers, a property a Beurling system lacks, so the
filter under Candidate 14 does not apply.
- T2, where the residual enters. The large sieve inequality (Montgomery–Vaughan) gives the Brun–Titchmarsh bound
  `π(x + y) − π(x) ≤ 2y/log y`. On a row (`y = 2^(r−1)`) that is an upper bound on the row count. The residual enters
  once, with no factor `m`.
- T3, the main amounts. The bound is twice the row's main amount `2^(r−1)/((r−1)·log 2)`. Selberg's parity example
  (the integers with an odd number of prime factors satisfy every sieve axiom the primes satisfy) shows that a sieve
  with only its axioms cannot remove the factor 2, and cannot give a lower bound on the primes alone. T3 fails by the
  factor 2.
- T4. Averaged over moduli, the large sieve gives Bombieri–Vinogradov: the errors in progressions to moduli up to
  `x^(1/2)` are small on average. The modulus 1, which is the table's row, gains nothing from the average; its error
  is set by the zero-free region (de la Vallée Poussin, Vinogradov–Korobov), with no power saving.
Ruled out: T3 fails by the parity factor 2, and T4 at the modulus 1 is the zero-free region. The candidates past
Candidate 15 need the property and must also get past parity. Alpoge's proof does both, through the field. Every
other method I know that gets past parity (Friedlander–Iwaniec, bilinear forms) gives counts of primes, not errors
at square-root size.

### B7.4 The integers up to n, split by largest prime factor — PROVED (unit 0683: `TableSplit.card_primes_Ioc`, `card_bigPairs`, `card_nonsmooth`, `split`, `split_sqrt`)

Written 2026-12-01 on Julian's "Write the lean proof". The table's exactness at every integer, as one identity in ℕ.

    Objects.   `Nat.primeCounting` (π), `Nat.sqrt`. `smoothCount n s`: the integers `2 ≤ k ≤ n` whose prime
               factors are all `≤ s`. `bigPairs n s`: the pairs `(m, p)`, `1 ≤ m ≤ s`, `p` prime, `s < p ≤ n / m`.
               The connection to the table: `π(n / m)` is the table's count at the point `n / m`.
    Sizes.     An identity in ℕ; no bound, so no factor is lost. An integer `k ≤ n < (s+1)²` has at most one
               prime factor above `s` with multiplicity, since two multiply to at least `(s+1)²`. So the
               integers `2..n` are the smooth ones and the products `m·p`, each product from one pair.
               By hand at `n = 10`, `s = 3`: `10 + 3·π(3) = 10 + 6 = 16`; `π(10) + π(5) + π(3) = 4 + 3 + 2 = 9`;
               the smooth integers are 2, 3, 4, 6, 8, 9, six of them; `1 + 9 + 6 = 16`.
    Regime.    S0: 1 ≤ n.  S1: s·s ≤ n.  S2: n < (s+1)·(s+1).
    Defs.      smoothCount (n s : ℕ) : ℕ := #{k ∈ Icc 2 n | ∀ p : ℕ, p.Prime → p ∣ k → p ≤ s}
               bigPairs (n s : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Icc 1 s).sigma (fun m => {p ∈ Ioc s (n / m) | p.Prime})
    Theorems.  card_primes_Ioc — a ≤ b — #{p ∈ Ioc a b | p.Prime} + Nat.primeCounting a = Nat.primeCounting b
               card_bigPairs — S1 — #(bigPairs n s) + s * Nat.primeCounting s = ∑ m ∈ Icc 1 s, Nat.primeCounting (n / m)
               card_nonsmooth — S2 — #(bigPairs n s) = #{k ∈ Icc 2 n | ¬ ∀ p : ℕ, p.Prime → p ∣ k → p ≤ s}
               split — S0, S1, S2 — n + s * Nat.primeCounting s
                 = 1 + (∑ m ∈ Icc 1 s, Nat.primeCounting (n / m)) + smoothCount n s
               split_sqrt — S0 — `split` at `s = Nat.sqrt n`
    Composes.  `Nat.count_eq_card_filter_range`, `Finset.card_sigma`, `Finset.card_bij`,
               `Finset.card_filter_add_card_filter_not`, `Nat.card_Icc`, `Nat.Prime.dvd_mul`,
               `Nat.prime_dvd_prime_iff_eq`, `Nat.le_div_iff_mul_le`, `Nat.sqrt_le`, `Nat.lt_succ_sqrt`.
    Module.    `lean_stage3/Stage3/TableSplit.lean`, namespace `TableSplit`, imports `Mathlib`; slug `b74`;
               pinned `card_bigPairs`, `card_nonsmooth`, `split`, `split_sqrt`.
    Open.      The size of the signed sum `Σ_{2 ≤ m ≤ s} (π(n / m) − main)` against `√n`, and the smooth count
               written through the primes up to `s`.

### B8 The twisted table, closed by the table's own Landau — BUILT (path 2)

Path 1 is built: `analysis/2026-11-28/lean_rh/TwistedTable.lean` (commit 030f8086, standard axioms) proves
`TwistedTable.rh_of_twisted_table : RiemannHypothesis` in the combined kernel (v4.37.0-rc1, the RH proof's package as a
dependency). The twisted table's cell is the RH proof's remainder at `a·2^r`; `rowsUpper` reads its one-sided bound
(`eventually_primeRemainder_le_mul_rpow`, `OneSidedBound.lean:213`) on the rows, `bound_of_rows` returns it to every real
`x`, and the RH proof's criterion (`LFunction_ne_zero_of_primeRemainder_le`, `Zeros/Criterion.lean:41`) closes. There the
table step is a re-indexing; the closing is the criterion's.

Path 2 puts the table's Landau where the criterion uses its own. The criterion's one Landau step is
`h_polar.landau` (`Criterion.lean`, `IsPolar.landau` at `Lib/Analytic/Landau.lean:229`): a transform with at most simple
poles, real residues `≥ 0` right of `β`, and the one-sided bound `E v ≤ A e^((β−1)v)` give `r ρ = 0` for `re ρ > β`.
The table's Landau is `TableLandauLemma.landau_extend` (`lean_stage3/Stage3/TableLandauLemma.lean:111`), the Mellin form:
`H ≥ 0` on `(X, ∞)` whose integral converges right of `σc` and whose transform continues on a ball around `σc` converges
left of `σc`.
- B8.1 `TablePolar.lean`: `IsPolar E r`, `r x ≥ 0` at real `x > β`, `E (log y) ≤ A y^(β−1)` give `r ρ = 0`, proved with
  `landau_extend` at `H y = A·y^(β−1) − E(log y)` (nonnegative past `X`), its Mellin transform being
  `K/(s − β) − Φ(s)` from `IsPolar`; the residues' sign makes the abscissa `σc ≤ β` exactly as in B7.2.11's `integrable_all`.
- B8.2 `TableCriterion.lean`: the criterion's proof with `h_polar.landau` replaced by B8.1.
- B8.3 `rh_of_twisted_table'`: `TwistedTable.nonvanishing_of_rows` with B8.2 in place of the criterion.
Needs the table route ported into the kernel (the port of `Stage3.TableLandauClose`'s closure, running 2026-11-29).

Built 2026-11-29. `analysis/2026-11-28/lean_rh/TablePolar.lean` proves `TablePolar.landau`, the statement of
`IsPolar.landau`, with `landau_extend` as its core. The density is `H(y) = K·y^β − E(log y)·y` on `y > 1`, the RH proof's
measure `K e^{βv} − E(v) e^v` read at `v = log y`; `K` is from `exists_mul_exp_le`. `int_far` and `mellin_eq` move the far
right across `y = e^v` (`integrableOn_comp_exp_Ioi`, `integral_comp_exp_Ioi`), so `Mk H 1 0 s = K/(s − β) − Φ(s)` there.
The abscissa argument is the RH proof's, with `Mk` in place of the moment generating function. At `a > β` the residue is
`0` by its sign, `dslope` continues `Mk` across `a`, and `landau_extend` gives convergence left of `a`, which contradicts
the choice of `a`. `analysis/2026-11-28/lean_rh/TableCriterion.lean` holds B8.2, `LFunction_ne_zero`, the criterion's
proof with `TablePolar.landau` in its one Landau line, and B8.3, `rh_of_twisted_table'`. Receipts: `tp3.log` and
`tc1.log`, each the standard three axioms. The three loose files are checked by compiling `TwistedTable.lean` and
`TablePolar.lean` to oleans and putting their folder on `LEAN_PATH` before `lean TableCriterion.lean`.

### B9 The near row from the far rows: the RH proof's main inequality on the table — BUILT

B7.3 asks for a second evaluation of a row's residual: a fact that holds because the rows count primes and that bounds
row `r`'s residual by quantities that do not grow with the count (unit 0644, unit 0645). The RH proof has one.
`Data.primeRemainder_le` (`New/Reduction/OneSidedBound.lean`) bounds the twisted remainder at a scale `x` by
`φ(q₀)·log⁶ b / m + |R_{q₀}(x₁)| + log b·|R₁(x₁)|`, with `m` a power of two in `[√x, 2√x]` and `x₁ ≥ x^(10⁶)`. Its source is
`star_inequality` (`New/Reduction/MainInequality.lean`): `m·rem ≤ f·a·log⁵ b`, the covolume of short forms over a CM
field's places bounded from above (Theorems A, B, Hadamard) and from below (Theorem C), the main amount cancelling between
the two. Read on the dyadic rows: at `x = 2^r`, `m = 2^⌈r/2⌉`, and the near row's residual is at most a term of size
`2^(−r/2)·log⁶ b` plus the residuals of two far rows near `log₂ x₁ ≥ 10⁶·r`. The far rows enter only through `|R|`, so they
need no sign, only smallness: `eventually_abs_primeRemainder_exp_le` asks `|R_{q₀}|, |R₁| ≤ x^(−2)` there, which a saving
of every power of `log` gives (`eventually_abs_primeRemainder_le`, the RH proof's prime number theorem for the weight
`λ = Λ(1 − (n/d))`, a Tauberian theorem on the zero-free region near `re s = 1`).

**Design v1.** Split the far input at `q = 1`: `λ = Λ − Λ·(n/d)` (`target_transfer.md:73`), so
`R₁ = U − T` with `U` the plain remainder of the dyadic π table's `ψ` and `T` the Legendre-twisted one. Bound `U` from
the table by `MediumPNT` (PNT+ in the kernel, `ψ − x = O(x·exp(−c (log x)^(1/10)))`), `T` separately.

**Break 1.** `T` has no bound of its own in the RH proof. `eventually_abs_primeRemainder_le` is stated per weight
`λ_{d,q}`, so `T = U − R₁` is bounded only through `R₁`'s bound, and then `U`'s bound from the table is a summand the
chain already holds. The plain table adds nothing here: the far input is the twisted weight's, whole.

**Fix 1.** State the far input as rows of the twisted table itself, the cells of unit 0646 at `q₀` and at `1`:
`StmtFarRows d q := ∀ B, ∀ᶠ r, ∀ a ∈ [1, 2], |cell d q r a| ≤ (log (a·2^r))^(−B)`. The theorem to build is
`rh_of_far_rows`: far rows saving every power of `log` (at `q₀` and at `1`, for every prime of the class) give the near
rows' one-sided bound at every `β > 1/2` through the main inequality, and RH through path 2. The far rows are then
discharged by the RH proof's prime number theorem.

**Break 2.** Is `StmtFarRows` RH in disguise? It is a saving of every `log` power at a fixed modulus, the strength of the
prime number theorem with the de la Vallée Poussin region (Siegel–Walfisz for a fixed modulus); it says nothing about
zeros off a neighbourhood of `re s = 1`. The near rows get the `√x` saving from `m ≥ √x` lifts in the main inequality.
So the design reads: PNT strength on the far rows plus the lattice inequality give RH strength on the near rows.
That is the B7.3 shape (one row from many scales at once, the cancellation done by the main amount), and it holds.

**Break 3.** The far scale `x₁ = exp l` is a real, `l ≥ x^(ε/12)`; the rows hold it as a ladder point (`exists_row`), so
`StmtFarRows` gives `∀ᶠ y, |R(y)| ≤ (log y)^(−B)`, the form `eventually_abs_primeRemainder_exp_le` consumes. Holds.

**Break 4.** The goal's words are Chebyshev's bound and the table. Chebyshev's bound gives `R = O(1)` on the far rows;
the main inequality needs `|R(x₁)| ≤ x^(−2)·…`. So the far rows need prime number theorem strength, beyond Chebyshev's
bound. Named here; the plain table's part of it is `U`, bounded by `MediumPNT` (Break 1 shows it is a summand), and the
Legendre-twisted part `T` is a row of a second table, `ψ(2^r; (·/d))`. B10, the far rows from the plain and the Legendre
tables, is the block after this one.

Pieces, in `analysis/2026-11-28/lean_rh/TableFarRows.lean`:
- B9.1 `far_of_rows`: `StmtFarRows d q` gives `∀ B, ∀ᶠ y, |primeRemainder d q y| ≤ (log y)^(−B)`.
- B9.2 the RH proof's `eventually_abs_primeRemainder_exp_le`, `eventually_primeRemainder_natCast_le` and
  `eventually_primeRemainder_le_mul_rpow` with the far rows as hypotheses in place of its prime number theorem.
- B9.3 `rowsUpper_of_far_rows`: `StmtFarRows` at `q₀` and `1` give `TwistedTable.StmtRowsUpper q₀ (q₀/2 − 1) β`.
- B9.4 `rh_of_far_rows`, through `TableCriterion.nonvanishing_of_rows'`; and `far_rows`, the far rows from
  `eventually_abs_primeRemainder_le`; `rh_of_twisted_far_rows : RiemannHypothesis`.

Built 2026-11-29, unit 0648. `TableFarRows.rh_of_far_rows` (far rows at `q₀` and `1` give RH) and
`TableFarRows.rh_of_twisted_far_rows` (the far rows discharged by `eventually_abs_primeRemainder_le`) build in the kernel's
library `Twisted` with the standard three axioms (`tf1.log`, `tf2.log`). `MediumPNT` is unused, as Break 1 says.

### B10 The far rows' principal character from the plain table — BUILT

B9's far rows need `|R_q(y)| ≤ (log y)^(−B)` at `q = q₀` and `q = 1`. The RH proof gets it in one move
(`eventually_abs_primeRemainder_le`, `New/Reduction/Zeros/PrimeNumberTheorem.lean`): a Tauberian theorem on the transform
of `v ↦ R_q(e^v)`, which is `(F(s) − F(1))/(s − 1)` with `F = G_q/s`, and `G_q = logDerivMean d q` the mean over the
characters `ψ` mod `q` of `logDeriv L(s, ψ·(·/d)) − logDeriv L(s, ψ)`, the principal `L` times `s − 1`. Its one analytic
input is `eventually_norm_logDeriv_entireL_le`: each of these `L` is nonzero with `‖L'/L‖ ≤ 2 l^25` on
`re s ≥ 1 − l^(−25)`, `|s| ≤ e^l`, for all large `l`.

**Design v1.** Bound the plain table's summand directly: `U(y) = −∫_y^∞ (ψ(t) − t)/t² dt`, from `MediumPNT` and
Chebyshev's `ψ(t) ≤ 6t` (`sum_Icc_vonMangoldt_le_six_mul`) for integrability; the rest as character rows.
**Break 1.** The rest is `φ(q)` character rows at `q₀` and their twists, each a prime number theorem of its own; summing
them back needs the orthogonality identity with its constants. The transform route does all of it in one Tauberian
step, and each character enters it only through its `L`'s bound. **Fix 1.** Put the table where the transform takes
its input: the principal character's `L` is `(s − 1)·ζ(s)·∏_{p | q}(1 − p^(−s))`, and `−ζ'/ζ` is the Dirichlet series
of `Λ`, the plain π table's weights. So B10 replaces the RH proof's bound for `entireL 1` by one from PNT+'s `ζ`.

**Break 2.** Do PNT+'s regions cover `re s ≥ 1 − l^(−25)`, `|s| ≤ e^l`? `ZetaZeroFree` and `LogDerivZetaHasBound`
hold on `σ ≥ 1 − A/log^9|t|`, `|t| > 3`; at `|s| ≤ e^l`, `log|t| ≤ l`, so `l^(−25) ≤ A·l^(−9) ≤ A/log^9|t|` for large
`l`, and the bound `C·log^9|t| ≤ C·l^9` is below `l^25`. At `|t| ≤ 3`, `ZetaNoZerosInBox 3` gives `σ₂ < 1` with no
zero on `σ ≥ σ₂`; `LFunctionTrivChar₁` is entire and nonzero on the box `[σ₂', 2] × [−3, 3]`, so its logarithmic
derivative is bounded there by compactness. At `σ ≥ 2` the Dirichlet series bounds it. Holds, in three regions.

**Break 3.** The Euler factors at `p | q`: each `log p/(p^s − 1)` is bounded on `re s ≥ 1/2`, finitely many. Holds.

**Break 4.** What stays the RH proof's: the nonprincipal characters' regions, the Tauberian theorem, the transform
identity, and the main inequality. The table's input is `ζ`'s region, the analytic statement `MediumPNT` is built on.

Pieces, in `analysis/2026-11-28/lean_rh/TablePrincipal.lean` (B10.2) and `TableZeta.lean` (B10.1, B10.3):
- B10.1 `principal_bound N`: `entireL (1 : DirichletCharacter ℂ N)` nonzero with `‖logDeriv‖ ≤ 2 l^25` on the region,
  from PNT+.
- B10.2 the RH proof's `eventually_norm_logDerivMean_div_le` and `eventually_abs_primeRemainder_le` with the principal
  character's bound as a hypothesis; then `TableFarRows.rh_of_far_rows`.
- B10.3 `rh_of_plain_table_zeta : RiemannHypothesis`.

Built 2026-11-29. `TablePrincipal.rh_of_principal` (B10.2: `PrincipalBound N` for every `N` gives RH) and
`TableZeta.principal_bound`, `TableZeta.rh_of_plain_table_zeta` (B10.1, B10.3) build in the kernel's library `Twisted`
with the standard three axioms (`lake build Twisted`, 23268 jobs, `tz_build.log`). `principal_bound` follows Break 2's
three regions: `E_bound` (Break 3, each factor `‖p^(−w)‖ ≤ 3/4` on `re w ≥ 1/2`), `L_eq`, `L_ne` and `logDeriv_L_eq`
(`L'/L = 1/(s − 1) + E'/E + ζ'/ζ` off `s = 1`). Two build notes: `logDeriv_mul` needs `f` and `g` named, or the
unifier splits `(s − 1)` wrongly and the declaration times out; the product's differentiability is
`DifferentiableAt.finsetProd`. `MediumPNT` itself is unused; its inputs `ZetaZeroFree`, `LogDerivZetaBoundedAndHolo`,
`ZetaNoZerosInBox` and the vertical-line bound are what enter.

### B11 The nonprincipal characters' region — BUILT

After B10 the far rows' Tauberian step takes one input per character `ψ` mod `q` and per twist `ψ·(·/d)`:
`eventually_norm_logDeriv_entireL_le`, `entireL` nonzero with `‖L'/L‖ ≤ 2 l^25` on `re s ≥ 1 − l^(−25)`, `|s| ≤ e^l`.
B10 gave the principal one from `ζ`. The rest close the chain. The RH proof proves the bound for every character in
`Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion.lean` (the classical 3-4-1 region, Montgomery–Vaughan ch. 11), from:
(i) Mathlib's `DirichletCharacter.norm_LSeries_product_ge_one`, `|L(σ,χ₀)³ L(σ+it,χ)⁴ L(σ+2it,χ²)| ≥ 1`;
(ii) `|L(σ,χ₀)| ≤ 1 + 1/(σ − 1)`, from Tau Ceti's bound for `ζ(σ)`;
(iii) Tau Ceti's linear bound `|L(s,χ)| ≤ N|s|/re s` (`norm_LFunction_le_level_mul_norm_div_re`), raised to
`|L| ≤ l²` near `re s = 1` by Mathlib's three-lines theorem (`LFunctionGrowth.lean`), and Cauchy's estimate;
(iv) Mathlib's `L(1,χ) ≠ 0` near `s = 1` when `χ²` is principal.

**Paths.**
- P1, PNT+. Its `ZetaBounds` uses (i) at modulus `1` only; it has no Dirichlet `L`. **Break:** nothing to take. Closed.
- P2, the table's 3-4-1. `log L(s,χ) = L(χ·lz, s)`, the twisted table's weights `lz = Λ/log` (B7.2.3 twisted), and
  `Re(3 + 4z + z²) = 2(1 + cos θ)² ≥ 0` at `z = e^(iθ)` (with `3·χ₀(n) + 4χ(n)n^(−it) + χ(n)²n^(−2it)`, all `0` at
  `(n, N) > 1`), so the product's `log` has nonnegative real part: (i) from the table. Holds.
- P3, the pole bound (ii) from the table and Chebyshev. `log ζ(σ) = Σ lz(n) n^(−σ)`; with `ψ(x) ≤ c·x` this gives
  `ζ(σ) ≪ (σ − 1)^(−c)`. **Break:** the region's step across the line compares `|𝖿(v)| ≥ η^(3c/4)·l^(−7/4)` with the
  change `4 l³ η`, so it needs `c < 4/3`; Chebyshev's `c = log 4 ≈ 1.386` fails it. `MediumPNT` gives every `c > 1`,
  which holds, but (ii) is already the integer comparison `ζ(σ) ≤ 1 + 1/(σ − 1)`, with no primes in it. Not built:
  the integers' bound stays.
- P4, the growth (iii) from the table. **Break:** (iii) is partial summation over `n ≤ x` in residue classes
  (`|Σ χ(n)| ≤ N`), a statement about the integers; the π table holds primes. Stays Tau Ceti's and Mathlib's.
- P5, avoid the characters. **Break:** the twisted table's cell is `R_q`, the class `1 mod q` and the twist `(·/d)`;
  at `q = 1` the twist is still a nonprincipal character. Inside the twisted route they cannot be avoided. The plain
  route (B7.2, `rh_of_table`) needs B7.3, still open.
- P6, the RH proof's region with P2 in place of (i): copy `ZeroFreeRegion.lean`'s four lemmas, one call changed. Holds.

**Break 1 (P2).** Is the twisted identity `exp L(χ·lz, s) = L(s, χ)` the B7.2.3 proof? `F = L(·,χ)·exp(−L(χ·lz,·))`
has `F' = 0` since `log·(χ·lz) = χ·Λ` and `L(χ·Λ, s) = −L'/L(s,χ)` (Mathlib's
`LSeries_twist_vonMangoldt_eq`), `L(s,χ) ≠ 0` on `re s > 1`, and `F(σ) → χ(1)·1 = 1`. Holds.
**Break 2 (P2).** The three series sit at three points. Write each as a `tsum` of terms; `3a + 4b + c` termwise, each
term `lz(n) n^(−σ)·(3χ₀(n) + 4w + w²)` with `w = χ(n) n^(−it)`, real part `lz(n)n^(−σ)·2(1 + cos θ)²` when `|w| = 1`.
`|exp u| = exp(re u) ≥ 1`. Holds.
**Break 3.** What stays the RH proof's after B11: the Tauberian theorem, the transform identity, the main inequality,
and the region's assembly (P6, copied). Chebyshev's bound does not serve P3 (its break), and it enters elsewhere: the
Tauberian step's regularity input, `New.abs_countError_le` through `sum_Icc_vonMangoldt_le_six_mul`.

Pieces, in `analysis/2026-11-28/lean_rh/TableRegion.lean`, `TableNear.lean` and `TableClose.lean`:
- B11.1 `exp_LSeries_twist_lz`: `exp L(χ·lz, s) = L(s, χ)` on `re s > 1`.
- B11.2 `product_ge_one`: the statement of Mathlib's `norm_LSeries_product_ge_one`, from B11.1 and `lz ≥ 0`.
- B11.3 `region`: the RH proof's `eventually_norm_logDeriv_entireL_le`, with B11.2 in place of (i).
- B11.4 `rh_of_table_region : RiemannHypothesis`: B10's chain with every character's bound from B11.3 (the principal
  one from B10.1 or B11.3).
- B11.5 (found by the trace, added in the build) `TableNear`: B9's near rows reach the RH proof's region through
  the data's window prime `p ≡ 1` mod `M^k` (`exists_prime_modEq_one_log_mem`, its input
  `eventually_norm_logDeriv_entireL_le_near_one`); the four lemmas of that chain and B9's three near-row steps
  copied onto B11.3's `norm_logDeriv_entireL_le`.

Built 2026-11-29, unit 0654. `TableRegion.exp_LSeries_w`, `product_ge_one`, `Copy.region`,
`TableNear.rh_of_far_rows` and `TableClose.rh_of_table_region` build in `Twisted` with the standard three axioms.
`DepsCheck.lean` walks every constant `rh_of_table_region` uses: the RH proof's `eventually_norm_logDeriv_entireL_le`,
`norm_logDeriv_entireL_le` and `eventually_abs_primeRemainder_le` are not reached. Reached and not ours: Mathlib's
product, through Mathlib's `L(s, χ) ≠ 0` on `re s ≥ 1` in the criterion; Chebyshev's bound
(`Chebyshev.psi_le_const_mul_self`), through the Tauberian step's `abs_countError_le`; the RH proof's Tauberian
theorem and main inequality. Port fix: `Stage3/TablePiR.lean` line 111, `PORT_TABLE.md`.

### B12a The far rows through the twisted table's depth-D cells — BUILT (a round trip)

Julian, 2026-11-29: "B12a then B12b", then "To both" (the round trip through the far rows, and B12b).
The chain after B11 reads no cell of depth above 0. B12a puts the depth-`D` cells of the twisted table into it.

**Objects.** At a fixed ladder point `a ∈ [1, 2]` the twisted table's row `r` is `TwistedTable.cell d q r a`,
the RH proof's `primeRemainder d q (a·2^r)`. The depth-`D` cell is the `D`-th forward difference along the rows:
`dcell 0 r a = cell d q r a`, `dcell (D + 1) r a = dcell D (r + 1) a − dcell D r a`.
`StmtFarCells D d q`: for every `B`, from some row on, `|dcell D r a| ≤ 1/r^B` at every `a ∈ [1, 2]`.

**Paths.**
- P1, the near rows. **Break 1:** `TwistedTable.StmtRowsUpper` bounds a row from above only. A cell of depth `D ≥ 1`
  is a sum of rows with alternating signs, so its bound needs each row from both sides. Closed.
- P2, the far rows. `TableFarRows.StmtFarRows` is two-sided, `|cell| ≤ 1/log(a·2^r)^B` for every `B`. Holds.

**Break 2 (P2).** Is there a doubling gain? `primeRemainder` (`New/Reduction/Zeros/PrimeError.lean:74` in the RH
proof) is a sum weighted by `1/n` minus `log x/φ(q)` and a constant; it does not grow with the row. Recovering a
depth from the one below is a tail sum over the rows above, `dcell D r = −Σ_{j ≥ r} dcell (D + 1) j`, with no
geometric factor. The doubling enters only through `log(a·2^r) ∈ [r log 2, (r + 1) log 2]`.
**Break 3 (P2).** What the cells cannot give. `dcell (D + 1)` vanishes on every row sequence that is a polynomial
in `r` of degree at most `D`, so the depth-`D` cells give the rows only up to such a polynomial. The limit
`cell d q r a → 0` removes it. That limit is read from the far rows (`B = 1`). So the round trip adds no input:
the far rows give the cells, and the cells with the rows' limit give the far rows back.
**Break 4 (P2).** Uniformity in `a`. The tail bound uses the cell bound's threshold, the same for every `a`; the
limit is taken at each `a` separately by `le_of_tendsto`. Holds.
**Break 5 (P2).** The sizes. Down one depth: `|Δ| ≤ 1/(r + 1)^(B+1) + 1/r^(B+1) ≤ 1/r^B` for `r ≥ 2`. Up one depth:
`Σ_{j < n} 1/(r + j)^(B+2) ≤ (1/r^B)·(1/(r − 1))` by `1/k² ≤ 1/(k − 1) − 1/k`, so `|dcell D r| ≤ 1/r^B` at `r ≥ 2`.
Rows to depth 0: `B ↦ 2B`, with `(r log 2)² ≥ r` from `r ≥ 3`. Depth 0 to rows: `B ↦ B + 1`, with
`log(a·2^r) ≤ 2r` and `2^B ≤ r`. No factor grows with `D` or `r`. Holds.

Pieces, in `analysis/2026-11-28/lean_rh/TableCells.lean`:
- B12a.1 `cells_of_rows D`: `StmtFarRows d q → StmtFarCells D d q`.
- B12a.2 `rows_of_cells D`: `StmtFarCells D d q → (∀ a ∈ [1, 2], cell d q · a → 0) → StmtFarRows d q`.
- B12a.3 `far_rows_through D`: `TableClose.far_rows` through B12a.1 and B12a.2.
- B12a.4 `rh_through_depth D : RiemannHypothesis`, B11.4's chain with the far rows from B12a.3; and
  `rh_through_depth_six := rh_through_depth 6`, depth 6 the depth of the (20,6) zero.

Built 2026-11-29, unit 0656. `TableCells.lean` checked on the first build; `lake build Twisted` with `TableCells` as a
root exits 0. `TableCells.rh_through_depth_six` reads the standard three axioms. The cells carry no input: they come
from `TableClose.far_rows` and return to it, with the rows' limit read from the same far rows.

### B12b The (20,6) zero from the chain — BUILT (from row 80; rows 7 to 79 named)

Julian, 2026-11-29: "B12a then B12b", then "To both". With RH proved in the kernel, the table's depth-6 column
can be read from the chain. `Stage3/TableRoute.lean`, `cell_ne_zero_of_RH`: RH and `80 ≤ r` give
`Construction.tableFrom rowN r 6 ≠ 0`, `rowN m = π(2^m) − π(2^(m−1))`.

**Paths.**
- P1, from row 80. `cell_ne_zero_of_RH` applied to B12a's `rh_through_depth_six`. Holds.
- P2, rows 7 to 25 in the kernel. **Break 1:** they are proved in `lean/` (`Census25.only_four_zeros_le25`, no
  input), on `v4.28.0`, from `PiRow25` and its chunk files (`PiL25_*`, `PiB20_*`), a few hundred generated modules.
  The kernel is `v4.37.0-rc1`. Porting them is its own block. Not built.
- P3, rows 26 to 79. **Break 2:** a depth-6 cell at row `r` reads `π(2^n)` for `n` from `r − 7` to `r`. No Lean proof
  in either tree reaches `π(2^n)` past `n = 25`; `lean/Census25.lean` names the list on rows 26 to 92 as
  `StmtPiData26`. Not built.
- P4, parity. **Break 3:** the depth-6 cell is `Σ_{k ≤ 7} (−1)^k (7 choose k) π(2^(r−k))`, and every `(7 choose k)`
  is odd, so the cell is congruent mod 2 to the sum of eight values of `π(2^n)`. An odd cell is nonzero. The
  parities to row 93 come from the C route (unit 0626), with no Lean proof. Not built.
**Break 4.** Rows below 7: the cell reads some rows at or below 0, where `rowN` is 0. Corrected 2026-11-29 (unit
0658): rows 1 to 6 are not 0 (1, −5, 11, −15, 18, −24); rows 0 and below are 0, the table having no rows there. The
statement starts at row 7, as `Census25` does (`d < r`).

Pieces, in `analysis/2026-11-28/lean_rh/TableDepthSix.lean`:
- B12b.1 `ne_zero_from_80`: `80 ≤ r → tableFrom rowN r 6 ≠ 0`, no hypothesis.
- B12b.2 `StmtDepthSixLow`: for `7 ≤ r < 80`, `tableFrom rowN r 6 = 0 ↔ r = 20`. A named finite statement.
- B12b.3 `only_zero_20`: `StmtDepthSixLow → ∀ r ≥ 7, (tableFrom rowN r 6 = 0 ↔ r = 20)`.

Built 2026-11-29, unit 0657. `TableDepthSix.lean` checked on the first build; `lake build Twisted` with
`TableDepthSix` as a root exits 0. `ne_zero_from_80` and `only_zero_20` read the standard three axioms.
`StmtDepthSixLow` stays a hypothesis: rows 7 to 25 are `lean/`'s (P2), rows 26 to 79 open (P3).

### B13 No zero anywhere past (20,6) — DESIGN (target frozen; Fixes 1–3 written; the corner open; nothing built)

**Correction (2026-11-29, later the same day). B13 was written without searching `lean/` and `lean_stage3/`; most of
it was already proved.** What holds, each checked twice this session:
- `lean/Capstone.lean:50` `only_four_zeros_outside_corner26`: with `Census25.StmtPiData26` (the π list on rows
  26 … 92) and `WeakDepths.StmtRoute13`, every zero of the true table outside `OpenCorner` is one of the four.
  `lake build Capstone` 9890 jobs, exit 0; its `#guard_msgs` pins the three standard axioms.
- `StmtRoute13` is proved with no hypothesis in the kernel: `analysis/2026-11-28/lean_rh/RHApply.lean` `route13`
  (`RouteSharp.weakWindow13_of_RH` on the RH proof's `riemannHypothesis`); `lake build RHApply` 23438 jobs, exit 0,
  axioms `propext, Classical.choice, Quot.sound`. `utilities/check_weld.py` reads `weakWindow13_of_RH -> StmtRoute13`
  WELD OK; the kernel's `RouteTight` states it character for character as `lean_stage3`'s.
- So rows to 25 (Census25), rows to 92 (the census on the π list), depths 1 … 16 past row 92 (`WeakDepths`) and the
  lines `r ≥ 4d + 30` and, from depth 30, `r ≥ 3.7d + 39`, are done. B13a.1 (`6d + 74`) is weaker than those lines and
  is dropped. B13b (the Census25 port) is wanted only to put the capstone in one build.

**What is open, all of it:** (1) `StmtPiData26`, the π values `π(2^n)` for `26 ≤ n ≤ 92` as data, not certified in
Lean; (2) `OpenCorner r d`: `17 ≤ d`, `93 ≤ r`, `r < 4d + 30`, and `r < 3.7d + 39` when `d ≥ 30` — no zero there.
The text below predates this correction; its corner analysis and Fix 3 (moving the line toward `3.54d`) still apply.

Julian, 2026-11-29: "No zero anywhere", and yes to the reading "after (20,6), no depth's crossing lands exactly on
0". Units 0658 to 0660.

**Target.** For every `d ≥ 1` and `r > d`: `Construction.tableFrom rowN r d = 0 → (r, d) ∈ {(2,1), (4,1), (8,3),
(20,6)}`, with no hypothesis, in the kernel. `lean/ToInfinity.lean` holds the same statement on `v4.28.0` with two
inputs: the π list to row 92 (`StmtPiData`) and a relative-error bound past row 92 (`only_four_zeros`,
`only_four_zeros_band`).

**What the target reads.** The prime cell and the composite cell add to `2^(r−1−d)` at every cell (`CONTEXT.md`, the
pair identity; unit 0658), so a zero is a cell where the composites carry the whole power of two. Along the rows,
each depth swings in sign while the residual outweighs the halved main term, then turns positive; the smooth table
does not swing (unit 0659). **Break 0, of the reading Julian confirmed:** the four zeros are not crossings. Each is
a touch, a positive cell on both sides, after its depth's last negative row (unit 0659). The target is unchanged;
in its reading, "no crossing lands on 0" becomes "no cell lands on 0, in a swing or in a touch".

**Regions.** From unit 0660, slopes `r/d` with constants dropped.
- R1, rows to 92, every depth. Finite.
- R2, past row 92, past the square-root ceiling (`r/d` above about 3.54). A size route.
- R3, past row 92, between the frontier (`r/d` about 2.9 at row 92, unit 0643) and the ceiling. Positive cells that
  a ceiling bound does not reach.
- R4, past row 92, before the frontier. The swing region; the residual outweighs the main term.

**Paths, first round** (2026-11-29, before the fixes below).
- P1 (R1). `ToInfinity.census_zero` from the π list. **Break 1:** no Lean proof of the π list past row 25.
- P2 (R2). **Break 2:** the kernel's gate is depth 6 from row 80. **Break 3:** the gate's window condition
  `2d ≤ log 2·(r − d − 1)` holds only from `r/d` about 3.885.
- P3 (R3). **Break 4:** a ceiling that takes each zero at its worst factor does not reach R3.
- P4 (R4). **Break 5:** a zero in the swing region is an exact landing; no size bound excludes it.

**Fix 2 (P2), every depth in the kernel.** Read 2026-11-29. Every piece is already depth-general except the
last inequality:
- `RouteNum.relErrWindow_route_num` (RH, `x₀ = 2^36`, any `r`, any `n`, `x₀² ≤ 2^(r−n)`) gives the window bound with
  `ρ = routeConst x₀ · (log 2 · r) · 2^(−(r−n)/2)`, and `GateEval.routeConst_le` gives `routeConst (2^36) ≤ 414`.
- `TablePort/Interpolant.tableFrom_ne_zero_of_relErr_liRow` is the gate at any `d`, given `1 ≤ r − (d+1)`, the window
  condition `2d ≤ log 2·(r − d − 1)` and `ρ < (log 2)^d/(2r·3^(d+1))`.
- `RouteCell.cell_ne_zero_of_route` and `GateEval.gate_ineq` are the depth-6 instances.
The open piece is the inequality `414·(log 2·r)·2^(−(r−d−1)/2) < (log 2)^d/(2r·3^(d+1))` at every `d`, with the
window condition and `r ≥ d + 73` (from `x₀² ≤ 2^(r−d−1)`). Computed in Python: the least row that meets all three
is 74 at depth 1, 80 at depth 6 (the depth-6 block's 80), 102 at 10, 157 at 20, 318 at 50, 582 at 100, 2651 at
500; `r ≥ 6d + 74` meets them at every depth checked. So R2 in the kernel is `r ≥ 6d + 74`, every `d ≥ 1`, from
RH with no other input. Piece B13a.1 below.

**Fix 3 (P2, the main term), an exact form of the smooth cell.** The window condition comes from bounding the main
term through derivatives. In its place: `1/t = ∫_0^∞ e^(−ut) du` for `t > 0`, and one backward step multiplies
`e^(ct)` by `1 − e^(−c)`. With `a = log 2` and the smooth row `L(m) = ∫_{m−1}^{m} 2^t/t dt`, for `r ≥ d + 2`:

    S(r,d) = ∫_0^a e^(sr) (1 − e^(−s))^(d+1) / s ds  +  (−1)^d ∫_0^∞ e^(−v(r−d−1)) (1 − e^(−v))^(d+1) / v dv.

The first integral is positive and at least of the size `2^(r−d−1)/(a·r)` (the integrand near `s = a`, over a width
`1/r`, with `(1 − e^(−s))^(d+1)` at least a constant times `2^(−(d+1))` there when `d + 1 ≤ r`). The second is at most
`1/(r − d − 1)`, since `(1 − e^(−v))/v ≤ 1` and `(1 − e^(−v))^d ≤ 1`. Checked against the direct differences of
`li` in Python at (20,6), (30,10), (36,12), (14,12) and (9,7), to the quadrature's precision; the second integral
there is 2.3e-6, 2.1e-9, 4.2e-11, 0.025 and 0.047, each below its `1/(r − d − 1)`. So the smooth cell is positive at
every `r ≥ d + 2`, which unit 0659 sees, and the window condition goes. With the square-root ceiling
(`Nonvanishing.error_bound`) in place of the relative one, the size route reaches `r/d` about 3.54 (unit 0660). Piece
B13a.2, after B13a.1; it moves the edge of R2 from `6d + 74` toward `3.54d` plus a constant.

**Break 1, second round: the census cannot reach row 92 in Lean.** `lean/Census25` needed a few hundred generated
modules for `π(2^25)`. A sieve to `2^92` is `2^67` times that; the combinatorial counts (Meissel–Lehmer and its
descendants) cost about `x^(2/3)`, near `2^61` steps at `x = 2^92`; π(x) has no short certificate that I know of.
These are estimates, not measured. **Fix 1:** R1 is no longer "rows to 92". With R2 at `r ≥ 6d + 74`, a cell needs
the census only if it is in no region a proof reaches. R1 becomes Census25's rows to 25 (the overnight port) plus
whatever the corner's route leaves; the π list past 25 is wanted only where that route fails.

**The corner, after Fixes 1 to 3.** What is left is one set: the cells with `d < r < 6d + 74` (R3 and R4 together,
and their rows to 92). On it the target asks for `|cell| ≥ 1`.
- **Break 4, second round.** The residual cell is a sum over the zeros, each multiplied by its own factor
  `|1 − 2^(−ρ)|^(d+1)`. The factors of the zeros come arbitrarily close to the worst one, `1 + 2^(−1/2)`, as `γ log 2`
  comes close to odd multiples of `π`, and `Σ 1/|ρ|` diverges; so the exact factor per zero does not beat the worst
  factor at every cell. Positivity in R3 is cancellation among the zeros. A mean-square bound over the rows would
  give it at most cells, and the target needs every cell. Open.
- **Break 5, second round.** The candidates written in the first round:
  - The composite counterweight: a zero is the composite cell equal to `2^(r−1−d)`. That is the target rewritten; it
    gives a route only with a property of the composite cell that the prime cell does not have. The sign-free count
    (`runs.md` R10) holds for the rows, and the cell is a signed Pascal sum of them again. Open: find the property.
  - Parity by Lucas: the cell is congruent mod 2 to a sum of `π(2^n)`. It needs the parities, which is the census
    again, infinitely. Breaks as a route; stays as a check on single cells.
- **What the corner needs.** At every corner cell, a lower bound on the sum over the zeros that RH does not give: no
  exact cancellation down to the integer 0. The data (rows to 92, units 0643, 0659) has none past (20,6). I have no
  route for it yet.

**Pieces.**
- B13a.1 `ne_zero_band`: RH, `1 ≤ d`, `6d + 74 ≤ r` ⊢ `tableFrom rowN r d ≠ 0`; from
  `relErrWindow_route_num`, `routeConst_le`, `tableFrom_ne_zero_of_relErr_liRow` and the inequality of Fix 2 at every
  `d`; and `RouteCell`'s conversion of the window (the two `StmtRelErrWindow`s, the integral as `liRow`) at depth `d`
  instead of 6, which needs `r − k ≥ 1` on the window. With `rh_through_depth_six`, no hypothesis. Buildable now.
- B13a.2 the exact smooth cell and the square-root ceiling (Fix 3). After B13a.1.
- B13b the Census25 port (rows to 25). The overnight queue.
- The corner: no piece until a route survives its breaks. Unit 0660 records the decision.
