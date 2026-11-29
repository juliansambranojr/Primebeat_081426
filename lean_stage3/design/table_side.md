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

### B7.2 The π-form Landau criterion — OUTLINE (a rung)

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

### B7.2.2 Riemann's count above the table's, and its Mellin form — SKETCH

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

### B7.3 The transfer on the table — OPEN

`StmtRowsLower θ` for every `θ > 1/2`: the rows of every ladder from below at size `2^(rθ)`.
This is the table-side form of `target_transfer.md` B6: what carries a row's residual
from below.
