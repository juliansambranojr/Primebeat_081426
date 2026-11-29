# target_logsaving.md — the leaf `StmtGLogSaving` of block B6.1, from PNT+

Written 2026-11-28 in Julian's loop. Discharges the second leaf of
`target_transfer.md` B6.1, leaving `StmtTransfer` as the only open statement
between the table and RH. Every name below was grepped in `lean_stage3`'s tree.

The leaf, copied from `target_transfer.md` B6.1 and restated nowhere else:

    StmtGLogSaving : Prop :=
      ∀ B : ℝ, 0 < B → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
        |LandauWindow.G y| ≤ y / Real.log y ^ B

Route. `G y = c₀·y + r y` with `c₀ = 1 + γ + ∫_{(1,∞)} E/t²`,
`r y = −y·∫_{(y,∞)} E/t²`, `E t = ψ t − t` (`WindowsOfRH.G_eq`, whose proof uses
only the integrability of `E/t²`). PNT+ `MediumPNT` gives `|E t| ≤ t/(log t)^B` for
every `B` (B6.2a). Then `E/t²` is integrable and `|r y| ≤ y/(B·(log y)^B)` (B6.2b),
`c₀ = 0` by `Phi`'s regularity at 1 (B6.2c), and the leaf follows (B6.2d).

### B6.2a The ψ log saving from MediumPNT — PROVED (unit 0628: `PsiLogSaving.psiLogSaving`; the module imports `PrimeNumberTheoremAnd.MediumPNT` itself, since `Stage3/ExplicitBump.lean` imports only Mathlib)

    Objects.   `ψ` is `Chebyshev.psi` (`open scoped Chebyshev`), the same object in
               PNT+'s `MediumPNT` and in `Stage3/WindowsOfRH.lean`.
    Sizes.     `A·exp(−c·(log t)^(1/10)) ≤ (log t)^(−B)` eventually: with
               `v = (log t)^(1/10)`, `(log t)^B = v^(10B)` and `v^(10B)·exp(−c v) → 0`.
               Lost-factor check: none; every power of `log` loses to `exp(−c v)`.
               By hand, c = 1, B = 1, A = 1: at v = 40 (log t = 40^10 ≈ 1.05·10^16),
               v^10·e^(−40) = 1.05·10^16 · 4.25·10^(−18) ≈ 0.045 ≤ 1.
    Regime.    P1: 0 < B.  P2: t₀ ≤ t.
    Defs.      StmtPsiLogSaving : Prop :=
                 ∀ B : ℝ, 0 < B → ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
                   |ψ t - t| ≤ t / Real.log t ^ B
    Theorems.  psiLogSaving : StmtPsiLogSaving
    Proof.     From MediumPNT: `c > 0` and `(ψ − id) =O[atTop] (x ↦ x·exp(−c·(log x)^(1/10)))`;
               `IsBigO.bound` gives `A` with eventually `|ψ x − x| ≤ A·|x·exp(…)|`.
               `v x := (log x)^(1/10)` tends to atTop (`tendsto_rpow_atTop` with 1/10 > 0
               composed with `Real.tendsto_log_atTop`). `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
               (10·B) c hc` composed with it: `v^(10B)·exp(−c·v) → 0`, so eventually
               `≤ 1/(|A| + 1)`. `v^(10B) = (log x)^B` by `Real.rpow_mul` (log x ≥ 0,
               (1/10)·(10B) = B). Eventually also `1 < x` and `0 < log x`. On the
               intersection: `|ψ x − x| ≤ |A|·x·exp(…) ≤ x·(log x)^B⁻¹ · (|A|·(1/(|A|+1)))
               ≤ x/(log x)^B`. `Filter.eventually_atTop` gives `t₀`.
    Composes.  theorem MediumPNT : ∃ c > 0,
                 (ψ - id) =O[atTop]
                   fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))
                 (`.lake/packages/PrimeNumberTheoremAnd/PrimeNumberTheoremAnd/MediumPNT.lean:3710`;
                 import `PrimeNumberTheoremAnd.MediumPNT`, as `Stage3/ExplicitBump.lean` does)
               Asymptotics.IsBigO.bound : f =O[l] g → ∃ c : ℝ, ∀ᶠ x in l, ‖f x‖ ≤ c * ‖g x‖
               tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s : ℝ) (b : ℝ) (hb : 0 < b) :
                 Tendsto (fun x : ℝ => x ^ s * exp (-b * x)) atTop (𝓝 0)
               tendsto_rpow_atTop {y : ℝ} (hy : 0 < y) : Tendsto (fun x : ℝ => x ^ y) atTop atTop
               Real.tendsto_log_atTop : Tendsto log atTop atTop
               Real.rpow_mul {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) : x ^ (y * z) = (x ^ y) ^ z
               Filter.eventually_atTop : (∀ᶠ x in atTop, p x) ↔ ∃ a, ∀ b, a ≤ b → p b
    Module.    `Stage3/PsiLogSaving.lean`, namespace `PsiLogSaving`. Pinned: psiLogSaving.
    Open.      none. Next: B6.2b.

### B6.2b Integrability and the tail under the log saving — PROVED (unit 0631: `PsiTail.integral_logTail`, `PsiTail.E_div_integrableOn_of_saving`, `PsiTail.G_eq_of_integrable`, `PsiTail.r_le_of_saving`)

    Objects.   `WindowsOfRH.E t = ψ t − t`, `WindowsOfRH.c0`, `WindowsOfRH.r y =
               −y·∫_{(y,∞)} E/t²` (`Stage3/WindowsOfRH.lean:289–297`, defs only, no RH).
               `WindowsOfRH.G_eq` (`:362`) connects them to `LandauWindow.G`; its only use
               of `NoRunaway` is `E_div_integrableOn hN` on its first line, so
               `G_eq_of_integrable` is its proof with the integrability as a hypothesis.
               The tail weight `w_B t = (log t)^(−(B+1))/t` has the antiderivative
               `g_B t = −(log t)^(−B)/B`.
    Sizes.     `∫_{(a,∞)} w_B = (log a)^(−B)/B`, exact. With the ψ saving at `B + 1`,
               `|E t/t²| ≤ w_B t`, so `|r y| ≤ y·(log y)^(−B)/B`. Integrability needs the
               saving at 2: at 1 the weight is `1/(t log t)`, whose integral is `log log t`,
               divergent. Lost-factor check: none; the tail integral is exact.
               By hand, B = 1, a = e: `∫_{(e,∞)} (log t)^(−2)/t = [−1/log t]_e^∞ = 1
               = (log e)^(−1)/1`.
    Regime.    S1: 0 < B.  S2: 1 < a (so log a > 0).  S3: max t₀ 2 ≤ t.  S4: 1 < y.
    Defs.      none
    Theorems.  hasDerivAt_logTail {B t : ℝ} (hB : 0 < B) (ht : 1 < t) :
                 HasDerivAt (fun u : ℝ => -(Real.log u ^ (-B)) / B)
                   (Real.log t ^ (-(B + 1)) / t) t
               integral_logTail {B a : ℝ} (hB : 0 < B) (ha : 1 < a) :
                 IntegrableOn (fun t : ℝ => Real.log t ^ (-(B + 1)) / t) (Set.Ioi a) ∧
                   ∫ t in Set.Ioi a, Real.log t ^ (-(B + 1)) / t = Real.log a ^ (-B) / B
               E_div_le_of_saving {B t₀ t : ℝ}
                 (h : ∀ t : ℝ, t₀ ≤ t → |ψ t - t| ≤ t / Real.log t ^ B)
                 (ht : max t₀ 2 ≤ t) :
                 |WindowsOfRH.E t / t ^ 2| ≤ Real.log t ^ (-B) / t
               E_div_integrableOn_of_saving (h : PsiLogSaving.StmtPsiLogSaving) :
                 IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1)
               G_eq_of_integrable
                 (hint : IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1))
                 {y : ℝ} (hy : 1 < y) :
                 LandauWindow.G y = WindowsOfRH.c0 * y + WindowsOfRH.r y
               r_le_of_saving (h : PsiLogSaving.StmtPsiLogSaving) {B : ℝ} (hB : 0 < B) :
                 ∃ y₀ : ℝ, 1 < y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
                   |WindowsOfRH.r y| ≤ y * (Real.log y ^ (-B) / B)
    Proof.     hasDerivAt_logTail: `Real.hasDerivAt_log` (t ≠ 0) then `.rpow_const`
               (left disjunct: `Real.log t ≠ 0` from `Real.log_pos ht`), then `.neg.div_const B`;
               the derivative `-(t⁻¹ * (-B) * log t ^ (-B - 1)) / B` equals the target by
               `-B - 1 = -(B + 1)` (`ring`) and `field_simp` (B ≠ 0, t ≠ 0).
               integral_logTail: g' ≥ 0 on Ioi a by `div_nonneg (Real.rpow_nonneg (log_nonneg) _)`;
               g → 0: `((tendsto_rpow_neg_atTop hB).comp Real.tendsto_log_atTop).neg.div_const B`,
               then `neg_zero, zero_div`. Integrability by `integrableOn_Ioi_deriv_of_nonneg'`,
               the value by `integral_Ioi_of_hasDerivAt_of_nonneg'`: `0 - (-(L^(-B))/B)`, `ring`.
               The `hderiv` argument: x ∈ Ici a gives 1 < x from S2.
               E_div_le_of_saving: t ≥ 2 so `0 < Real.log t` (`Real.log_pos`, 1 < t). `abs_div`,
               `abs_of_pos (t^2 > 0)`, `div_le_iff₀`; the saving gives `|ψ t − t| ≤ t / L^B`;
               `Real.rpow_neg hL.le` turns `L^(-B)` into `(L^B)⁻¹`; the goal
               `t / L^B ≤ (L^B)⁻¹ / t * t^2` closes by `field_simp` then `le_of_eq`, `ring`
               (t > 0, L^B > 0 by `Real.rpow_pos_of_pos`). `simp only [WindowsOfRH.E]` first.
               E_div_integrableOn_of_saving: `obtain ⟨t₀, h₂⟩ := h 2 two_pos`; a := max t₀ 2.
               Split `Set.Ioi 1 = Ioc 1 a ∪ Ioi a` (`Set.Ioc_union_Ioi_eq_Ioi`, 1 ≤ a). On
               `Ioc 1 a`: the first bullet of `WindowsOfRH.E_div_integrableOn` (lines 334–346)
               verbatim with `max x₀ 1` read as `a`. On `Ioi a`: `Integrable.mono'` with the
               bound `(integral_logTail one_pos (1 < a)).1`, after
               `show (-(1 + 1) : ℝ) = -2 by norm_num`; the pointwise bound is
               `E_div_le_of_saving h₂ (le_of_lt ht)` with `B = 2`, under
               `ae_restrict_iff' measurableSet_Ioi`.
               G_eq_of_integrable: `WindowsOfRH.G_eq`'s proof (lines 364–391) verbatim, its first
               line `have hint := E_div_integrableOn hN` deleted; `rampSum_eq_integral`,
               `c0`, `r` are `WindowsOfRH.`-qualified, or `open WindowsOfRH`.
               r_le_of_saving: `obtain ⟨t₀, h₁⟩ := h (B + 1) (by linarith)`; y₀ := max t₀ 2,
               1 < y₀ from `le_max_right`. For y ≥ y₀: `hb := integral_logTail hB (1 < y)`;
               `norm_integral_le_of_norm_le hb.1` with the pointwise bound
               `E_div_le_of_saving h₁ (hy.trans ht.le)` at `B + 1`, so
               `|∫_{(y,∞)} E/t²| ≤ L(y)^(-B)/B` after `hb.2`. Then `tail_le`'s last four lines
               (WindowsOfRH.lean:428–433): `simp only [WindowsOfRH.r]`, `abs_mul, abs_neg,
               abs_of_pos`, `mul_le_mul_of_nonneg_left`.
    Composes.  def E (t : ℝ) : ℝ := ψ t - t                           (WindowsOfRH.lean:289)
               def c0 : ℝ := 1 + Real.eulerMascheroniConstant + ∫ t in Set.Ioi 1, E t / t ^ 2
               def r (y : ℝ) : ℝ := -y * ∫ t in Set.Ioi y, E t / t ^ 2
               theorem E_div_measurable : Measurable (fun t : ℝ => E t / t ^ 2)
               theorem rampSum_eq_integral {y : ℝ} (hy : 1 ≤ y) : …   (WindowsOfRH.lean:120,
                 used only through G_eq's proof as copied)
               def StmtPsiLogSaving : Prop := ∀ B : ℝ, 0 < B → ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
                 |ψ t - t| ≤ t / Real.log t ^ B           (Stage3/PsiLogSaving.lean, unit 0628)
               Real.hasDerivAt_log (hx : x ≠ 0) : HasDerivAt log x⁻¹ x
               HasDerivAt.rpow_const (hf : HasDerivAt f f' x) (hx : f x ≠ 0 ∨ 1 ≤ p) :
                 HasDerivAt (fun y => f y ^ p) (f' * p * f x ^ (p - 1)) x
               tendsto_rpow_neg_atTop {y : ℝ} (hy : 0 < y) :
                 Tendsto (fun x : ℝ => x ^ (-y)) atTop (𝓝 0)
               integrableOn_Ioi_deriv_of_nonneg' (hderiv : ∀ x ∈ Ici a, HasDerivAt g (g' x) x)
                 (g'pos : ∀ x ∈ Ioi a, 0 ≤ g' x) (hg : Tendsto g atTop (𝓝 l)) :
                 IntegrableOn g' (Ioi a)
               integral_Ioi_of_hasDerivAt_of_nonneg' (same hypotheses) :
                 ∫ x in Ioi a, g' x = l - g a
               MeasureTheory.norm_integral_le_of_norm_le {f : α → G} {g : α → ℝ}
                 (hg : Integrable g μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) : ‖∫ x, f x ∂μ‖ ≤ ∫ x, g x ∂μ
               Integrable.mono' (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ)
                 (h : ∀ᵐ a ∂μ, ‖f a‖ ≤ g a) : Integrable f μ
               (open the two WindowsOfRH proofs named above, and only those lines)
    Module.    `Stage3/PsiTail.lean`, namespace `PsiTail`, slug `b62b`; imports
               `Stage3.WindowsOfRH` and `Stage3.PsiLogSaving` (both grepped: WindowsOfRH.lean:44
               `namespace WindowsOfRH`; it opens `ArithmeticFunction.vonMangoldt Chebyshev`).
               Pinned: integral_logTail, E_div_integrableOn_of_saving, G_eq_of_integrable,
               r_le_of_saving.
    Open.      none. Next: B6.2c.

### B6.2c The constant is zero under the log saving, and the leaf — PROVED (unit 0641: `GLogSaving.c0_eq_zero`, `GLogSaving.gLogSaving`, `GLogSaving.rh_of_transfer_only`; B6.2d folded in)

    Objects.   `WindowsOfRH.E, c0, r` and `PsiTail.G_eq_of_integrable` (B6.2b): `G y = c0·y + r y`
               on `(1, ∞)`. `LandauMellinG.Phi` is G's Mellin transform (`mellin_G`), regular at 1
               (`LandauPoleLocal.Phi_regular_at_one`). `WindowsOfRH.phi_sub_pole_le` bounds
               `‖Phi σ − c/(σ − 1)‖` by `∫ K·y^(α−σ−1)`; here the majorant is any integrable `b`
               with `|r y|/y² ≤ b y`, since `y^(−σ−1) ≤ y^(−2)` for σ > 1, y > 1. The majorant is
               `b y = A/(y·(1 + log y)²)`, whose antiderivative is `−(1 + log y)⁻¹`.
               The leaf `TargetTransfer.StmtGLogSaving` is the connecting statement (B6.1).
    Sizes.     On `(1, y₀]`: `|r y| ≤ C₀·y` with `C₀ = ∫_{(1,∞)} |E/t²|`, so `|r y|/y² ≤ C₀/y
               ≤ C₀(1 + log y₀)²/(y(1 + log y)²)`. On `[y₀, ∞)`, y₀ ≥ e: `|r y| ≤ y·(log y)^(−2)/2`
               (r_le_of_saving at B = 2), and `1 + log y ≤ 2 log y`, so `|r y|/y² ≤ 1/(2y log² y)
               ≤ 2/(y(1 + log y)²)`. A := max 2 (C₀(1 + log y₀)²). `∫_{(1,∞)} b = A`, so
               `‖Phi σ − c0/(σ − 1)‖ ≤ A` for every σ > 1 and `(σ − 1)·Phi σ → c0`; regularity gives 0.
               Lost-factor check: none; the majorant does not depend on σ.
               By hand, y = e: `1/(2e·1) = 0.184` and `2/(e·(1 + 1)²) = 0.184`, equal, as the
               constant 2 was chosen. `∫_1^∞ dy/(y(1 + log y)²) = [−1/(1 + log y)]_1^∞ = 1`.
    Regime.    C1: `h : PsiLogSaving.StmtPsiLogSaving`.  C2: 1 ≤ t (for the antiderivative).
               C3: 1 < σ.  C4: 1 < y.
    Defs.      none
    Theorems.  hasDerivAt_invLog {t : ℝ} (ht : 1 ≤ t) :
                 HasDerivAt (fun u : ℝ => -(1 + Real.log u)⁻¹) (1 / (t * (1 + Real.log t) ^ 2)) t
               integrableOn_invLog :
                 IntegrableOn (fun t : ℝ => 1 / (t * (1 + Real.log t) ^ 2)) (Set.Ioi 1)
               r_le_mul (hint : IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1))
                 {y : ℝ} (hy : 1 < y) :
                 |WindowsOfRH.r y| ≤ y * ∫ t in Set.Ioi 1, |WindowsOfRH.E t / t ^ 2|
               r_div_le (h : PsiLogSaving.StmtPsiLogSaving) :
                 ∃ A : ℝ, ∀ y ∈ Set.Ioi (1 : ℝ),
                   |WindowsOfRH.r y| / y ^ 2 ≤ A * (1 / (y * (1 + Real.log y) ^ 2))
               phi_sub_pole_le_of {c : ℝ} {r b : ℝ → ℝ}
                 (hG : ∀ y ∈ Set.Ioi (1 : ℝ), LandauWindow.G y = c * y + r y)
                 (hb : IntegrableOn b (Set.Ioi 1))
                 (hrb : ∀ y ∈ Set.Ioi (1 : ℝ), |r y| / y ^ 2 ≤ b y) {σ : ℝ} (hσ : 1 < σ) :
                 ‖LandauMellinG.Phi σ - c / ((σ : ℂ) - 1)‖ ≤ ∫ y in Set.Ioi 1, b y
               const_eq_zero_of_bdd {c B₀ : ℝ}
                 (hbd : ∀ σ : ℝ, 1 < σ → ‖LandauMellinG.Phi σ - c / ((σ : ℂ) - 1)‖ ≤ B₀) : c = 0
               c0_eq_zero (h : PsiLogSaving.StmtPsiLogSaving) : WindowsOfRH.c0 = 0
               gLogSaving : TargetTransfer.StmtGLogSaving
               rh_of_transfer_only (hT : TargetTransfer.StmtTransfer) : RiemannHypothesis
    Proof.     hasDerivAt_invLog: t > 0, `1 + log t ≥ 1 > 0` (`Real.log_nonneg`). Typed
               `h1 : HasDerivAt (fun u => 1 + Real.log u) (t⁻¹) t := (Real.hasDerivAt_log (ne_of_gt _)).const_add 1`,
               `h2 := (h1.inv (ne_of_gt _)).neg`, then `h2.congr_deriv` with `field_simp` (DESIGN § 2: no `convert`).
               integrableOn_invLog: `integrableOn_Ioi_deriv_of_nonneg'` with g := `fun u => -(1 + log u)⁻¹`,
               hderiv from hasDerivAt_invLog (x ∈ Ici 1), g' ≥ 0 by `one_div_nonneg.2 (mul_nonneg _ (sq_nonneg _))`,
               and `g → 0`: `(tendsto_inv_atTop_zero.comp
               (tendsto_atTop_add_const_left _ 1 Real.tendsto_log_atTop)).neg` with `neg_zero`.
               r_le_mul: `simp only [WindowsOfRH.r]`, `abs_mul`, `abs_neg`, `abs_of_pos (y > 0)`;
               `mul_le_mul_of_nonneg_left _ (y ≥ 0)`; `(norm_integral_le_integral_norm _).trans
               (setIntegral_mono_set hint.norm (ae_of_all _ fun _ => norm_nonneg _)
               (Set.Ioi_subset_Ioi hy.le).eventuallyLE)`, with `Real.norm_eq_abs` both sides.
               r_div_le: as Sizes. `⟨y₁, hy₁, hr₁⟩ := PsiTail.r_le_of_saving h two_pos`;
               y₀ := `max y₁ (Real.exp 1)`; hint := `PsiTail.E_div_integrableOn_of_saving h`; C₀ as Sizes,
               `0 ≤ C₀` by `setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _`. Case `y < y₀`:
               `div_le_div_of_nonneg_right (r_le_mul hint hy) (y² ≥ 0)`, `y·C₀/y² = C₀/y` (`field_simp`), and
               `(1 + log y)² ≤ (1 + log y₀)²` by `pow_le_pow_left₀` with `Real.log_le_log`; the chain
               `C₀/y = C₀·(1+log y)²·(1/(y(1+log y)²)) ≤ C₀(1+log y₀)²·(1/(…)) ≤ A·(1/(…))` factorwise
               (`mul_le_mul_of_nonneg_right`, `le_max_right`). Case `y₀ ≤ y`: `1 ≤ log y` by
               `(Real.le_log_iff_exp_le (y > 0)).2 (le_max_right _ _ |>.trans _)`; `hr₁ y (le_max_left … |>.trans _)`;
               `log y ^ (-2 : ℝ) = (log y ^ 2)⁻¹` (`Real.rpow_neg`, `Real.rpow_two`); then
               `|r y|/y² ≤ (log y ^ 2)⁻¹/(2y)` (`div_le_div_of_nonneg_right`, `field_simp`) and
               `(log y ^ 2)⁻¹/(2y) ≤ 2·(1/(y(1 + log y)²))`: with L := log y, `(1 + L)² ≤ (2L)² = 4L²`
               by `pow_le_pow_left₀ (by linarith) (by linarith : 1 + L ≤ 2 * L) 2` and `mul_pow`; both sides
               are `1/(2yL²)` and `2/(y(1+L)²)` after `field_simp`, compared by `div_le_div_iff₀` (denominators
               > 0) and `linarith` on `y·(1+L)² ≤ y·(4L²)` (`mul_le_mul_of_nonneg_left`); `le_max_left` for `2 ≤ A`.
               phi_sub_pole_le_of: `WindowsOfRH.phi_sub_pole_le`'s proof (`Stage3/WindowsOfRH.lean:153–197`)
               verbatim through `rw [hdiff]`; then `refine norm_integral_le_of_norm_le hb ?_` in place of
               `hbint`/`hbval`; the pointwise step after `rw [hre]` becomes `|r y| · y^(−σ−1) ≤ |r y| / y^2 ≤ b y`:
               `y^(−σ−1) ≤ y^(−2 : ℝ)` (`Real.rpow_le_rpow_of_exponent_le (1 ≤ y)`, `−σ−1 ≤ −2`),
               `y^(−2 : ℝ) = (y^2)⁻¹` (`Real.rpow_neg`, `Real.rpow_two`), `div_eq_mul_inv`, `mul_le_mul_of_nonneg_left`.
               const_eq_zero_of_bdd: `WindowsOfRH.const_eq_zero`'s proof (`:203–264`) verbatim, with
               `K / (1 - α)` read as `B₀` in `hb`, and the three lines from `have hle` to `exact` replaced by
               `exact mul_le_mul_of_nonneg_left (hbd σ hσ1) (by linarith)`.
               c0_eq_zero: hint as above; `hG y hy := PsiTail.G_eq_of_integrable hint hy`;
               `⟨A, hA⟩ := r_div_le h`; `hb := integrableOn_invLog.const_mul A`;
               `const_eq_zero_of_bdd (fun σ hσ => phi_sub_pole_le_of hG hb hA hσ)`.
               gLogSaving: `intro B hB`; h := `PsiLogSaving.psiLogSaving`; `⟨y₁, hy₁, hr⟩ := PsiTail.r_le_of_saving h
               (B := B + 1) (by linarith)`; y₀ := `max y₁ (Real.exp 1)`. For y ≥ y₀: y > 1, `1 ≤ log y` as above;
               `G y = r y` (G_eq_of_integrable, `c0_eq_zero h`, `zero_mul`, `zero_add`);
               `|r y| ≤ y·(L^(−(B+1))/(B+1)) ≤ y·L^(−B) = y / L^B`: `div_le_self (rpow_nonneg) (1 ≤ B + 1)`,
               `Real.rpow_le_rpow_of_exponent_le (1 ≤ L) (by linarith)`, `Real.rpow_neg (L ≥ 0)`, `div_eq_mul_inv`.
               rh_of_transfer_only: `TargetTransfer.rh_of_transfer hT gLogSaving`.
    Composes.  def WindowsOfRH.E (t : ℝ) : ℝ := ψ t - t
               def WindowsOfRH.c0 : ℝ := 1 + Real.eulerMascheroniConstant + ∫ t in Set.Ioi 1, E t / t ^ 2
               def WindowsOfRH.r (y : ℝ) : ℝ := -y * ∫ t in Set.Ioi y, E t / t ^ 2
               theorem PsiLogSaving.psiLogSaving : StmtPsiLogSaving
               theorem PsiTail.E_div_integrableOn_of_saving (h : PsiLogSaving.StmtPsiLogSaving) :
                 IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1)
               theorem PsiTail.G_eq_of_integrable
                 (hint : IntegrableOn (fun t : ℝ => WindowsOfRH.E t / t ^ 2) (Set.Ioi 1))
                 {y : ℝ} (hy : 1 < y) : LandauWindow.G y = WindowsOfRH.c0 * y + WindowsOfRH.r y
               theorem PsiTail.r_le_of_saving (h : PsiLogSaving.StmtPsiLogSaving) {B : ℝ} (hB : 0 < B) :
                 ∃ y₀ : ℝ, 1 < y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
                   |WindowsOfRH.r y| ≤ y * (Real.log y ^ (-B) / B)
               theorem WindowsOfRH.phi_sub_pole_le, WindowsOfRH.const_eq_zero: their proofs are copied
                 (open `Stage3/WindowsOfRH.lean` lines 145–264 only)
               def TargetTransfer.StmtGLogSaving : Prop :=
                 ∀ B : ℝ, 0 < B → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
                   |LandauWindow.G y| ≤ y / Real.log y ^ B
               theorem TargetTransfer.rh_of_transfer (hT : StmtTransfer) (hL : StmtGLogSaving) :
                 RiemannHypothesis
               theorem HasDerivAt.inv (hc : HasDerivAt c c' x) (hx : c x ≠ 0) :
                 HasDerivAt (fun y => (c y)⁻¹) (-c' / c x ^ 2) x
               theorem integrableOn_Ioi_deriv_of_nonneg' (hderiv : ∀ x ∈ Ici a, HasDerivAt g (g' x) x)
                 (g'pos : ∀ x ∈ Ioi a, 0 ≤ g' x) (hg : Tendsto g atTop (𝓝 l)) : IntegrableOn g' (Ioi a)
               theorem setIntegral_mono_set [OrderClosedTopology E] (hfi : IntegrableOn f t μ)
                 (hf : 0 ≤ᵐ[μ.restrict t] f) (hst : s ≤ᵐ[μ] t) : ∫ x in s, f x ∂μ ≤ ∫ x in t, f x ∂μ
                 (grep the exact hypotheses before use)
               theorem Real.rpow_neg {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : x ^ (-y) = (x ^ y)⁻¹
               theorem Real.rpow_two (x : ℝ) : x ^ (2 : ℝ) = x ^ 2
               theorem Real.le_log_iff_exp_le (hy : 0 < y) : x ≤ log y ↔ exp x ≤ y
               theorem Real.rpow_le_rpow_of_exponent_le (hx : 1 ≤ x) (hyz : y ≤ z) : x ^ y ≤ x ^ z
               theorem div_le_self (ha : 0 ≤ a) (hb : 1 ≤ b) : a / b ≤ a
    Module.    `Stage3/GLogSaving.lean`, namespace `GLogSaving`, slug `b62c`; imports `Stage3.PsiTail`,
               `Stage3.TargetTransfer`. Pinned: c0_eq_zero, gLogSaving, rh_of_transfer_only.
    Open.      none. Depends on B6.2b (0631) committed. After it, `StmtTransfer` is the only open
               statement of the side route, as B7.3 is of the table route.
