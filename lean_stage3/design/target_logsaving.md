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

### B6.2c The constant is zero under the log saving — OUTLINE

`phi_sub_pole_le`'s argument with `|r y| ≤ K·y/(log y)²` for `y ≥ y₀` and
`|r y| ≤ K'·y` on `(1, y₀)`, in place of `K·y^α` (the bound `y/(log y)²` alone is not
integrable against `y^(−σ−1)` at `y → 1⁺`, where `log y → 0`):
`‖Phi σ − c/(σ−1)‖ ≤ K'·∫_{(1,y₀)} y^(−σ) + K·∫_{(y₀,∞)} (log y)^(−2) y^(−σ)`, bounded as
`σ → 1⁺` (`y₀ > e`; at `σ = 1` the second is `1/log y₀`), so `(σ − 1)·Phi σ → c`;
`LandauPoleLocal.Phi_regular_at_one` gives `→ 0`.

### B6.2d The leaf — OUTLINE

`|G y| = |r y| ≤ y/(B·(log y)^B)`, then `B + 1` in place of `B` absorbs `1/B`.
