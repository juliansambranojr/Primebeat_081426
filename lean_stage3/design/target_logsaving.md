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

### B6.2b Integrability and the tail under the log saving — OUTLINE

`StmtPsiLogSaving → IntegrableOn (E/t²) (Ioi 1)` (B = 2: `|E t|/t² ≤ 1/(t·(log t)²)`
past `t₀`, integrable by `integrableOn_Ioi_deriv_of_nonneg'` with `g = −1/log t`;
on `(1, t₀]` by `E_div_measurable` and `|E t| ≤ 7t`). `G_eq` restated with that
integrability in place of `NoRunaway`. `|r y| ≤ y/(B·(log y)^B)` past `t₀` by
`integral_Ioi_of_hasDerivAt_of_tendsto'` on `g = −(log t)^(−B)/B`, whose derivative
is `(log t)^(−B−1)/t`: so the ψ saving is taken at `B + 1`, `|E t| ≤ t/(log t)^(B+1)`.

### B6.2c The constant is zero under the log saving — OUTLINE

`phi_sub_pole_le`'s argument with `|r y| ≤ K·y/(log y)²` for `y ≥ y₀` and
`|r y| ≤ K'·y` on `(1, y₀)`, in place of `K·y^α` (the bound `y/(log y)²` alone is not
integrable against `y^(−σ−1)` at `y → 1⁺`, where `log y → 0`):
`‖Phi σ − c/(σ−1)‖ ≤ K'·∫_{(1,y₀)} y^(−σ) + K·∫_{(y₀,∞)} (log y)^(−2) y^(−σ)`, bounded as
`σ → 1⁺` (`y₀ > e`; at `σ = 1` the second is `1/log y₀`), so `(σ − 1)·Phi σ → c`;
`LandauPoleLocal.Phi_regular_at_one` gives `→ 0`.

### B6.2d The leaf — OUTLINE

`|G y| = |r y| ≤ y/(B·(log y)^B)`, then `B + 1` in place of `B` absorbs `1/B`.
