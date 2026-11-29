/-
PsiLogSaving — block B6.2a of `lean_stage3/design/target_logsaving.md`
(design slug target_logsaving.md#b62a). 2026-11-28.

The ψ log saving from PNT+'s `MediumPNT`: for every `B > 0`, eventually
`|ψ t − t| ≤ t / (log t)^B`.

Objects. `ψ` is `Chebyshev.psi` (`open scoped Chebyshev`), the same object in
PNT+'s `MediumPNT` and in `Stage3/WindowsOfRH.lean`.

Sizes. `A·exp(−c·(log t)^(1/10)) ≤ (log t)^(−B)` eventually: with
`v = (log t)^(1/10)`, `(log t)^B = v^(10B)` and `v^(10B)·exp(−c v) → 0`.
No factor is lost; every power of `log` loses to `exp(−c v)`.

Regime. P1: 0 < B. P2: t₀ ≤ t.

Defs.
  StmtPsiLogSaving : Prop :=
    ∀ B : ℝ, 0 < B → ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
      |ψ t - t| ≤ t / Real.log t ^ B

Theorems.
  psiLogSaving : StmtPsiLogSaving

Proof. `MediumPNT` gives `c > 0` and `(ψ − id) =O[atTop] (x ↦ x·exp(−c·(log x)^(1/10)))`;
`IsBigO.bound` gives `A`. `v x = (log x)^(1/10)` tends to atTop, so
`v^(10B)·exp(−c·v) → 0` and is eventually `≤ 1/(|A| + 1)`; `v^(10B) = (log x)^B`
by `Real.rpow_mul`. Eventually also `1 < x` and `1 < log x`. On the intersection
`|ψ x − x| ≤ |A|·x·exp(…) ≤ x/(log x)^B`; `Filter.eventually_atTop` gives `t₀`.

Pinned: psiLogSaving, to [propext, Classical.choice, Quot.sound].

What the next slice needs. B6.2b takes `StmtPsiLogSaving` to the integrability
of `E t / t²` on `(1, ∞)` and the tail bound `|r y| ≤ y/(B·(log y)^B)`.
-/
import PrimeNumberTheoremAnd.MediumPNT

open scoped Chebyshev
open Filter Topology Asymptotics

namespace PsiLogSaving

/-- The ψ log saving: for every `B > 0`, eventually `|ψ t − t| ≤ t / (log t)^B`. -/
def StmtPsiLogSaving : Prop :=
  ∀ B : ℝ, 0 < B → ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
    |ψ t - t| ≤ t / Real.log t ^ B

/-- B6.2a: the ψ log saving, from PNT+'s `MediumPNT`. -/
theorem psiLogSaving : StmtPsiLogSaving := by
  intro B hB
  obtain ⟨c, hc, hO⟩ := MediumPNT
  obtain ⟨A, hA⟩ := hO.bound
  have hv : Tendsto (fun x : ℝ => Real.log x ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp Real.tendsto_log_atTop
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * B) c hc).comp hv
  have hsmall : ∀ᶠ x : ℝ in atTop,
      (Real.log x ^ ((1 : ℝ) / 10)) ^ (10 * B) *
        Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)) ≤ 1 / (|A| + 1) :=
    hlim.eventually (ge_mem_nhds (by positivity))
  have hlog : ∀ᶠ x : ℝ in atTop, 1 < Real.log x :=
    Real.tendsto_log_atTop.eventually_gt_atTop 1
  have hx : ∀ᶠ x : ℝ in atTop, (1 : ℝ) < x := eventually_gt_atTop 1
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hA.and (hsmall.and (hlog.and hx)))
  refine ⟨t₀, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ht₀ t ht
  have hL : 0 < Real.log t := by linarith
  have hLB : 0 < Real.log t ^ B := Real.rpow_pos_of_pos hL B
  have he : 0 < Real.exp (-c * Real.log t ^ ((1 : ℝ) / 10)) := Real.exp_pos _
  have ht0 : 0 < t := by linarith
  have hpow : (Real.log t ^ ((1 : ℝ) / 10)) ^ (10 * B) = Real.log t ^ B := by
    rw [← Real.rpow_mul hL.le, show (1 : ℝ) / 10 * (10 * B) = B by ring]
  rw [hpow] at h2
  rw [Pi.sub_apply, id_eq, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos ht0 he)] at h1
  have key : |ψ t - t| ≤ |A| * (t * Real.exp (-c * Real.log t ^ ((1 : ℝ) / 10))) :=
    le_trans h1 (mul_le_mul_of_nonneg_right (le_abs_self A) (mul_pos ht0 he).le)
  have hA1 : |A| * (1 / (|A| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  rw [le_div_iff₀ hLB]
  calc |ψ t - t| * Real.log t ^ B
      ≤ |A| * (t * Real.exp (-c * Real.log t ^ ((1 : ℝ) / 10))) * Real.log t ^ B :=
        mul_le_mul_of_nonneg_right key hLB.le
    _ = t * (|A| * (Real.log t ^ B * Real.exp (-c * Real.log t ^ ((1 : ℝ) / 10)))) := by
        ring
    _ ≤ t * (|A| * (1 / (|A| + 1))) := by
        gcongr
    _ ≤ t * 1 := by
        gcongr
    _ = t := mul_one t

/-- info: 'PsiLogSaving.psiLogSaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms psiLogSaving

end PsiLogSaving
