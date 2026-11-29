/-
TargetTransfer — the transfer and a log saving give the target.
Block B6.1 of `lean_stage3/design/target_transfer.md`, design slug
`target_transfer.md#b61`. 2026-11-28.

  StmtTransfer             the leaf: for every ε > 0 there are K, c > 0 and x₀ such that
                             each x ≥ x₀ has some x₁ ≥ 1 with x^c ≤ log x₁ and
                             G x ≤ K·x^(1/2+ε) + x^(1+ε)·|G x₁|/x₁
  StmtGLogSaving           the leaf: for every B > 0, |G y| ≤ y/(log y)^B for all large y
  windowBound_of_transfer  T1 1/2 < θ, T2 θ < 1, StmtTransfer, StmtGLogSaving →
                             ∃ C, LandauWindow.WindowBound θ 1 C
  target_of_transfer       StmtTransfer, StmtGLogSaving → Stage3.Target
  rh_of_transfer           StmtTransfer, StmtGLogSaving → RiemannHypothesis

The sizes, at `x` with `ε = θ − 1/2` and `B = 1/c`: the transfer's second term is
`x^(1+ε)·|G x₁|/x₁ ≤ x^(1+ε)·(log x₁)^(−B) ≤ x^(1+ε)·(x^c)^(−1/c) = x^ε ≤ x^θ`; its
first term is `K·x^θ`. So `G x ≤ (|K| + 1)·x^θ` for every large `x`, which gives the
window bound with `δ = 1`. No factor that grows with `x` is lost: `x^(1+ε)` is beaten
by `(log x₁)^(−B)` with `B` free.

NEITHER LEAF IS PROVED HERE. `StmtTransfer` and `StmtGLogSaving` are hypotheses. This
module proves that the two together give `Stage3.Target`, and so the Riemann
hypothesis through `Stage3.rh_of_target`.

What the next slice needs: B6.2, `StmtGLogSaving` from PNT+ `MediumPNT`; the
transfer is B6.3 and after.

Pinned: windowBound_of_transfer, target_of_transfer, rh_of_transfer.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.Target

namespace TargetTransfer

noncomputable section

/-- **The transfer, as a statement.** For every `ε > 0` there are `K`, `c > 0` and `x₀`
such that each `x ≥ x₀` has some `x₁ ≥ 1` with `x^c ≤ log x₁` and
`G x ≤ K·x^(1/2+ε) + x^(1+ε)·|G x₁|/x₁`. -/
def StmtTransfer : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K c x₀ : ℝ, 0 < c ∧ ∀ x : ℝ, x₀ ≤ x →
    ∃ x₁ : ℝ, 1 ≤ x₁ ∧ x ^ c ≤ Real.log x₁ ∧
      LandauWindow.G x ≤ K * x ^ ((1 : ℝ) / 2 + ε)
        + x ^ (1 + ε) * (|LandauWindow.G x₁| / x₁)

/-- **The log saving for `G`, as a statement.** For every `B > 0`,
`|G y| ≤ y/(log y)^B` for all large `y`. -/
def StmtGLogSaving : Prop :=
  ∀ B : ℝ, 0 < B → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
    |LandauWindow.G y| ≤ y / Real.log y ^ B

/-- The transfer and the log saving give, at every `θ` in `(1/2, 1)`, the window bound
with `δ = 1`: `G y ≤ C·y^θ` on `[Y, Y^2]` for arbitrarily large `Y`. -/
theorem windowBound_of_transfer {θ : ℝ} (hθ1 : 1 / 2 < θ) (hθ2 : θ < 1)
    (hT : StmtTransfer) (hL : StmtGLogSaving) :
    ∃ C : ℝ, LandauWindow.WindowBound θ 1 C := by
  obtain ⟨K, c, x₀, hc, hx⟩ := hT (θ - 1 / 2) (by linarith)
  obtain ⟨y₀, hy⟩ := hL (1 / c) (one_div_pos.mpr hc)
  refine ⟨|K| + 1, ?_⟩
  have key : ∀ x : ℝ,
      max (max x₀ 1) ((max (Real.log (max y₀ 2)) 1) ^ (1 / c)) ≤ x →
      LandauWindow.G x ≤ (|K| + 1) * x ^ θ := by
    intro x hX
    have hx0 : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hx1 : 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hxM : (max (Real.log (max y₀ 2)) 1) ^ (1 / c) ≤ x := le_trans (le_max_right _ _) hX
    have hxpos : 0 < x := by linarith
    obtain ⟨x₁, hx₁1, hx₁c, hG⟩ := hx x hx0
    have hM0 : 0 ≤ max (Real.log (max y₀ 2)) 1 := le_trans zero_le_one (le_max_right _ _)
    have hMc : max (Real.log (max y₀ 2)) 1 ≤ x ^ c := by
      have h1 : ((max (Real.log (max y₀ 2)) 1) ^ (1 / c)) ^ c ≤ x ^ c :=
        Real.rpow_le_rpow (Real.rpow_nonneg hM0 _) hxM hc.le
      have h2 : ((max (Real.log (max y₀ 2)) 1) ^ (1 / c)) ^ c
          = max (Real.log (max y₀ 2)) 1 := by
        rw [← Real.rpow_mul hM0, one_div_mul_cancel hc.ne', Real.rpow_one]
      linarith
    have hlog1 : 1 ≤ Real.log x₁ := le_trans (le_trans (le_max_right _ _) hMc) hx₁c
    have hlogy : Real.log (max y₀ 2) ≤ Real.log x₁ :=
      le_trans (le_trans (le_max_left _ _) hMc) hx₁c
    have hx₁pos : 0 < x₁ := by linarith
    have hy₁ : y₀ ≤ x₁ := by
      have h := (Real.le_log_iff_exp_le hx₁pos).mp hlogy
      rw [Real.exp_log (lt_max_of_lt_right (by norm_num))] at h
      exact le_trans (le_max_left _ _) h
    have hGy := hy x₁ hy₁
    have hxle : x ≤ Real.log x₁ ^ (1 / c) := by
      have h1 : (x ^ c) ^ (1 / c) ≤ Real.log x₁ ^ (1 / c) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hx₁c (one_div_pos.mpr hc).le
      have h2 : (x ^ c) ^ (1 / c) = x := by
        rw [← Real.rpow_mul hxpos.le, mul_one_div_cancel hc.ne', Real.rpow_one]
      linarith
    have hratio : |LandauWindow.G x₁| / x₁ ≤ 1 / x := by
      rw [div_le_iff₀ hx₁pos]
      calc |LandauWindow.G x₁| ≤ x₁ / Real.log x₁ ^ (1 / c) := hGy
        _ ≤ x₁ / x := div_le_div_of_nonneg_left hx₁pos.le hxpos hxle
        _ = 1 / x * x₁ := by ring
    have hsplit : x ^ (1 + (θ - 1 / 2)) = x ^ (θ - 1 / 2) * x := by
      rw [add_comm, Real.rpow_add hxpos, Real.rpow_one]
    have hsecond : x ^ (1 + (θ - 1 / 2)) * (|LandauWindow.G x₁| / x₁) ≤ x ^ θ := by
      have hpow0 : 0 ≤ x ^ (1 + (θ - 1 / 2)) := Real.rpow_nonneg hxpos.le _
      calc x ^ (1 + (θ - 1 / 2)) * (|LandauWindow.G x₁| / x₁)
          ≤ x ^ (1 + (θ - 1 / 2)) * (1 / x) := mul_le_mul_of_nonneg_left hratio hpow0
        _ = x ^ (θ - 1 / 2) := by
          rw [hsplit, mul_assoc, mul_one_div_cancel hxpos.ne', mul_one]
        _ ≤ x ^ θ := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hfirst : K * x ^ ((1 : ℝ) / 2 + (θ - 1 / 2)) ≤ |K| * x ^ θ := by
      have he : (1 : ℝ) / 2 + (θ - 1 / 2) = θ := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg hxpos.le _)
    linarith
  intro Y₀
  refine ⟨max Y₀ (max (max x₀ 1) ((max (Real.log (max y₀ 2)) 1) ^ (1 / c))),
    le_max_left _ _, ?_⟩
  intro y hy
  exact key y (le_trans (le_max_right _ _) hy.1)

/-- The transfer and the log saving give the target, with `δ = 1`. -/
theorem target_of_transfer (hT : StmtTransfer) (hL : StmtGLogSaving) : Stage3.Target := by
  intro θ hθ1 hθ2
  obtain ⟨C, hC⟩ := windowBound_of_transfer hθ1 hθ2 hT hL
  exact ⟨1, C, zero_lt_one, hC⟩

/-- The transfer and the log saving give the Riemann hypothesis. -/
theorem rh_of_transfer (hT : StmtTransfer) (hL : StmtGLogSaving) : RiemannHypothesis :=
  Stage3.rh_of_target (target_of_transfer hT hL)

/-- info: 'TargetTransfer.windowBound_of_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms windowBound_of_transfer

/-- info: 'TargetTransfer.target_of_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms target_of_transfer

/-- info: 'TargetTransfer.rh_of_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rh_of_transfer

end

end TargetTransfer
