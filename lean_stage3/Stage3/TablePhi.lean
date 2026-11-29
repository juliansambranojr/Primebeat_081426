/-
TablePhi — Φ, and ζ ≠ 0 wherever H's Mellin integral converges.
Block B7.2.10 of `lean_stage3/design/table_side.md`, design slug
`table_side.md#b7210`. 2026-11-28.

Steps 2–4 of the re-pricing. If `H·y^(−σ−1)` is integrable on `(X, ∞)` for every
σ > σ₀ ≥ θ, then `exp Φ = (s − 1)ζ(s)` on `re s > σ₀`, so ζ has no zero there except at
s = 1. `Z` is `(s − 1)ζ(s)` with the value 1 filled in at s = 1, `Slice3.zetaE`
(`Stage3/LineBound.lean`) copied with its two proofs. `Phi C θ X s = s·M(s) − R(s) + Eent(s)`.
On `re s > 1`: `Phi = L(lz,s) − J(s) + Eent(s) = L(lz,s) + log(s − 1)` (`mellin_H`, `J_eq`),
so `exp Phi = ζ(s)·(s − 1) = Z s`; the identity theorem carries it to `re s > σ₀`.

  Z                           Function.update (s ↦ (s − 1)·ζ s) 1 1
  Phi C θ X s                 s·M C θ X s − R C θ X s + Eent s
  Z_eq                        s ≠ 1 ⊢ Z s = (s − 1)·ζ s
  Z_differentiable            (none) ⊢ Differentiable ℂ Z
  H_aesm                      F5 1 ≤ X ⊢ AEStronglyMeasurable (H C θ) (volume.restrict (Ioi X))
  H_aesm_ofReal               F5 1 ≤ X ⊢ AEStronglyMeasurable (y ↦ (H C θ y : ℂ)) (volume.restrict (Ioi X))
  M_eq_Mk                     (none) ⊢ M C θ X s = Mk (H C θ) X 0 s
  R_differentiableOn          F1 2 ≤ X ⊢ DifferentiableOn ℂ (R C θ X) {s | θ < s.re}
  Eent_differentiable         (none) ⊢ Differentiable ℂ Eent
  exp_Phi                     F1 2 ≤ X, F2 θ < 1, 1 < s.re ⊢ exp (Phi C θ X s) = Z s
  Phi_differentiableOn        F1 2 ≤ X, F3 θ ≤ σ₀,
                                F4 ∀ σ, σ₀ < σ → IntegrableOn (y ↦ H C θ y · y^(−σ−1)) (Ioi X) ⊢
                                DifferentiableOn ℂ (Phi C θ X) {s | σ₀ < s.re}
  exp_Phi_of_integrable       F1, F2, F3, F4, σ₀ < s.re ⊢ exp (Phi C θ X s) = Z s
  zeta_ne_zero_of_integrable  F1, F2, F3, F4, σ₀ < s.re, s ≠ 1 ⊢ ζ s ≠ 0

The sizes. None compared; identities and the identity theorem. No factor is lost. By hand,
s = 2: `log(s − 1) = 0`, so `exp L(lz, 2) = ζ(2) = π²/6`.

What the next slice needs: B7.2.11 supplies F4 for every σ > θ (the sign and the
extension, steps 5–7), and reads `zeta_ne_zero_of_integrable` as `StmtLandauPi`'s
conclusion.

Pinned: Z_differentiable, exp_Phi, exp_Phi_of_integrable, zeta_ne_zero_of_integrable.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.TableHMellin
import Stage3.TableMellinHolo
import Stage3.TableLogZeta
import Stage3.TableFinMellin

namespace TablePhi

open Complex MeasureTheory Set Filter Topology

noncomputable section

/-- `(s − 1)·ζ(s)`, with the removable singularity at `s = 1` filled in with its residue `1`. -/
def Z : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

/-- `Φ = s·M − R + Eent`. -/
def Phi (C θ X : ℝ) (s : ℂ) : ℂ :=
  s * TableHMellin.M C θ X s - TableHMellin.R C θ X s + TableLiMellin.Eent s

/-- Away from `s = 1`, `Z s = (s − 1)·ζ s`. -/
theorem Z_eq {s : ℂ} (hs : s ≠ 1) : Z s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _

/-- `Z` is complex differentiable at every `s ≠ 1`. -/
theorem Z_differentiableAt_of_ne {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ Z s := by
  have heq : Z =ᶠ[nhds s] (fun u : ℂ => (u - 1) * riemannZeta u) := by
    filter_upwards [isOpen_ne.mem_nhds hs] with u hu
    exact Z_eq hu
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  exact ((differentiableAt_id).sub_const 1).mul (differentiableAt_riemannZeta hs)

/-- `Z` is complex differentiable everywhere, including at `s = 1`. -/
theorem Z_differentiable : Differentiable ℂ Z := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact Z_differentiableAt_of_ne hs
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact Z_differentiableAt_of_ne hu
    · simpa only [Z, continuousAt_update_same] using riemannZeta_residue_one

/-- `H` is a.e. strongly measurable on `(X, ∞)` for `X ≥ 1`. -/
theorem H_aesm {C θ X : ℝ} (hX : 1 ≤ X) :
    AEStronglyMeasurable (TableHMellin.H C θ) (volume.restrict (Set.Ioi X)) := by
  have hLi : AEStronglyMeasurable Stage3.Li (volume.restrict (Set.Ioi X)) := by
    have hc : ContinuousOn Stage3.Li (Set.Ioi X) := fun y hy =>
      (Stage3.hasDerivAt_Li (by have : X < y := hy; linarith)).continuousAt.continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioi
  show AEStronglyMeasurable (fun y => TablePiR.PiR y - Stage3.Li y + C * y ^ θ) _
  exact (TableHMellin.PiR_measurable.aestronglyMeasurable.sub hLi).add
    ((measurable_id.pow_const θ).aestronglyMeasurable.const_mul C)

/-- The complex cast of `H` is a.e. strongly measurable on `(X, ∞)` for `X ≥ 1`. -/
theorem H_aesm_ofReal {C θ X : ℝ} (hX : 1 ≤ X) :
    AEStronglyMeasurable (fun y => (TableHMellin.H C θ y : ℂ)) (volume.restrict (Set.Ioi X)) :=
  Complex.continuous_ofReal.comp_aestronglyMeasurable (H_aesm hX)

/-- `M` is B7.2.8's `Mk` at `k = 0`. -/
theorem M_eq_Mk (C θ X : ℝ) (s : ℂ) :
    TableHMellin.M C θ X s = TableMellinHolo.Mk (TableHMellin.H C θ) X 0 s := by
  simp only [TableHMellin.M, TableMellinHolo.Mk, pow_zero, mul_one]

/-- `R` is holomorphic on `re s > θ` for `X ≥ 2`. -/
theorem R_differentiableOn {C θ X : ℝ} (hX : 2 ≤ X) :
    DifferentiableOn ℂ (TableHMellin.R C θ X) {s : ℂ | θ < s.re} := by
  have hX0 : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  -- P₀ X: a finite-range Mellin integral at z = s + 1
  have hP : Differentiable ℂ (TableHMellin.P₀ X) := by
    have hF := TableFinMellin.finMellin_differentiable one_pos
      ((Complex.measurable_ofReal.comp TableHMellin.PiR_measurable).aestronglyMeasurable)
      (B := X + 1) (f := fun y => (TablePiR.PiR y : ℂ)) (b := X) (by
        intro y hy
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (TableHMellin.PiR_nonneg y)]
        linarith [TableHMellin.PiR_le (show (0:ℝ) ≤ y by linarith [hy.1]), hy.2])
    exact hF.comp (differentiable_id.add_const 1)
  -- J₀ X: a finite-range Mellin integral at z = s
  have hJ : Differentiable ℂ (TableHMellin.J₀ X) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact TableFinMellin.finMellin_differentiable (by norm_num : (0:ℝ) < 2)
      ((Complex.measurable_ofReal.comp Real.measurable_log).inv.aestronglyMeasurable)
      (B := (Real.log 2)⁻¹) (f := fun y => ((Real.log y)⁻¹ : ℂ)) (b := X) (by
        intro y hy
        have hy2 : (2:ℝ) < y := hy.1
        have hly : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy2.le
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < Real.log y)]
        exact inv_anti₀ hl2 hly)
  intro s hs
  have hs' : θ < s.re := hs
  have hsθ : s - (θ : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl hX0)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ ((θ : ℂ) - z)) s :=
    ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hX0)
  have hR : DifferentiableAt ℂ (fun z : ℂ => -z * TableHMellin.P₀ X z
      - (Stage3.Li X : ℂ) * (X : ℂ) ^ (-z) + TableHMellin.J₀ X z
      + z * C * (X : ℂ) ^ ((θ : ℂ) - z) / (z - θ)) s :=
    (((differentiableAt_id.neg.mul (hP s)).sub ((differentiableAt_const _).mul h1)).add
      (hJ s)).add
      (((differentiableAt_id.mul (differentiableAt_const _)).mul h2).div
        (differentiableAt_id.sub (differentiableAt_const _)) hsθ)
  exact hR.differentiableWithinAt

/-- `Eent` is entire. -/
theorem Eent_differentiable : Differentiable ℂ TableLiMellin.Eent := by
  show Differentiable ℂ (fun s => TableLiMellin.Eprim s
    + (TableLiMellin.J 2 - TableLiMellin.Eprim 2))
  exact fun s => ((TableLiMellin.hasDerivAt_Eprim s).differentiableAt).add_const _

/-- `exp Φ = Z` on `re s > 1`, for `X ≥ 2`, `θ < 1`. -/
theorem exp_Phi {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (Phi C θ X s) = Z s := by
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs
    exact lt_irrefl _ hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hPhi : Phi C θ X s
      = LSeries (fun n => (TablePiR.lz n : ℂ)) s + Complex.log (s - 1) := by
    unfold Phi
    rw [TableHMellin.mellin_H hX hθ hs, TableLiMellin.J_eq hs]
    ring
  rw [hPhi, Complex.exp_add, TableLogZeta.exp_LSeries_lz hs, Complex.exp_log hs1', Z_eq hs1,
    mul_comm]

/-- `Φ` is holomorphic on `re s > σ₀` when H's Mellin integral converges at every σ > σ₀. -/
theorem Phi_differentiableOn {C θ X σ₀ : ℝ} (hX : 2 ≤ X) (hσ₀ : θ ≤ σ₀)
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X)) :
    DifferentiableOn ℂ (Phi C θ X) {s : ℂ | σ₀ < s.re} := by
  have hX1 : (1 : ℝ) ≤ X := by linarith
  intro s hs
  have hs' : σ₀ < s.re := hs
  set σ' : ℝ := (σ₀ + s.re) / 2 with hσ'
  have hσ'1 : σ₀ < σ' := by rw [hσ']; linarith
  have hσ'2 : σ' < s.re := by rw [hσ']; linarith
  have hMfun : TableHMellin.M C θ X = TableMellinHolo.Mk (TableHMellin.H C θ) X 0 :=
    funext (M_eq_Mk C θ X)
  have hMon := TableMellinHolo.Mk_differentiableOn hX1 (H_aesm_ofReal (C := C) (θ := θ) hX1)
    (hint σ' hσ'1)
  have hU' : IsOpen {z : ℂ | σ' < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hM : DifferentiableAt ℂ (TableHMellin.M C θ X) s := by
    rw [hMfun]
    exact hMon.differentiableAt (hU'.mem_nhds hσ'2)
  have hUθ : IsOpen {z : ℂ | θ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hR : DifferentiableAt ℂ (TableHMellin.R C θ X) s :=
    (R_differentiableOn hX).differentiableAt (hUθ.mem_nhds (show θ < s.re by linarith))
  have hP : DifferentiableAt ℂ (fun z => z * TableHMellin.M C θ X z - TableHMellin.R C θ X z
      + TableLiMellin.Eent z) s :=
    ((differentiableAt_id.mul hM).sub hR).add (Eent_differentiable s)
  exact hP.differentiableWithinAt

/-- `exp Φ = Z` on `re s > σ₀`, by the identity theorem, when H's Mellin integral converges at
every σ > σ₀ ≥ θ. -/
theorem exp_Phi_of_integrable {C θ X σ₀ : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hσ₀ : θ ≤ σ₀)
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X))
    {s : ℂ} (hs : σ₀ < s.re) :
    Complex.exp (Phi C θ X s) = Z s := by
  have hU : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU' : IsPreconnected {z : ℂ | σ₀ < z.re} := (convex_halfSpace_re_gt σ₀).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun z => Complex.exp (Phi C θ X z)) {z : ℂ | σ₀ < z.re} :=
    (Phi_differentiableOn hX hσ₀ hint).cexp.analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ Z {z : ℂ | σ₀ < z.re} :=
    Z_differentiable.differentiableOn.analyticOnNhd hU
  set z₀ : ℂ := ((|σ₀| + 2 : ℝ) : ℂ) with hz₀
  have hz₀re : z₀.re = |σ₀| + 2 := by rw [hz₀, Complex.ofReal_re]
  have h₀ : z₀ ∈ {z : ℂ | σ₀ < z.re} := by
    show σ₀ < z₀.re
    rw [hz₀re]
    linarith [le_abs_self σ₀]
  have h1 : (1 : ℝ) < z₀.re := by
    rw [hz₀re]
    linarith [abs_nonneg σ₀]
  have hfg : (fun z => Complex.exp (Phi C θ X z)) =ᶠ[𝓝 z₀] Z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1] with z hz
    exact exp_Phi hX hθ hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hU' h₀ hfg hs

/-- ζ has no zero on `re s > σ₀` but at `s = 1`, when H's Mellin integral converges at every
σ > σ₀ ≥ θ. -/
theorem zeta_ne_zero_of_integrable {C θ X σ₀ : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hσ₀ : θ ≤ σ₀)
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X))
    {s : ℂ} (hs : σ₀ < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  have hZ : Z s ≠ 0 := by
    rw [← exp_Phi_of_integrable hX hθ hσ₀ hint hs]
    exact Complex.exp_ne_zero _
  rw [Z_eq hs1] at hZ
  exact right_ne_zero_of_mul hZ

/-- info: 'TablePhi.Z_differentiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Z_differentiable

/-- info: 'TablePhi.exp_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exp_Phi

/-- info: 'TablePhi.exp_Phi_of_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exp_Phi_of_integrable

/-- info: 'TablePhi.zeta_ne_zero_of_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeta_ne_zero_of_integrable

end

end TablePhi
