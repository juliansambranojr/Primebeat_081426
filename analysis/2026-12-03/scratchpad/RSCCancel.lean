import Mathlib
import PrimeNumberTheoremAnd.ResidueCalcOnRectangles
import RSCRect

/-!
RSCCancel — stage S3b of `lean_stage3/design/rs_correction.md`.

On the top line `g = q0/psi − q0/(e4·w)`, `q0 w = w^{s−1}·e^{−N·e4·w}`. The `q0/(e4·w)` part is
integrated by parts (`top_ibp`); `∫_top q0` is moved to the ray by Cauchy (`top_q0`); the ray
gives `N^{−s}e^{−iπs/4}Γ(s)`, which cancels S2's `N^{1−s}/(s−1)` (`zeta_split`).
-/

namespace RSCCancel

open Complex Set Filter Topology MeasureTheory RSCMordell RSCZeta RSCRect
open scoped Real

noncomputable section

/-- `q0 w = w^{s−1}·e^{−N·e4·w}`. -/
def q0 (N : ℕ) (s w : ℂ) : ℂ := w ^ (s - 1) * exp (-((N : ℂ) * (e4 * w)))

theorem hasDerivAt_q0 (N : ℕ) (s : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt (q0 N s) ((s - 1) * q0 N s w / w - N * e4 * q0 N s w) w := by
  have hw0 : w ≠ 0 := slitPlane_ne_zero hw
  have h1 : HasDerivAt (fun w : ℂ => w ^ (s - 1)) ((s - 1) * w ^ (s - 1 - 1) * 1) w :=
    (hasDerivAt_id w).cpow_const hw
  have h0 : HasDerivAt (fun w : ℂ => -((N : ℂ) * (e4 * w))) (-((N : ℂ) * e4)) w := by
    have := ((hasDerivAt_id w).const_mul e4).const_mul (N : ℂ)
    simp only [id, mul_one] at this
    exact this.neg
  have h3 : HasDerivAt (fun w : ℂ => w ^ (s - 1) * exp (-((N : ℂ) * (e4 * w))))
      ((s - 1) * w ^ (s - 1 - 1) * 1 * exp (-((N : ℂ) * (e4 * w)))
        + w ^ (s - 1) * (exp (-((N : ℂ) * (e4 * w))) * -((N : ℂ) * e4))) w :=
    h1.mul h0.cexp
  have e : q0 N s = fun w => w ^ (s - 1) * exp (-((N : ℂ) * (e4 * w))) := rfl
  rw [e]
  convert h3 using 1
  rw [Complex.cpow_sub _ _ hw0, Complex.cpow_one]
  field_simp
  ring

theorem continuousAt_q0 (N : ℕ) (s : ℂ) {w : ℂ} (hw : w ∈ slitPlane) : ContinuousAt (q0 N s) w :=
  (hasDerivAt_q0 N s hw).continuousAt

theorem norm_q0_le (N : ℕ) {s w : ℂ} (hw : w ≠ 0) (him : 0 ≤ w.im) (ht : 0 ≤ s.im) :
    ‖q0 N s w‖ ≤ ‖w‖ ^ (s.re - 1) * Real.exp (-(N * (e4 * w).re)) := by
  unfold q0
  rw [norm_mul, Complex.norm_exp]
  have : (-((N : ℂ) * (e4 * w))).re = -(N * (e4 * w).re) := by simp
  rw [this]
  exact mul_le_mul_of_nonneg_right (norm_cpow_le_im hw him ht) (Real.exp_pos _).le

/-- On the top line, `‖q0‖ ≤ D·e^{−c·x}`, `c = N/√2`, `D = H^{σ−1}·e^{c·H}`. -/
theorem norm_q0_top (N : ℕ) {s : ℂ} (hs1 : s.re ≤ 1) (ht : 0 ≤ s.im) (x : ℝ) :
    ‖q0 N s ((x : ℂ) + (cH N : ℂ) * I)‖
      ≤ cH N ^ (s.re - 1) * Real.exp (N / Real.sqrt 2 * cH N) * Real.exp (-(N / Real.sqrt 2 * x)) := by
  have hp := sp_pos
  have hs2 := sqrt2_pos
  have hH0 : 0 < cH N := by unfold cH; positivity
  set w : ℂ := (x : ℂ) + (cH N : ℂ) * I with hw
  have hwim : w.im = cH N := by simp [hw]
  have hw0 : w ≠ 0 := by intro h; rw [h] at hwim; simp at hwim; linarith
  refine (norm_q0_le N hw0 (by rw [hwim]; exact hH0.le) ht).trans ?_
  rw [mul_assoc, ← Real.exp_add, hw, re_e4_top]
  apply mul_le_mul _ (le_of_eq _) (Real.exp_pos _).le (Real.rpow_nonneg hH0.le _)
  · exact Real.rpow_le_rpow_of_nonpos hH0
      (by have := Complex.im_le_norm ((x : ℂ) + (cH N : ℂ) * I); simpa using this) (by linarith)
  · congr 1; field_simp; ring

theorem continuous_q0_top (N : ℕ) (s : ℂ) : Continuous (fun x : ℝ => q0 N s ((x : ℂ) + (cH N : ℂ) * I)) := by
  have hp := sp_pos
  have hH0 : 0 < cH N := by unfold cH; positivity
  rw [continuous_iff_continuousAt]; intro x
  have hw : ((x : ℂ) + (cH N : ℂ) * I) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; exact hH0.ne'))
  exact (continuousAt_q0 N s hw).comp (f := fun x : ℝ => (x : ℂ) + (cH N : ℂ) * I) (by fun_prop)

theorem top_ne (N : ℕ) (x : ℝ) : e4 * ((x : ℂ) + (cH N : ℂ) * I) ≠ 0 := by
  have hp := sp_pos
  have hH0 : 0 < cH N := by unfold cH; positivity
  refine mul_ne_zero e4_ne (fun h => ?_)
  have := congrArg Complex.im h; simp at this; linarith

theorem integrableOn_q0_top (N : ℕ) (hN1 : 1 ≤ N) {s : ℂ} (hs1 : s.re ≤ 1) (ht : 0 ≤ s.im) :
    IntegrableOn (fun x : ℝ => q0 N s ((x : ℂ) + (cH N : ℂ) * I)) (Ioi 0) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc : 0 < (N : ℝ) / Real.sqrt 2 := div_pos hNpos sqrt2_pos
  have hb := (exp_neg_integrableOn_Ioi 0 hc).const_mul
    (cH N ^ (s.re - 1) * Real.exp (N / Real.sqrt 2 * cH N))
  refine Integrable.mono' hb (continuous_q0_top N s).aestronglyMeasurable ?_
  refine Eventually.of_forall (fun x => (norm_q0_top N hs1 ht x).trans (le_of_eq ?_))
  ring_nf

theorem integrableOn_q0_top_div (N : ℕ) (hN1 : 1 ≤ N) {s : ℂ} (hs1 : s.re ≤ 1) (ht : 0 ≤ s.im) :
    IntegrableOn (fun x : ℝ => q0 N s ((x : ℂ) + (cH N : ℂ) * I) / (e4 * ((x : ℂ) + (cH N : ℂ) * I)))
      (Ioi 0) := by
  have hp := sp_pos
  have hH0 : 0 < cH N := by unfold cH; positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc : 0 < (N : ℝ) / Real.sqrt 2 := div_pos hNpos sqrt2_pos
  have hb := (exp_neg_integrableOn_Ioi 0 hc).const_mul
    (cH N ^ (s.re - 1) * Real.exp (N / Real.sqrt 2 * cH N) / cH N)
  have hcont : Continuous (fun x : ℝ => q0 N s ((x : ℂ) + (cH N : ℂ) * I) / (e4 * ((x : ℂ) + (cH N : ℂ) * I))) :=
    (continuous_q0_top N s).div (by fun_prop) (top_ne N)
  refine Integrable.mono' hb hcont.aestronglyMeasurable ?_
  refine Eventually.of_forall (fun x => ?_)
  have hn : cH N ≤ ‖e4 * ((x : ℂ) + (cH N : ℂ) * I)‖ := by
    rw [norm_mul, norm_e4, one_mul]
    have := Complex.im_le_norm ((x : ℂ) + (cH N : ℂ) * I); simpa using this
  rw [norm_div]
  calc ‖q0 N s ((x : ℂ) + (cH N : ℂ) * I)‖ / ‖e4 * ((x : ℂ) + (cH N : ℂ) * I)‖
      ≤ (cH N ^ (s.re - 1) * Real.exp (N / Real.sqrt 2 * cH N) * Real.exp (-(N / Real.sqrt 2 * x))) / cH N :=
        div_le_div₀ (by positivity) (norm_q0_top N hs1 ht x) hH0 hn
    _ = _ := by ring_nf

theorem tendsto_q0_top (N : ℕ) (hN1 : 1 ≤ N) {s : ℂ} (hs1 : s.re ≤ 1) (ht : 0 ≤ s.im) :
    Tendsto (fun x : ℝ => q0 N s ((x : ℂ) + (cH N : ℂ) * I)) atTop (𝓝 0) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc : 0 < (N : ℝ) / Real.sqrt 2 := div_pos hNpos sqrt2_pos
  refine squeeze_zero_norm (norm_q0_top N hs1 ht) ?_
  have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul
    (cH N ^ (s.re - 1) * Real.exp (N / Real.sqrt 2 * cH N)))
  simpa using this

/-- **Integration by parts on the top line.** -/
theorem top_ibp (N : ℕ) (hN1 : 1 ≤ N) {s : ℂ} (hs1 : s.re ≤ 1) (ht : 0 ≤ s.im) (hs1' : s - 1 ≠ 0) :
    ∫ x in Ioi (0 : ℝ), q0 N s ((x : ℂ) + (cH N : ℂ) * I) / (e4 * ((x : ℂ) + (cH N : ℂ) * I))
      = (-(q0 N s (((0 : ℝ) : ℂ) + (cH N : ℂ) * I))
          + N * e4 * ∫ x in Ioi (0 : ℝ), q0 N s ((x : ℂ) + (cH N : ℂ) * I)) / (e4 * (s - 1)) := by
  have hp := sp_pos
  have hH0 : 0 < cH N := by unfold cH; positivity
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => q0 N s ((x : ℂ) + (cH N : ℂ) * I))
      ((s - 1) * e4 * (q0 N s ((x : ℂ) + (cH N : ℂ) * I) / (e4 * ((x : ℂ) + (cH N : ℂ) * I)))
        - N * e4 * q0 N s ((x : ℂ) + (cH N : ℂ) * I)) x := by
    intro x _
    have hw : ((x : ℂ) + (cH N : ℂ) * I) ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; exact hH0.ne'))
    have hh : HasDerivAt (fun x : ℝ => (x : ℂ) + (cH N : ℂ) * I) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp.add_const ((cH N : ℂ) * I)
    have h := (hasDerivAt_q0 N s hw).comp x hh
    rw [mul_one] at h
    have hw0 := slitPlane_ne_zero hw
    have hval : (s - 1) * e4 * (q0 N s ((x : ℂ) + (cH N : ℂ) * I) / (e4 * ((x : ℂ) + (cH N : ℂ) * I)))
        - N * e4 * q0 N s ((x : ℂ) + (cH N : ℂ) * I)
        = (s - 1) * q0 N s ((x : ℂ) + (cH N : ℂ) * I) / ((x : ℂ) + (cH N : ℂ) * I)
          - N * e4 * q0 N s ((x : ℂ) + (cH N : ℂ) * I) := by
      have := e4_ne
      field_simp
    rw [hval]
    exact h
  have hFint := integrableOn_q0_top_div N hN1 hs1 ht
  have hfint := integrableOn_q0_top N hN1 hs1 ht
  have hf'int := (hFint.const_mul ((s - 1) * e4)).sub (hfint.const_mul ((N : ℂ) * e4))
  have hcont := (continuous_q0_top N s).continuousWithinAt (s := Ici 0) (x := 0)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hf'int (tendsto_q0_top N hN1 hs1 ht)
  rw [integral_sub (hFint.const_mul _) (hfint.const_mul _), integral_const_mul,
    integral_const_mul] at h
  have he : e4 * (s - 1) ≠ 0 := mul_ne_zero e4_ne hs1'
  rw [eq_div_iff he]
  linear_combination h

#print axioms top_ibp

/-- **Cauchy for `q0`.** The top line of `q0` is the ray, less the left side. -/
theorem top_q0 (N : ℕ) (hN1 : 1 ≤ N) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1) (ht : 0 ≤ s.im) :
    ∫ x in Ioi (0 : ℝ), q0 N s ((x : ℂ) + (cH N : ℂ) * I)
      = RSMellin.lap s (((N : ℝ) : ℂ) * e4)
        - I • ∫ y in (0 : ℝ)..cH N, q0 N s (((0 : ℝ) : ℂ) + (y : ℂ) * I) := by
  have hp := sp_pos
  have hs2 := sqrt2_pos
  have hH0 : 0 < cH N := by unfold cH; positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set c := (N : ℝ) / Real.sqrt 2 with hc
  have hcpos : 0 < c := div_pos hNpos hs2
  have hk : ∀ x : ℝ, q0 N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I) = RSMellin.kern s (((N : ℝ) : ℂ) * e4) x := by
    intro x
    simp only [ofReal_zero, zero_mul, add_zero]
    unfold q0 RSMellin.kern
    congr 2; push_cast; ring
  have hre : 0 < (((N : ℝ) : ℂ) * e4).re := by
    rw [Complex.re_ofReal_mul, e4_re]; positivity
  have hBint : IntegrableOn (fun x : ℝ => q0 N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) (Ioi 0) :=
    (RSMellin.integrableOn_kern hs0 hre).congr_fun (fun x _ => (hk x).symm) measurableSet_Ioi
  have hdiff : DifferentiableOn ℂ (q0 N s) {w : ℂ | 0 < w.re} := fun w hw =>
    (hasDerivAt_q0 N s (Or.inl hw)).differentiableAt.differentiableWithinAt
  -- Stage 1: the left side to `Re w = 0`, for fixed `R`.
  have stage1 : ∀ R : ℝ, 0 < R →
      (∫ x in (0 : ℝ)..R, q0 N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I))
        - (∫ x in (0 : ℝ)..R, q0 N s ((x : ℂ) + (cH N : ℂ) * I))
        + VIntegral (q0 N s) R 0 (cH N)
        - I • ∫ y in (0 : ℝ)..cH N, q0 N s (((0 : ℝ) : ℂ) + (y : ℂ) * I) = 0 := by
    intro R hRpos
    have hval : ∀ ε, 0 < ε → ε < R →
        (∫ x in ε..R, q0 N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I))
          - (∫ x in ε..R, q0 N s ((x : ℂ) + (cH N : ℂ) * I))
          + VIntegral (q0 N s) R 0 (cH N) - I • ∫ y in (0 : ℝ)..cH N, q0 N s ((ε : ℂ) + (y : ℂ) * I) = 0 := by
      intro ε hε hεR
      have h0 : RectangleIntegral (q0 N s) ((ε : ℂ) + ((0 : ℝ) : ℂ) * I) ((R : ℂ) + (cH N : ℂ) * I) = 0 := by
        apply HolomorphicOn.vanishesOnRectangle hdiff
        intro w hw
        rw [mem_Rect (by simpa using hεR.le) (by simpa using hH0.le)] at hw
        simp only [re_mk, im_mk] at hw
        show 0 < w.re
        linarith [hw.1]
      rw [← h0]
      simp only [RectangleIntegral, HIntegral, VIntegral, re_mk, im_mk]
    have hlimB : Tendsto (fun ε => ∫ x in ε..R, q0 N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) (𝓝[>] 0)
        (𝓝 (∫ x in (0 : ℝ)..R, q0 N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I))) := by
      have hint : IntegrableOn (fun x : ℝ => q0 N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) (uIcc 0 R) := by
        rw [uIcc_of_le hRpos.le, integrableOn_Icc_iff_integrableOn_Ioc]
        exact hBint.mono_set Ioc_subset_Ioi_self
      have hc' := intervalIntegral.continuousOn_primitive_interval_left hint
      rw [uIcc_of_le hRpos.le] at hc'
      have h0 := (hc' 0 ⟨le_rfl, hRpos.le⟩).mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := R))
      rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hRpos] at h0
      exact h0
    have hlimT : Tendsto (fun ε => ∫ x in ε..R, q0 N s ((x : ℂ) + (cH N : ℂ) * I)) (𝓝[>] 0)
        (𝓝 (∫ x in (0 : ℝ)..R, q0 N s ((x : ℂ) + (cH N : ℂ) * I))) := by
      have hint : IntegrableOn (fun x : ℝ => q0 N s ((x : ℂ) + (cH N : ℂ) * I)) (uIcc 0 R) :=
        (continuous_q0_top N s).continuousOn.integrableOn_compact isCompact_uIcc
      have hc' := intervalIntegral.continuousOn_primitive_interval_left hint
      rw [uIcc_of_le hRpos.le] at hc'
      have h0 := (hc' 0 ⟨le_rfl, hRpos.le⟩).mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := R))
      rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hRpos] at h0
      exact h0
    have hlimL : Tendsto (fun ε : ℝ => ∫ y in (0 : ℝ)..cH N, q0 N s ((ε : ℂ) + (y : ℂ) * I)) (𝓝[>] 0)
        (𝓝 (∫ y in (0 : ℝ)..cH N, q0 N s (((0 : ℝ) : ℂ) + (y : ℂ) * I))) := by
      have hσ : -1 < s.re - 1 := by linarith
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun y => Real.exp (c * cH N) * y ^ (s.re - 1))
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε : 0 < ε := hε
        apply Continuous.aestronglyMeasurable
        rw [continuous_iff_continuousAt]; intro y
        have hw : ((ε : ℂ) + (y : ℂ) * I) ∈ slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hε))
        exact (continuousAt_q0 N s hw).comp (f := fun y : ℝ => (ε : ℂ) + (y : ℂ) * I) (by fun_prop)
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε : 0 < ε := hε
        refine Eventually.of_forall (fun y hy => ?_)
        rw [uIoc_of_le hH0.le] at hy
        set w : ℂ := (ε : ℂ) + (y : ℂ) * I with hw
        have hwre : w.re = ε := by simp [hw]
        have hwim : w.im = y := by simp [hw]
        have hw0 : w ≠ 0 := by intro h; rw [h] at hwre; simp at hwre; linarith
        refine (norm_q0_le N hw0 (by rw [hwim]; exact hy.1.le) ht).trans ?_
        have h1 : ‖w‖ ^ (s.re - 1) ≤ y ^ (s.re - 1) :=
          Real.rpow_le_rpow_of_nonpos hy.1 (by rw [← hwim]; exact Complex.im_le_norm w) (by linarith)
        have h2 : Real.exp (-(N * (e4 * w).re)) ≤ Real.exp (c * cH N) := by
          apply Real.exp_le_exp.mpr
          rw [re_e4_mul, hwre, hwim, hc]
          have : (N : ℝ) / Real.sqrt 2 * y ≤ N / Real.sqrt 2 * cH N :=
            mul_le_mul_of_nonneg_left hy.2 (div_pos hNpos hs2).le
          have e : -((N : ℝ) * ((ε - y) / Real.sqrt 2)) = N / Real.sqrt 2 * y - N / Real.sqrt 2 * ε := by ring
          rw [e]
          have : 0 ≤ (N : ℝ) / Real.sqrt 2 * ε := by positivity
          linarith
        calc ‖w‖ ^ (s.re - 1) * Real.exp (-(N * (e4 * w).re)) ≤ y ^ (s.re - 1) * Real.exp (c * cH N) :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg hy.1.le _)
          _ = _ := mul_comm _ _
      · exact (intervalIntegral.intervalIntegrable_rpow' hσ).const_mul _
      · refine Eventually.of_forall (fun y hy => ?_)
        rw [uIoc_of_le hH0.le] at hy
        have hw : (((0 : ℝ) : ℂ) + (y : ℂ) * I) ∈ slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; exact hy.1.ne'))
        have hT : Tendsto (fun ε : ℝ => ((ε : ℂ) + (y : ℂ) * I)) (𝓝[>] 0)
            (𝓝 (((0 : ℝ) : ℂ) + (y : ℂ) * I)) :=
          (((continuous_ofReal.add continuous_const).tendsto 0)).mono_left nhdsWithin_le_nhds
        exact (continuousAt_q0 N s hw).tendsto.comp hT
    have hlim := ((hlimB.sub hlimT).add_const (VIntegral (q0 N s) R 0 (cH N))).sub (hlimL.const_smul I)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∫ x in ε..R, q0 N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I))
          - (∫ x in ε..R, q0 N s ((x : ℂ) + (cH N : ℂ) * I))
          + VIntegral (q0 N s) R 0 (cH N) - I • ∫ y in (0 : ℝ)..cH N, q0 N s ((ε : ℂ) + (y : ℂ) * I) = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hRpos] with ε hε using hval ε hε.1 hε.2
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (EventuallyEq.symm hev))
  -- Stage 2: the right side to infinity.
  have hB := intervalIntegral_tendsto_integral_Ioi 0 hBint tendsto_id
  have hT := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_q0_top N hN1 hs1 ht) tendsto_id
  have hV : Tendsto (fun R : ℝ => VIntegral (q0 N s) R 0 (cH N)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun R : ℝ => c * R + -(c * cH N)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hcpos)
    have hb : Tendsto (fun R : ℝ => Real.exp (-(c * R + -(c * cH N))) * cH N) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).mul_const (cH N)
      simpa using this
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    unfold VIntegral
    rw [norm_smul, Complex.norm_I, one_mul]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := cH N)
      (f := fun y : ℝ => q0 N s ((R : ℂ) + (y : ℂ) * I)) (C := Real.exp (-(c * R + -(c * cH N))))
      (fun y hy => by
        rw [uIoc_of_le hH0.le] at hy
        set w : ℂ := (R : ℂ) + (y : ℂ) * I with hw
        have hwre : w.re = R := by simp [hw]
        have hwim : w.im = y := by simp [hw]
        have hw1 : 1 ≤ ‖w‖ := le_trans hR (by rw [← hwre]; exact Complex.re_le_norm w)
        have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; linarith
        refine (norm_q0_le N hw0 (by rw [hwim]; exact hy.1.le) ht).trans ?_
        have h1 : ‖w‖ ^ (s.re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw1 (by linarith)
        have h2 : Real.exp (-(N * (e4 * w).re)) ≤ Real.exp (-(c * R + -(c * cH N))) := by
          apply Real.exp_le_exp.mpr
          rw [re_e4_mul, hwre, hwim, hc]
          have : (N : ℝ) / Real.sqrt 2 * y ≤ N / Real.sqrt 2 * cH N :=
            mul_le_mul_of_nonneg_left hy.2 (div_pos hNpos hs2).le
          have e : -((N : ℝ) * ((R - y) / Real.sqrt 2)) = N / Real.sqrt 2 * y - N / Real.sqrt 2 * R := by ring
          rw [e]; linarith
        calc ‖w‖ ^ (s.re - 1) * Real.exp (-(N * (e4 * w).re)) ≤ 1 * Real.exp (-(c * R + -(c * cH N))) :=
              mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
          _ = _ := one_mul _)
    rw [sub_zero, abs_of_pos hH0] at this
    exact this
  have hlim := ((hB.sub hT).add hV).sub_const
    (I • ∫ y in (0 : ℝ)..cH N, q0 N s (((0 : ℝ) : ℂ) + (y : ℂ) * I))
  have hev : ∀ᶠ R in atTop,
      (∫ x in (0 : ℝ)..R, q0 N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I))
        - (∫ x in (0 : ℝ)..R, q0 N s ((x : ℂ) + (cH N : ℂ) * I))
        + VIntegral (q0 N s) R 0 (cH N)
        - I • ∫ y in (0 : ℝ)..cH N, q0 N s (((0 : ℝ) : ℂ) + (y : ℂ) * I) = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR using stage1 R hR
  have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (EventuallyEq.symm hev))
  have hlap : ∫ x in Ioi (0 : ℝ), q0 N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I) = RSMellin.lap s (((N : ℝ) : ℂ) * e4) := by
    unfold RSMellin.lap
    exact setIntegral_congr_fun measurableSet_Ioi (fun x _ => hk x)
  rw [hlap, add_zero] at heq
  linear_combination -heq

#print axioms top_q0

/-- `g = q0/psi − q0/(e4·w)` where `psi ≠ 0`. -/
theorem g_split (N : ℕ) (s : ℂ) {w : ℂ} (hw : w ≠ 0) (hψ : psi w ≠ 0) :
    g N s w = q0 N s w / psi w - q0 N s w / (e4 * w) := by
  rw [g_eq N s hw hψ]
  unfold hN q0
  have : exp (e4 * w) - 1 = psi w := rfl
  rw [this]
  ring

/-- **S3b.** `Γ(s)(ζ(s) − Σ_{n≤N} n^{−s})` with `N^{1−s}/(s−1)` cancelled: the Bose part on the top line,
the left sides, the residues, and the boundary term `q0(iH)`. -/
theorem zeta_split (N : ℕ) (hN1 : 1 ≤ N) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1) (ht : 0 < s.im) :
    Gamma s * (riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))
      = exp (((π / 4 : ℝ) : ℂ) * I * s) *
        ((∫ x in Ioi (0 : ℝ), q0 N s ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I))
          + I • (∫ y in (0 : ℝ)..cH N, g N s (((0 : ℝ) : ℂ) + (y : ℂ) * I))
          + 2 * π * I * ∑ m ∈ Finset.Icc 1 N, (wp m) ^ (s - 1) / e4
          + (q0 N s (((0 : ℝ) : ℂ) + (cH N : ℂ) * I)
              + N * e4 * (I • ∫ y in (0 : ℝ)..cH N, q0 N s (((0 : ℝ) : ℂ) + (y : ℂ) * I)))
            / (e4 * (s - 1))) := by
  have hp := sp_pos
  have hH0 : 0 < cH N := by unfold cH; positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hs1' : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 := mellin_identity N hN1 hs0 ht
  have h3 := ray_split N hN1 hs0 hs1 ht.le
  -- the top line of `g`, split
  have hne : ∀ x : ℝ, ((x : ℂ) + (cH N : ℂ) * I) ≠ 0 := fun x h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hψ : ∀ x : ℝ, psi ((x : ℂ) + (cH N : ℂ) * I) ≠ 0 := fun x => psi_ne_of_im_eq (k := N) (by simp)
  have hD := integrableOn_q0_top_div N hN1 hs1 ht.le
  have hG := integrableOn_top N hN1 hs1 ht.le
  have hQ : IntegrableOn (fun x : ℝ => q0 N s ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I))
      (Ioi 0) := by
    refine (hG.add hD).congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    rw [g_split N s (hne x) (hψ x)]; ring
  have hsplit : ∫ x in Ioi (0 : ℝ), g N s ((x : ℂ) + (cH N : ℂ) * I)
      = (∫ x in Ioi (0 : ℝ), q0 N s ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I))
        - ∫ x in Ioi (0 : ℝ), q0 N s ((x : ℂ) + (cH N : ℂ) * I) / (e4 * ((x : ℂ) + (cH N : ℂ) * I)) := by
    rw [← integral_sub hQ hD]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x _ => g_split N s (hne x) (hψ x))
  rw [hsplit, top_ibp N hN1 hs1 ht.le hs1', top_q0 N hN1 hs0 hs1 ht.le] at h3
  rw [h3] at h2
  -- the cancellation
  have hlap := lap_n s hs0 hNpos
  have hN0 : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hNs : ((N : ℝ) : ℂ) ^ (1 - s) = (N : ℂ) * ((N : ℝ) : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hN0, Complex.cpow_one]; push_cast; ring
  have hE : exp (((π / 4 : ℝ) : ℂ) * I * s) * exp (-(((π / 4 : ℝ) : ℂ) * I * s)) = 1 := by
    rw [← Complex.exp_add]; simp
  have key : exp (((π / 4 : ℝ) : ℂ) * I * s) * ((N : ℂ) * e4 * RSMellin.lap s (((N : ℝ) : ℂ) * e4))
      / (e4 * (s - 1)) = ((N : ℝ) : ℂ) ^ (1 - s) * Gamma s / (s - 1) := by
    rw [hlap, hNs]
    have he := e4_ne
    calc exp (((π / 4 : ℝ) : ℂ) * I * s)
          * ((N : ℂ) * e4 * (((N : ℝ) : ℂ) ^ (-s) * exp (-(((π / 4 : ℝ) : ℂ) * I * s)) * Gamma s))
          / (e4 * (s - 1))
        = (exp (((π / 4 : ℝ) : ℂ) * I * s) * exp (-(((π / 4 : ℝ) : ℂ) * I * s)))
          * ((N : ℂ) * ((N : ℝ) : ℂ) ^ (-s) * Gamma s) * e4 / (e4 * (s - 1)) := by ring
      _ = (N : ℂ) * ((N : ℝ) : ℂ) ^ (-s) * Gamma s / (s - 1) := by
        rw [hE, one_mul]; field_simp
  linear_combination (-1 : ℂ) * h2 - key

#print axioms zeta_split

end

end RSCCancel
