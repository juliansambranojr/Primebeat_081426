import Mathlib
import PrimeNumberTheoremAnd.ResidueCalcOnRectangles
import RSCLine
import RSCZeta

/-!
RSCRect — stage S3 of `lean_stage3/design/rs_correction.md`.

In the variable `w` of the ray (`x = e4·w`), the integrand `w^{s−1}·h(e4·w)` is `phi/psi` with
`psi w = e^{e4·w} − 1`. Its poles in the half-strip `Re w > 0`, `0 ≤ Im w ≤ cH N` are
`wp m = √2·πm(1+i)`, `m = 1..N`, with residue `(wp m)^{s−1}/e4`.

* `rect_stack`: the integral round `[ε, R] × [0, cH k]` is `2πi·Σ_{m≤k} (wp m)^{s−1}/e4`.
-/

namespace RSCRect

open Complex Set Filter Topology MeasureTheory RSCMordell RSCZeta
open scoped Real

noncomputable section

/-- The denominator `e^{e4·w} − 1`. -/
def psi (w : ℂ) : ℂ := exp (e4 * w) - 1

/-- The numerator: `w^{s−1}·e^{−N·e4·w}·(1 − psi w/(e4·w))`. -/
def phi (N : ℕ) (s w : ℂ) : ℂ := w ^ (s - 1) * exp (-((N : ℂ) * (e4 * w))) * (1 - psi w / (e4 * w))

/-- The integrand of the ray, as a quotient. -/
def g (N : ℕ) (s : ℂ) : ℂ → ℂ := fun w => phi N s w / psi w

/-- The heights between the poles, `√2·π(k + 1/2)`. -/
def cH (k : ℕ) : ℝ := Real.sqrt 2 * π * (k + 1 / 2)

/-- The step between poles, `√2·π(1 + i)`. -/
def stp : ℂ := ((Real.sqrt 2 * π : ℝ) : ℂ) * (1 + I)

/-- The `m`-th pole, `√2·πm(1 + i)`. -/
def wp (m : ℕ) : ℂ := (m : ℂ) * stp

theorem sp_pos : 0 < Real.sqrt 2 * π := mul_pos sqrt2_pos Real.pi_pos

theorem wp_re (m : ℕ) : (wp m).re = Real.sqrt 2 * π * m := by
  unfold wp stp; simp [Complex.mul_re]; ring

theorem wp_im (m : ℕ) : (wp m).im = Real.sqrt 2 * π * m := by
  unfold wp stp; simp [Complex.mul_im]; ring

theorem cH_mono {j k : ℕ} (h : j ≤ k) : cH j ≤ cH k := by
  unfold cH
  have : (j : ℝ) ≤ k := by exact_mod_cast h
  have := sp_pos
  nlinarith

/-- The zeros of `psi`: `w = n·√2·π(1 + i)`. -/
theorem psi_eq_zero {w : ℂ} (h : psi w = 0) : ∃ n : ℤ, w = (n : ℂ) * stp := by
  unfold psi at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
  refine ⟨n, mul_left_cancel₀ e4_ne ?_⟩
  rw [hn, stp, mul_left_comm e4 (n : ℂ), e4_mul_shift]

theorem psi_eq_zero' {w : ℂ} (h : psi w = 0) :
    ∃ n : ℤ, w.re = Real.sqrt 2 * π * n ∧ w.im = Real.sqrt 2 * π * n := by
  obtain ⟨n, rfl⟩ := psi_eq_zero h
  refine ⟨n, ?_, ?_⟩ <;> simp [stp, Complex.mul_re, Complex.mul_im] <;> try ring

theorem psi_wp (m : ℕ) : psi (wp m) = 0 := by
  unfold psi wp
  rw [mul_left_comm, stp, e4_mul_shift, Complex.exp_nat_mul_two_pi_mul_I, sub_self]

theorem hasDerivAt_psi (w : ℂ) : HasDerivAt psi (e4 * exp (e4 * w)) w := by
  have h := (((hasDerivAt_id w).const_mul e4).cexp).sub_const 1
  simp only [id, mul_one] at h
  rw [mul_comm e4]
  exact h

theorem deriv_psi_wp (m : ℕ) : deriv psi (wp m) = e4 := by
  rw [(hasDerivAt_psi _).deriv]
  have : exp (e4 * wp m) = 1 := by
    have := psi_wp m; unfold psi at this; exact sub_eq_zero.mp this
  rw [this, mul_one]

theorem phi_wp (N m : ℕ) (s : ℂ) : phi N s (wp m) = (wp m) ^ (s - 1) := by
  unfold phi
  rw [psi_wp, zero_div, sub_zero, mul_one]
  have : exp (-((N : ℂ) * (e4 * wp m))) = 1 := by
    unfold wp
    rw [mul_left_comm e4, stp, e4_mul_shift, ← mul_assoc, Complex.exp_neg]
    have : ((N : ℂ) * m) = ((N * m : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
  rw [this, mul_one]

theorem e4w_ne {w : ℂ} (hw : 0 < w.re) : e4 * w ≠ 0 :=
  mul_ne_zero e4_ne (fun h => by rw [h] at hw; simp at hw)

theorem differentiableAt_phi (N : ℕ) (s : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    DifferentiableAt ℂ (phi N s) w := by
  unfold phi psi
  apply DifferentiableAt.mul
  · apply DifferentiableAt.mul
    · exact differentiableAt_id.cpow (differentiableAt_const _) hw
    · fun_prop
  · apply DifferentiableAt.sub (differentiableAt_const _)
    apply DifferentiableAt.div (by fun_prop) (by fun_prop) (mul_ne_zero e4_ne (slitPlane_ne_zero hw))

theorem differentiableOn_g (N : ℕ) (s : ℂ) {S : Set ℂ} (hS : ∀ w ∈ S, 0 < w.re ∧ psi w ≠ 0) :
    DifferentiableOn ℂ (g N s) S := by
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  exact (differentiableAt_phi N s (Or.inl (hS w hw).1)).div (hasDerivAt_psi w).differentiableAt (hS w hw).2

/-- Integer facts used to place the poles. -/
theorem int_of_bounds {n : ℤ} {k : ℕ} (h1 : (k : ℝ) + 1 / 2 ≤ n) (h2 : (n : ℝ) ≤ k + 3 / 2) :
    n = (k + 1 : ℕ) := by
  have a : ((k : ℤ) : ℝ) < n := by push_cast; linarith
  have b : (n : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
  have a' := Int.cast_lt.mp a
  have b' := Int.cast_lt.mp b
  push_cast; omega

theorem psi_ne_of_im_le {w : ℂ} (hre : 0 < w.re) (him : w.im ≤ cH 0) : psi w ≠ 0 := by
  intro h
  obtain ⟨n, hr, hi⟩ := psi_eq_zero' h
  have hp := sp_pos
  unfold cH at him
  have h1 : (0 : ℝ) < n := by
    by_contra hc; push Not at hc; nlinarith
  have h2 : (n : ℝ) ≤ 1 / 2 := by
    by_contra hc; push Not at hc; push_cast at him; nlinarith
  have a := Int.cast_pos.mp h1
  have b : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  have b' := Int.cast_lt.mp b
  omega

theorem psi_ne_of_im_eq {w : ℂ} {k : ℕ} (him : w.im = cH k) : psi w ≠ 0 := by
  intro h
  obtain ⟨n, -, hi⟩ := psi_eq_zero' h
  have hp := sp_pos
  unfold cH at him
  have e : (n : ℝ) = k + 1 / 2 := by
    have := hi.symm.trans him
    exact mul_left_cancel₀ hp.ne' this
  have e2 : ((2 * n : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_injective (α := ℝ) e2
  omega

theorem psi_ne_of_re_lt {w : ℂ} (hre : 0 < w.re) (hlt : w.re < Real.sqrt 2 * π) : psi w ≠ 0 := by
  intro h
  obtain ⟨n, hr, -⟩ := psi_eq_zero' h
  have hp := sp_pos
  have h1 : (0 : ℝ) < n := by
    by_contra hc; push Not at hc; nlinarith
  have h2 : (n : ℝ) < 1 := by
    by_contra hc; push Not at hc; nlinarith
  have a := Int.cast_pos.mp h1
  have b : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  have b' := Int.cast_lt.mp b
  omega

theorem psi_ne_of_re_ne_im {w : ℂ} (hne : w.re ≠ w.im) : psi w ≠ 0 := by
  intro h
  obtain ⟨n, hr, hi⟩ := psi_eq_zero' h
  exact hne (hr.trans hi.symm)

/-- In the band `cH k ≤ Im w ≤ cH (k+1)`, `Re w > 0`, the only zero of `psi` is `wp (k+1)`. -/
theorem psi_zero_in_band {w : ℂ} {k : ℕ} (h1 : cH k ≤ w.im) (h2 : w.im ≤ cH (k + 1))
    (h : psi w = 0) : w = wp (k + 1) := by
  obtain ⟨n, rfl⟩ := psi_eq_zero h
  have hp := sp_pos
  have him : ((n : ℂ) * stp).im = Real.sqrt 2 * π * n := by
    simp [stp, Complex.mul_im]; ring
  rw [him] at h1 h2
  unfold cH at h1 h2
  push_cast at h1 h2
  have a : (k : ℝ) + 1 / 2 ≤ n := by nlinarith
  have b : (n : ℝ) ≤ k + 3 / 2 := by nlinarith
  rw [int_of_bounds a b, wp]; push_cast; ring

theorem re_mk (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
theorem im_mk (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp

/-- On the border of `[ε, R] × [0, cH k]`, `psi ≠ 0` and `Re > 0`. -/
theorem border_ok {ε R : ℝ} {k : ℕ} (hε : 0 < ε) (hε' : ε < Real.sqrt 2 * π) (hεR : ε ≤ R)
    (hR : cH k < R) {w : ℂ}
    (hw : w ∈ RectangleBorder ((ε : ℂ) + ((0 : ℝ) : ℂ) * I) ((R : ℂ) + (cH k : ℂ) * I)) :
    0 < w.re ∧ psi w ≠ 0 := by
  have hc0 : 0 ≤ cH k := by unfold cH; have := sp_pos; positivity
  simp only [RectangleBorder, re_mk, im_mk, uIcc_of_le hεR, uIcc_of_le hc0, mem_union,
    mem_reProdIm, mem_Icc, mem_singleton_iff] at hw
  rcases hw with ((⟨⟨h1, h2⟩, h3⟩ | ⟨h1, ⟨h2, h3⟩⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, ⟨h2, h3⟩⟩
  · refine ⟨by linarith, psi_ne_of_re_ne_im (by rw [h3]; linarith)⟩
  · refine ⟨by linarith, psi_ne_of_re_lt (by linarith) (by linarith)⟩
  · exact ⟨by linarith, psi_ne_of_im_eq h3⟩
  · exact ⟨by linarith, psi_ne_of_re_ne_im (by rw [h1]; linarith)⟩

/-- **The rectangles stacked.** -/
theorem rect_stack (N : ℕ) (s : ℂ) {ε R : ℝ} (hε : 0 < ε) (hε' : ε < Real.sqrt 2 * π)
    (hεR : ε ≤ R) (hR : cH N < R) :
    ∀ k ≤ N, RectangleIntegral (g N s) ((ε : ℂ) + ((0 : ℝ) : ℂ) * I) ((R : ℂ) + (cH k : ℂ) * I)
      = 2 * π * I * ∑ m ∈ Finset.Icc 1 k, (wp m) ^ (s - 1) / e4 := by
  have hp := sp_pos
  have hc0 : ∀ k, 0 ≤ cH k := fun k => by unfold cH; positivity
  have hcH0 : Real.sqrt 2 * π / 2 = cH 0 := by unfold cH; ring
  intro k hk
  induction k with
  | zero =>
    rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, mul_zero]
    apply HolomorphicOn.vanishesOnRectangle (U := Rectangle _ _) _ subset_rfl
    apply differentiableOn_g
    intro w hw
    rw [mem_Rect (by simpa using hεR) (by simpa using hc0 0)] at hw
    simp only [re_mk, im_mk] at hw
    exact ⟨by linarith, psi_ne_of_im_le (by linarith) hw.2.2.2⟩
  | succ k ih =>
    have hk' : k ≤ N := by omega
    have hcR : cH (k + 1) < R := lt_of_le_of_lt (cH_mono hk) hR
    have hint : RectangleBorderIntegrable (g N s) ((ε : ℂ) + ((0 : ℝ) : ℂ) * I)
        ((R : ℂ) + (cH (k + 1) : ℂ) * I) := by
      apply ContinuousOn.rectangleBorder_integrable
      exact (differentiableOn_g N s fun w hw => border_ok hε hε' hεR hcR hw).continuousOn
    rw [RectangleIntegralVSplit' (b := cH k) (by
      rw [uIcc_of_le (hc0 _)]; exact ⟨hc0 k, cH_mono (Nat.le_succ k)⟩) hint, ih hk',
      Finset.sum_Icc_succ_top (by omega)]
    have hone := RSCLine.rect_one_pole (φ := phi N s) (ψ := psi)
      (z := (ε : ℂ) + (cH k : ℂ) * I) (w := (R : ℂ) + (cH (k + 1) : ℂ) * I) (p := wp (k + 1))
      (by simpa using hεR) (by simpa using cH_mono (Nat.le_succ k))
      (by
        rw [rectangle_mem_nhds_iff]
        simp only [re_mk, im_mk, uIoo_of_le hεR, uIoo_of_le (cH_mono (Nat.le_succ k)),
          mem_reProdIm, mem_Ioo, wp_re, wp_im]
        unfold cH
        have hkN : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
        unfold cH at hR
        push_cast at hkN ⊢
        refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩)
      (by
        intro w hw
        rw [mem_Rect (by simpa using hεR) (by simpa using cH_mono (Nat.le_succ k))] at hw
        simp only [re_mk, im_mk] at hw
        exact differentiableAt_phi N s (Or.inl (by linarith)) |>.differentiableWithinAt)
      (fun w _ => (hasDerivAt_psi w).differentiableAt.differentiableWithinAt)
      (psi_wp _) (by rw [deriv_psi_wp]; exact e4_ne)
      (by
        intro w hw hne h
        rw [mem_Rect (by simpa using hεR) (by simpa using cH_mono (Nat.le_succ k))] at hw
        simp only [re_mk, im_mk] at hw
        exact hne (psi_zero_in_band hw.2.2.1 hw.2.2.2 h))
    rw [phi_wp, deriv_psi_wp] at hone
    have h2 : RectangleIntegral (g N s) ((ε : ℂ) + (cH k : ℂ) * I) ((R : ℂ) + (cH (k + 1) : ℂ) * I)
        = 2 * π * I * ((wp (k + 1)) ^ (s - 1) / e4) := by
      have hne : (2 * π * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [← hone, RectangleIntegral', smul_eq_mul, ← mul_assoc, mul_one_div_cancel hne, one_mul]
      rfl
    rw [h2]; ring

#print axioms rect_stack

/-! ### The limits: left side to `Re w = 0` -/

theorem continuousAt_g (N : ℕ) (s : ℂ) {w : ℂ} (hw : w ∈ slitPlane) (hψ : psi w ≠ 0) :
    ContinuousAt (g N s) w :=
  (differentiableAt_phi N s hw).continuousAt.div (hasDerivAt_psi w).differentiableAt.continuousAt hψ

/-- `g` is the ray integrand `w^{s−1}·h(e4·w)` where `psi ≠ 0`. -/
theorem g_eq (N : ℕ) (s : ℂ) {w : ℂ} (hw : w ≠ 0) (hψ : psi w ≠ 0) :
    g N s w = w ^ (s - 1) * hN N (e4 * w) := by
  have hx : e4 * w ≠ 0 := mul_ne_zero e4_ne hw
  have h1 : exp (e4 * w) - 1 = psi w := rfl
  unfold g phi hN
  rw [h1]
  field_simp

theorem psi_ne_of_re_lt' {w : ℂ} (hre : 0 ≤ w.re) (hlt : w.re < Real.sqrt 2 * π) (hw : w ≠ 0) :
    psi w ≠ 0 := by
  intro h
  obtain ⟨n, hr, hi⟩ := psi_eq_zero' h
  have hp := sp_pos
  have h1 : (0 : ℝ) ≤ n := by
    by_contra hc; push Not at hc; nlinarith
  have h2 : (n : ℝ) < 1 := by
    by_contra hc; push Not at hc; nlinarith
  have a : (0 : ℤ) ≤ n := by exact_mod_cast h1
  have b' : n < 1 := by exact_mod_cast h2
  have hn : n = 0 := by omega
  rw [hn] at hr hi
  exact hw (Complex.ext (by simpa using hr) (by simpa using hi))

theorem norm_cpow_le_im {w s : ℂ} (hw : w ≠ 0) (him : 0 ≤ w.im) (ht : 0 ≤ s.im) :
    ‖w ^ (s - 1)‖ ≤ ‖w‖ ^ (s.re - 1) := by
  rw [Complex.norm_cpow_of_ne_zero hw]
  have ha : 0 ≤ arg w := Complex.arg_nonneg_iff.mpr him
  have : 1 ≤ Real.exp (arg w * (s - 1).im) := Real.one_le_exp (by simp; positivity)
  simp only [Complex.sub_re, Complex.one_re]
  exact div_le_self (Real.rpow_nonneg (norm_nonneg _) _) this

/-- `h(e4·w)` is bounded on the strip `0 ≤ Re w ≤ √2·π/2`, `0 ≤ Im w ≤ H`. -/
theorem bound_left (N : ℕ) (H : ℝ) : ∃ C, ∀ w : ℂ, w ≠ 0 → 0 ≤ w.re → w.re ≤ Real.sqrt 2 * π / 2 →
    0 ≤ w.im → w.im ≤ H → ‖hN N (e4 * w)‖ ≤ C := by
  have hp := sp_pos
  set K : Set ℂ := (Icc 0 (Real.sqrt 2 * π / 2) ×ℂ Icc 0 H) ∩ {w | 1 / 2 ≤ ‖w‖} with hK
  have hKc : IsCompact K :=
    (isCompact_Icc.reProdIm isCompact_Icc).inter_right (isClosed_le continuous_const continuous_norm)
  have hcont : ContinuousOn (fun w => hN N (e4 * w)) K := by
    intro w hw
    obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩ := hw
    have h5 : (1 : ℝ) / 2 ≤ ‖w‖ := h5
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at h5; linarith
    have hψ : psi w ≠ 0 := psi_ne_of_re_lt' h1 (by linarith) hw0
    have hx0 : e4 * w ≠ 0 := mul_ne_zero e4_ne hw0
    have hex : exp (e4 * w) - 1 ≠ 0 := hψ
    apply ContinuousAt.continuousWithinAt
    unfold hN
    apply ContinuousAt.mul (by fun_prop)
    apply ContinuousAt.sub
    · exact continuousAt_const.div (by fun_prop) hex
    · exact continuousAt_const.div (by fun_prop) hx0
  obtain ⟨C1, hC1⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨max C1 (2 * Real.exp (N / 2)), fun w hw0 h1 h2 h3 h4 => ?_⟩
  by_cases hsmall : ‖w‖ < 1 / 2
  · have hx0 : e4 * w ≠ 0 := mul_ne_zero e4_ne hw0
    have hxn : ‖e4 * w‖ = ‖w‖ := by rw [norm_mul, norm_e4, one_mul]
    have hb := norm_bose_sub_le hx0 (by rw [hxn]; linarith)
    have hre : -(1 / 2 : ℝ) ≤ (e4 * w).re := by
      have := Complex.abs_re_le_norm (e4 * w)
      rw [hxn] at this
      have := neg_abs_le (e4 * w).re
      linarith
    unfold hN
    rw [norm_mul, Complex.norm_exp]
    have he : Real.exp (-((N : ℂ) * (e4 * w))).re ≤ Real.exp (N / 2) := by
      apply Real.exp_le_exp.mpr
      have : (-((N : ℂ) * (e4 * w))).re = -(N * (e4 * w).re) := by simp
      rw [this]
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    calc _ ≤ Real.exp (N / 2) * 2 := mul_le_mul he hb (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ max C1 (2 * Real.exp (N / 2)) := by rw [mul_comm]; exact le_max_right _ _
  · push Not at hsmall
    exact le_max_of_le_left (hC1 w ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hsmall⟩)

/-- **The left side sent to `Re w = 0`.** -/
theorem rect_eps0 (N : ℕ) (hN1 : 1 ≤ N) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1) (ht : 0 ≤ s.im)
    {R : ℝ} (hR : cH N < R) :
    (∫ x in (0 : ℝ)..R, g N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I))
      - (∫ x in (0 : ℝ)..R, g N s ((x : ℂ) + (cH N : ℂ) * I))
      + VIntegral (g N s) R 0 (cH N)
      - I • ∫ y in (0 : ℝ)..cH N, g N s (((0 : ℝ) : ℂ) + (y : ℂ) * I)
      = 2 * π * I * ∑ m ∈ Finset.Icc 1 N, (wp m) ^ (s - 1) / e4 := by
  have hp := sp_pos
  have hH0 : 0 < cH N := by unfold cH; positivity
  have hRpos : 0 < R := lt_trans hH0 hR
  set e0 := min (Real.sqrt 2 * π / 2) R with he0
  have he0pos : 0 < e0 := lt_min (by positivity) hRpos
  have he0a : e0 ≤ Real.sqrt 2 * π / 2 := min_le_left _ _
  have he0b : e0 ≤ R := min_le_right _ _
  have hval : ∀ ε, 0 < ε → ε < e0 →
      (∫ x in ε..R, g N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) - (∫ x in ε..R, g N s ((x : ℂ) + (cH N : ℂ) * I))
        + VIntegral (g N s) R 0 (cH N) - I • ∫ y in (0 : ℝ)..cH N, g N s ((ε : ℂ) + (y : ℂ) * I)
        = 2 * π * I * ∑ m ∈ Finset.Icc 1 N, (wp m) ^ (s - 1) / e4 := by
    intro ε hε hεe
    have := rect_stack N s hε (by linarith) (by linarith) hR N le_rfl
    rw [← this]
    simp only [RectangleIntegral, HIntegral, VIntegral, re_mk, im_mk]
  -- the bottom
  have hlimB : Tendsto (fun ε => ∫ x in ε..R, g N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..R, g N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I))) := by
    have hint : IntegrableOn (fun x : ℝ => g N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) (uIcc 0 R) := by
      rw [uIcc_of_le hRpos.le, integrableOn_Icc_iff_integrableOn_Ioc]
      have hm : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • fN N x) (Ioi 0) := mellinConvergent_fN N hN1 hs0
      refine (hm.mono_set Ioc_subset_Ioi_self).congr_fun (fun x hx => ?_) measurableSet_Ioc
      have hx : 0 < x := hx.1
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      simp only [ofReal_zero, zero_mul, add_zero]
      rw [g_eq N s hx0 (psi_ne_of_re_ne_im (by simp; exact hx.ne')), smul_eq_mul]
      rfl
    have hc := intervalIntegral.continuousOn_primitive_interval_left hint
    rw [uIcc_of_le hRpos.le] at hc
    have h0 := (hc 0 ⟨le_rfl, hRpos.le⟩).mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := R))
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hRpos] at h0
    exact h0
  -- the top
  have hlimT : Tendsto (fun ε => ∫ x in ε..R, g N s ((x : ℂ) + (cH N : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..R, g N s ((x : ℂ) + (cH N : ℂ) * I))) := by
    have hcontT : Continuous (fun x : ℝ => g N s ((x : ℂ) + (cH N : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]; intro x
      have hw : ((x : ℂ) + (cH N : ℂ) * I) ∈ slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; exact hH0.ne'))
      exact (continuousAt_g N s hw (psi_ne_of_im_eq (k := N) (by simp))).comp
        (f := fun x : ℝ => (x : ℂ) + (cH N : ℂ) * I) (by fun_prop)
    have hint : IntegrableOn (fun x : ℝ => g N s ((x : ℂ) + (cH N : ℂ) * I)) (uIcc 0 R) :=
      hcontT.continuousOn.integrableOn_compact isCompact_uIcc
    have hc := intervalIntegral.continuousOn_primitive_interval_left hint
    rw [uIcc_of_le hRpos.le] at hc
    have h0 := (hc 0 ⟨le_rfl, hRpos.le⟩).mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := R))
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hRpos] at h0
    exact h0
  -- the left side, by dominated convergence
  have hlimL : Tendsto (fun ε : ℝ => ∫ y in (0 : ℝ)..cH N, g N s ((ε : ℂ) + (y : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..cH N, g N s (((0 : ℝ) : ℂ) + (y : ℂ) * I))) := by
    obtain ⟨C, hC⟩ := bound_left N (cH N)
    have hσ : -1 < s.re - 1 := by linarith
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun y => C * y ^ (s.re - 1))
    · filter_upwards [Ioo_mem_nhdsGT he0pos] with ε hε
      apply Continuous.aestronglyMeasurable
      rw [continuous_iff_continuousAt]; intro y
      have hw : ((ε : ℂ) + (y : ℂ) * I) ∈ slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hε.1))
      exact (continuousAt_g N s hw (psi_ne_of_re_lt (by simpa using hε.1)
        (by simp; linarith [hε.2]))).comp (f := fun y : ℝ => (ε : ℂ) + (y : ℂ) * I) (by fun_prop)
    · filter_upwards [Ioo_mem_nhdsGT he0pos] with ε hε
      refine Eventually.of_forall (fun y hy => ?_)
      rw [uIoc_of_le hH0.le] at hy
      set w : ℂ := (ε : ℂ) + (y : ℂ) * I with hw
      have hwre : w.re = ε := by simp [hw]
      have hwim : w.im = y := by simp [hw]
      have hw0 : w ≠ 0 := by intro h; rw [h] at hwre; simp at hwre; linarith [hε.1]
      have hψ : psi w ≠ 0 := psi_ne_of_re_lt (by rw [hwre]; exact hε.1) (by rw [hwre]; linarith [hε.2])
      rw [g_eq N s hw0 hψ, norm_mul]
      have h1 : ‖w ^ (s - 1)‖ ≤ y ^ (s.re - 1) := by
        refine (norm_cpow_le_im hw0 (by rw [hwim]; exact hy.1.le) ht).trans ?_
        exact Real.rpow_le_rpow_of_nonpos hy.1 (by rw [← hwim]; exact Complex.im_le_norm w) (by linarith)
      have h2 := hC w hw0 (by rw [hwre]; exact hε.1.le) (by rw [hwre]; linarith [hε.2])
        (by rw [hwim]; exact hy.1.le) (by rw [hwim]; exact hy.2)
      calc ‖w ^ (s - 1)‖ * ‖hN N (e4 * w)‖ ≤ y ^ (s.re - 1) * C :=
            mul_le_mul h1 h2 (norm_nonneg _) (Real.rpow_nonneg hy.1.le _)
        _ = C * y ^ (s.re - 1) := mul_comm _ _
    · exact (intervalIntegral.intervalIntegrable_rpow' hσ).const_mul C
    · refine Eventually.of_forall (fun y hy => ?_)
      rw [uIoc_of_le hH0.le] at hy
      have hw : (((0 : ℝ) : ℂ) + (y : ℂ) * I) ∈ slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; exact hy.1.ne'))
      have hψ : psi (((0 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 0 := psi_ne_of_re_ne_im (by simp; exact hy.1.ne)
      have hT : Tendsto (fun ε : ℝ => ((ε : ℂ) + (y : ℂ) * I)) (𝓝[>] 0)
          (𝓝 (((0 : ℝ) : ℂ) + (y : ℂ) * I)) :=
        (((continuous_ofReal.add continuous_const).tendsto 0)).mono_left nhdsWithin_le_nhds
      exact (continuousAt_g N s hw hψ).tendsto.comp hT
  have hlim := ((hlimB.sub hlimT).add_const (VIntegral (g N s) R 0 (cH N))).sub (hlimL.const_smul I)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ x in ε..R, g N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) - (∫ x in ε..R, g N s ((x : ℂ) + (cH N : ℂ) * I))
        + VIntegral (g N s) R 0 (cH N) - I • ∫ y in (0 : ℝ)..cH N, g N s ((ε : ℂ) + (y : ℂ) * I)
        = 2 * π * I * ∑ m ∈ Finset.Icc 1 N, (wp m) ^ (s - 1) / e4 := by
    filter_upwards [Ioo_mem_nhdsGT he0pos] with ε hε using hval ε hε.1 hε.2
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (EventuallyEq.symm hev))

#print axioms rect_eps0

/-! ### The limits: right side to infinity -/

theorem norm_hN_le (N : ℕ) {x : ℂ} (hx : 1 ≤ x.re) : ‖hN N x‖ ≤ 2 * Real.exp (-(N * x.re)) := by
  have he1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
  have hex : Real.exp 1 ≤ ‖exp x‖ := by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hx
  have hd : 1 ≤ ‖exp x - 1‖ := by
    have := norm_sub_norm_le (exp x) 1
    rw [norm_one] at this; linarith
  have hx0 : 1 ≤ ‖x‖ := le_trans hx (Complex.re_le_norm x)
  have h1 : ‖1 / (exp x - 1) - 1 / x‖ ≤ 2 := by
    calc _ ≤ ‖1 / (exp x - 1)‖ + ‖1 / x‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        gcongr
        · rw [norm_div, norm_one]; exact div_le_one_of_le₀ hd (norm_nonneg _)
        · rw [norm_div, norm_one]; exact div_le_one_of_le₀ hx0 (norm_nonneg _)
      _ = 2 := by norm_num
  unfold hN
  rw [norm_mul, Complex.norm_exp]
  have : (-((N : ℂ) * x)).re = -(N * x.re) := by simp
  rw [this]
  calc Real.exp (-(N * x.re)) * ‖1 / (exp x - 1) - 1 / x‖ ≤ Real.exp (-(N * x.re)) * 2 :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 2 * Real.exp (-(N * x.re)) := by ring

/-- Far out in the strip, `‖g‖ ≤ 2·e^{−N·Re(e4·w)}`. -/
theorem norm_g_far (N : ℕ) {s w : ℂ} (hs1 : s.re ≤ 1) (ht : 0 ≤ s.im) (him : 0 ≤ w.im)
    (hre : 1 ≤ (e4 * w).re) : ‖g N s w‖ ≤ 2 * Real.exp (-(N * (e4 * w).re)) := by
  have hw1 : 1 ≤ ‖w‖ := by
    have := Complex.re_le_norm (e4 * w)
    rw [norm_mul, norm_e4, one_mul] at this; linarith
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; linarith
  have hψ : psi w ≠ 0 := by
    intro h
    unfold psi at h
    have h2 := congrArg norm (sub_eq_zero.mp h)
    rw [Complex.norm_exp, norm_one] at h2
    have h3 : Real.exp 1 ≤ Real.exp (e4 * w).re := Real.exp_le_exp.mpr hre
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  rw [g_eq N s hw0 hψ, norm_mul]
  have hc : ‖w ^ (s - 1)‖ ≤ 1 :=
    (norm_cpow_le_im hw0 him ht).trans (Real.rpow_le_one_of_one_le_of_nonpos hw1 (by linarith))
  calc ‖w ^ (s - 1)‖ * ‖hN N (e4 * w)‖ ≤ 1 * (2 * Real.exp (-(N * (e4 * w).re))) :=
        mul_le_mul hc (norm_hN_le N hre) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem re_e4_top (x H : ℝ) : (e4 * ((x : ℂ) + (H : ℂ) * I)).re = (x - H) / Real.sqrt 2 := by
  rw [re_e4_mul]; simp

/-- The top line is integrable on `(0, ∞)`. -/
theorem integrableOn_top (N : ℕ) (hN1 : 1 ≤ N) {s : ℂ} (hs1 : s.re ≤ 1) (ht : 0 ≤ s.im) :
    IntegrableOn (fun x : ℝ => g N s ((x : ℂ) + (cH N : ℂ) * I)) (Ioi 0) := by
  have hp := sp_pos
  have hs2 := sqrt2_pos
  have hH0 : 0 < cH N := by unfold cH; positivity
  have hcontT : Continuous (fun x : ℝ => g N s ((x : ℂ) + (cH N : ℂ) * I)) := by
    rw [continuous_iff_continuousAt]; intro x
    have hw : ((x : ℂ) + (cH N : ℂ) * I) ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; exact hH0.ne'))
    exact (continuousAt_g N s hw (psi_ne_of_im_eq (k := N) (by simp))).comp
      (f := fun x : ℝ => (x : ℂ) + (cH N : ℂ) * I) (by fun_prop)
  set A := cH N + Real.sqrt 2 with hA
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set c := (N : ℝ) / Real.sqrt 2 with hc
  have hcpos : 0 < c := div_pos hNpos hs2
  have h1 : IntegrableOn (fun x : ℝ => g N s ((x : ℂ) + (cH N : ℂ) * I)) (Ioc 0 A) :=
    (hcontT.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun x : ℝ => g N s ((x : ℂ) + (cH N : ℂ) * I)) (Ioi A) := by
    have hb := (exp_neg_integrableOn_Ioi A hcpos).const_mul (2 * Real.exp (c * cH N))
    refine Integrable.mono' hb hcontT.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : A < x := hx
    have hre : 1 ≤ (e4 * ((x : ℂ) + (cH N : ℂ) * I)).re := by
      rw [re_e4_top, le_div_iff₀ hs2]; linarith
    refine (norm_g_far N hs1 ht (by simp; exact hH0.le) hre).trans (le_of_eq ?_)
    rw [re_e4_top, mul_assoc, ← Real.exp_add]
    congr 2
    rw [hc]; field_simp; ring
  rw [← Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ A)]
  exact h1.union h2

/-- **S3.** The ray integral of S2 is the top line, the left side and the residues. -/
theorem ray_split (N : ℕ) (hN1 : 1 ≤ N) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re ≤ 1) (ht : 0 ≤ s.im) :
    mellin (fN N) s = (∫ x in Ioi (0 : ℝ), g N s ((x : ℂ) + (cH N : ℂ) * I))
      + I • (∫ y in (0 : ℝ)..cH N, g N s (((0 : ℝ) : ℂ) + (y : ℂ) * I))
      + 2 * π * I * ∑ m ∈ Finset.Icc 1 N, (wp m) ^ (s - 1) / e4 := by
  have hp := sp_pos
  have hs2 := sqrt2_pos
  have hH0 : 0 < cH N := by unfold cH; positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set c := (N : ℝ) / Real.sqrt 2 with hc
  have hcpos : 0 < c := div_pos hNpos hs2
  -- the bottom is the Mellin integral
  have hBint : IntegrableOn (fun x : ℝ => g N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) (Ioi 0) := by
    have hm : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • fN N x) (Ioi 0) := mellinConvergent_fN N hN1 hs0
    refine hm.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx : 0 < x := hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    simp only [ofReal_zero, zero_mul, add_zero]
    rw [g_eq N s hx0 (psi_ne_of_re_ne_im (by simp; exact hx.ne')), smul_eq_mul]
    rfl
  have hmel : mellin (fN N) s = ∫ x in Ioi (0 : ℝ), g N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx : 0 < x := hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    simp only [ofReal_zero, zero_mul, add_zero]
    rw [g_eq N s hx0 (psi_ne_of_re_ne_im (by simp; exact hx.ne')), smul_eq_mul]
    rfl
  have hB := intervalIntegral_tendsto_integral_Ioi 0 hBint tendsto_id
  have hT := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_top N hN1 hs1 ht) tendsto_id
  -- the right side vanishes
  have hV : Tendsto (fun R : ℝ => VIntegral (g N s) R 0 (cH N)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun R : ℝ => c * R + -(c * cH N)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hcpos)
    have hb : Tendsto (fun R : ℝ => 2 * Real.exp (-(c * R + -(c * cH N))) * cH N) atTop (𝓝 0) := by
      have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul 2).mul_const (cH N)
      simpa using this
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (cH N + Real.sqrt 2)] with R hR
    unfold VIntegral
    rw [norm_smul, Complex.norm_I, one_mul]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := cH N)
      (f := fun y : ℝ => g N s ((R : ℂ) + (y : ℂ) * I)) (C := 2 * Real.exp (-(c * R + -(c * cH N))))
      (fun y hy => by
        rw [uIoc_of_le hH0.le] at hy
        have hre : 1 ≤ (e4 * ((R : ℂ) + (y : ℂ) * I)).re := by
          rw [re_e4_top, le_div_iff₀ hs2]; linarith [hy.2]
        refine (norm_g_far N hs1 ht (by simp; exact hy.1.le) hre).trans ?_
        gcongr
        rw [re_e4_top, hc]
        have : (N : ℝ) * ((R - y) / Real.sqrt 2) = N / Real.sqrt 2 * R - N / Real.sqrt 2 * y := by ring
        rw [this]
        have hy2 : N / Real.sqrt 2 * y ≤ N / Real.sqrt 2 * cH N :=
          mul_le_mul_of_nonneg_left hy.2 (div_pos hNpos hs2).le
        linarith)
    rw [sub_zero, abs_of_pos hH0] at this
    exact this
  have hlim := ((hB.sub hT).add hV).sub_const
    (I • ∫ y in (0 : ℝ)..cH N, g N s (((0 : ℝ) : ℂ) + (y : ℂ) * I))
  have hev : ∀ᶠ R in atTop,
      (∫ x in (0 : ℝ)..R, g N s ((x : ℂ) + ((0 : ℝ) : ℂ) * I))
        - (∫ x in (0 : ℝ)..R, g N s ((x : ℂ) + (cH N : ℂ) * I))
        + VIntegral (g N s) R 0 (cH N)
        - I • ∫ y in (0 : ℝ)..cH N, g N s (((0 : ℝ) : ℂ) + (y : ℂ) * I)
        = 2 * π * I * ∑ m ∈ Finset.Icc 1 N, (wp m) ^ (s - 1) / e4 := by
    filter_upwards [eventually_gt_atTop (cH N)] with R hR using rect_eps0 N hN1 hs0 hs1 ht hR
  have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (EventuallyEq.symm hev))
  rw [hmel]
  rw [add_zero] at heq
  linear_combination heq

#print axioms ray_split

end

end RSCRect
