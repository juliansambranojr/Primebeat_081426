import RSCMordell
import RSMellin
import RSTotal

/-!
RSCZeta — stage S2 of `lean_stage3/design/rs_correction.md`: zeta less its partial sum, as a Mellin integral
along the ray at angle π/4,

  `Γ(s)·(ζ(s) − Σ_{n≤N} n^{−s} − N^{1−s}/(s−1)) = e^{iπs/4} ∫₀^∞ y^{s−1} h(e4·y) dy`,
  `h(x) = e^{−Nx}(1/(eˣ − 1) − 1/x)`,

for `Re s > 0`, `Im s > 0`, `N ≥ 1`. Proved for `Re s > 1` term by term, then by the identity theorem.
-/

namespace RSCZeta

open Complex Set Filter Topology MeasureTheory Asymptotics RSCMordell
open scoped Real

noncomputable section

/-- `h(x) = e^{−Nx}(1/(eˣ − 1) − 1/x)`. -/
def hN (N : ℕ) (x : ℂ) : ℂ := exp (-(N * x)) * (1 / (exp x - 1) - 1 / x)

/-- `h` on the ray at angle π/4. -/
def fN (N : ℕ) (y : ℝ) : ℂ := hN N (e4 * y)

theorem norm_e4_mul (y : ℝ) (hy : 0 ≤ y) : ‖e4 * (y : ℂ)‖ = y := by
  rw [norm_mul, norm_e4, one_mul, Complex.norm_real, Real.norm_of_nonneg hy]

theorem re_e4_mul_real (y : ℝ) : (e4 * (y : ℂ)).re = y / Real.sqrt 2 := by
  rw [re_e4_mul]; simp

/-- Near `0`: `‖1/(eˣ−1) − 1/x‖ ≤ 2` for `0 < ‖x‖ ≤ 1/2`. -/
theorem norm_bose_sub_le {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 2) :
    ‖1 / (exp x - 1) - 1 / x‖ ≤ 2 := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le (x := x) (by linarith)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hlow : ‖x‖ / 2 ≤ ‖exp x - 1‖ := by
    have := norm_sub_norm_le x (exp x - 1)
    rw [show x - (exp x - 1) = -(exp x - 1 - x) by ring, norm_neg] at this
    nlinarith
  have hne : exp x - 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at hlow; linarith
  rw [div_sub_div _ _ hne hx0, norm_div, norm_mul, one_mul, mul_one,
    show x - (exp x - 1) = -(exp x - 1 - x) by ring, norm_neg, div_le_iff₀ (by positivity)]
  calc ‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 := h1
    _ = 2 * (‖x‖ / 2 * ‖x‖) := by ring
    _ ≤ 2 * (‖exp x - 1‖ * ‖x‖) := by gcongr

theorem norm_exp_neg_le {N : ℕ} {x : ℂ} (hx : 0 ≤ x.re) : ‖exp (-(N * x))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  have : (-(↑N * x)).re = -(N * x.re) := by simp
  rw [this]; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith

/-- `‖fN y‖ ≤ 2` for `0 < y ≤ 1/2`. -/
theorem norm_fN_small (N : ℕ) {y : ℝ} (hy : 0 < y) (hy2 : y ≤ 1 / 2) : ‖fN N y‖ ≤ 2 := by
  have hx0 : e4 * (y : ℂ) ≠ 0 := mul_ne_zero e4_ne (by exact_mod_cast hy.ne')
  have hre : 0 ≤ (e4 * (y : ℂ)).re := by rw [re_e4_mul_real]; exact div_nonneg hy.le sqrt2_pos.le
  unfold fN hN
  rw [norm_mul]
  have := norm_bose_sub_le hx0 (by rw [norm_e4_mul y hy.le]; exact hy2)
  have := norm_exp_neg_le (N := N) hre
  nlinarith [norm_nonneg (exp (-(↑N * (e4 * ↑y)))), norm_nonneg (1 / (exp (e4 * ↑y) - 1) - 1 / (e4 * ↑y))]

/-- `‖fN y‖ ≤ 3·e^{−Ny/√2}` for `y ≥ 1`. -/
theorem norm_fN_large (N : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ‖fN N y‖ ≤ 3 * Real.exp (-(N * (y / Real.sqrt 2))) := by
  have hs0 := sqrt2_pos
  have hs2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set x := e4 * (y : ℂ) with hxdef
  have hxre : x.re = y / Real.sqrt 2 := re_e4_mul_real y
  have hxre' : 1 / 2 ≤ x.re := by
    rw [hxre, le_div_iff₀ hs0]; linarith
  have hnx : ‖x‖ = y := norm_e4_mul y (by linarith)
  have hexp : 1 + 1 / 2 ≤ Real.exp x.re := by
    have := Real.add_one_le_exp x.re; linarith
  have hden : Real.exp x.re - 1 ≤ ‖exp x - 1‖ := by
    have := norm_sub_norm_le (exp x) 1
    rw [Complex.norm_exp, norm_one] at this; exact this
  have hb1 : ‖1 / (exp x - 1)‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
  have hb2 : ‖1 / x‖ ≤ 1 := by
    rw [norm_div, norm_one, hnx, div_le_iff₀ (by linarith)]; linarith
  have he : ‖exp (-(N * x))‖ = Real.exp (-(N * (y / Real.sqrt 2))) := by
    rw [Complex.norm_exp]; congr 1; rw [← hxre]; simp
  unfold fN hN
  rw [← hxdef, norm_mul, he]
  have := norm_sub_le (1 / (exp x - 1)) (1 / x)
  have hpos := Real.exp_pos (-(N * (y / Real.sqrt 2)))
  nlinarith

theorem continuousOn_fN (N : ℕ) : ContinuousOn (fN N) (Ioi 0) := by
  intro y hy
  have hy : 0 < y := hy
  have hx0 : e4 * (y : ℂ) ≠ 0 := mul_ne_zero e4_ne (by exact_mod_cast hy.ne')
  have hre : 0 < (e4 * (y : ℂ)).re := by rw [re_e4_mul_real]; exact div_pos hy sqrt2_pos
  have hne : exp (e4 * (y : ℂ)) - 1 ≠ 0 := by
    intro h
    have h2 : ‖exp (e4 * (y : ℂ))‖ = 1 := by rw [sub_eq_zero.mp h, norm_one]
    rw [Complex.norm_exp] at h2
    have := Real.one_lt_exp_iff.mpr hre
    linarith
  apply ContinuousAt.continuousWithinAt
  unfold fN hN
  have hc : Continuous (fun y : ℝ => e4 * (y : ℂ)) := by fun_prop
  apply ContinuousAt.mul
  · fun_prop
  · apply ContinuousAt.sub
    · exact (continuousAt_const.div (by fun_prop) hne)
    · exact (continuousAt_const.div (by fun_prop) hx0)

theorem fN_isBigO_top (N : ℕ) (hN : 1 ≤ N) (a : ℝ) : fN N =O[atTop] (· ^ (-a)) := by
  have hs0 := sqrt2_pos
  have h1 : (fun y : ℝ => Real.exp (-(1 / Real.sqrt 2) * y)) =o[atTop] (· ^ (-a)) :=
    isLittleO_exp_neg_mul_rpow_atTop (by positivity) (-a)
  refine IsBigO.trans ?_ h1.isBigO
  apply IsBigO.of_bound 3
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (norm_fN_large N hy).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hy0 : 0 ≤ y / Real.sqrt 2 := div_nonneg (by linarith) hs0.le
  have : -(↑N * (y / Real.sqrt 2)) ≤ -(y / Real.sqrt 2) := by nlinarith
  calc -(↑N * (y / Real.sqrt 2)) ≤ -(y / Real.sqrt 2) := this
    _ = -(1 / Real.sqrt 2) * y := by ring

theorem fN_isBigO_bot (N : ℕ) : fN N =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
  apply IsBigO.of_bound 2
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
  rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
  exact norm_fN_small N hy.1 hy.2.le

theorem differentiableAt_mellin_fN (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (fN N)) s :=
  mellin_differentiableAt_of_isBigO_rpow ((continuousOn_fN N).locallyIntegrableOn measurableSet_Ioi)
    (fN_isBigO_top N hN (s.re + 1)) (by linarith) (fN_isBigO_bot N) hs

theorem mellinConvergent_fN (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) : MellinConvergent (fN N) s :=
  mellinConvergent_of_isBigO_rpow ((continuousOn_fN N).locallyIntegrableOn measurableSet_Ioi)
    (fN_isBigO_top N hN (s.re + 1)) (by linarith) (fN_isBigO_bot N) hs

#print axioms differentiableAt_mellin_fN
#print axioms mellinConvergent_fN

/-- `log e4 = iπ/4`. -/
theorem log_e4 : Complex.log e4 = ((π / 4 : ℝ) : ℂ) * I := by
  rw [← exp_quarter, Complex.log_exp]
  · simp; nlinarith [Real.pi_pos]
  · simp; nlinarith [Real.pi_pos]

theorem e4_cpow (w : ℂ) : e4 ^ w = exp (((π / 4 : ℝ) : ℂ) * I * w) := by
  rw [Complex.cpow_def_of_ne_zero e4_ne, log_e4]

/-- `(a·e4)^w = a^w·e4^w` for real `a > 0`. -/
theorem real_mul_e4_cpow {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ((a : ℂ) * e4) ^ w = (a : ℂ) ^ w * e4 ^ w := by
  have hne : (a : ℂ) * e4 ≠ 0 := mul_ne_zero (by exact_mod_cast ha.ne') e4_ne
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero ha', Complex.cpow_def_of_ne_zero e4_ne,
    Complex.log_ofReal_mul ha e4_ne, ← Complex.exp_add, Complex.ofReal_log ha.le]
  congr 1; ring

/-- The geometric series: `e^{−Nx}/(eˣ − 1) = Σ_k e^{−(N+1+k)x}` for `Re x > 0`. -/
theorem hasSum_bose (N : ℕ) {x : ℂ} (hx : 0 < x.re) :
    HasSum (fun k : ℕ => exp (-(((N + 1 + k : ℕ) : ℂ) * x))) (exp (-(N * x)) / (exp x - 1)) := by
  have hq : ‖exp (-x)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left (exp (-(N * x)) * exp (-x))
  have hne : exp x - 1 ≠ 0 := by
    intro h0
    have h2 : ‖exp x‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
    rw [Complex.norm_exp] at h2
    have := Real.one_lt_exp_iff.mpr hx; linarith
  have hne' : 1 - exp (-x) ≠ 0 := by
    intro h0
    have : exp (-x) = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hq; linarith
  have hf : (fun k : ℕ => exp (-(((N + 1 + k : ℕ) : ℂ) * x)))
      = fun i => exp (-(N * x)) * exp (-x) * exp (-x) ^ i := by
    funext k
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hx0 : exp x ≠ 0 := Complex.exp_ne_zero x
  have hv : exp (-(N * x)) / (exp x - 1) = exp (-(N * x)) * exp (-x) * (1 - exp (-x))⁻¹ := by
    rw [Complex.exp_neg x] at hne' ⊢
    have : 1 - (exp x)⁻¹ = (exp x - 1) / exp x := by field_simp
    rw [this]
    field_simp
  rw [hf, hv]; exact h

/-- The `n`-th Gamma integral along the ray. -/
theorem lap_n (s : ℂ) (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    RSMellin.lap s ((a : ℂ) * e4) = (a : ℂ) ^ (-s) * exp (-(((π / 4 : ℝ) : ℂ) * I * s)) * Gamma s := by
  have hr : 0 < ((a : ℂ) * e4).re := by
    rw [Complex.re_ofReal_mul, e4_re]; exact mul_pos ha (by positivity)
  rw [RSMellin.lap_eq hs hr, real_mul_e4_cpow ha, e4_cpow]
  congr 2; ring_nf

theorem sum_range_eq_Icc (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s = ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) := by
  rw [RSTotal.sum_Icc_one]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.cpow_neg, one_div]; push_cast; ring_nf

/-- `ζ(s) − Σ_{n≤N} n^{−s} = Σ_k (N+1+k)^{−s}` for `Re s > 1`. -/
theorem zeta_tail (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)
      = ∑' k : ℕ, (((N + 1 + k : ℕ) : ℝ) : ℂ) ^ (-s) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    have := (Complex.summable_one_div_nat_cpow.mpr hs)
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; ring_nf
  rw [← hsum.sum_add_tsum_nat_add N, sum_range_eq_Icc, add_sub_cancel_left]
  congr 1; funext k
  rw [Complex.cpow_neg, one_div]; push_cast; ring_nf

#print axioms zeta_tail
#print axioms lap_n
#print axioms hasSum_bose

/-- The ray integrand, split: `y^{s−1}·h(e4·y) = Σ_k kern_s(r_k, y) − e4⁻¹·kern_{s−1}(N·e4, y)`. -/
theorem integrand_split (N : ℕ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    (y : ℂ) ^ (s - 1) • fN N y
      = (∑' k : ℕ, RSMellin.kern s ((((N + 1 + k : ℕ) : ℝ) : ℂ) * e4) y)
        - e4⁻¹ * RSMellin.kern (s - 1) (((N : ℝ) : ℂ) * e4) y := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  set x := e4 * (y : ℂ) with hx
  have hxre : 0 < x.re := by rw [hx, re_e4_mul_real]; exact div_pos hy sqrt2_pos
  have hx0 : x ≠ 0 := mul_ne_zero e4_ne hy0
  have hb := (hasSum_bose N hxre).tsum_eq
  unfold fN hN RSMellin.kern
  rw [← hx, smul_eq_mul, mul_sub, mul_one_div, ← hb]
  rw [mul_sub, ← tsum_mul_left]
  congr 1
  · congr 1; funext k
    congr 2; rw [hx]; push_cast; ring
  · have hpow : (y : ℂ) ^ (s - 1) = (y : ℂ) ^ (s - 1 - 1) * y := by
      conv_lhs => rw [show s - 1 = (s - 1 - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ hy0, Complex.cpow_one]
    rw [hpow, hx]
    have he : e4 ≠ 0 := e4_ne
    field_simp
    congr 2; push_cast; ring

theorem norm_kern_integral {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    ∫ y in Ioi (0 : ℝ), ‖RSMellin.kern s ((a : ℂ) * e4) y‖
      = (Real.sqrt 2) ^ s.re * a ^ (-s.re) * Real.Gamma s.re := by
  have hr : ((a : ℂ) * e4).re = a / Real.sqrt 2 := by
    rw [Complex.re_ofReal_mul, e4_re]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => RSMellin.norm_kern s ((a : ℂ) * e4) hy), hr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hs (div_pos ha sqrt2_pos)]
  rw [one_div_div, Real.div_rpow sqrt2_pos.le ha.le, Real.rpow_neg ha.le]
  ring

/-- **S2 for `Re s > 1`.** -/
theorem mellin_identity_gt1 (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    exp (((π / 4 : ℝ) : ℂ) * I * s) * mellin (fN N) s
      = Gamma s * (riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)
          - ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1)) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : 0 < (s - 1).re := by simp; linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set F : ℕ → ℝ → ℂ := fun k y => RSMellin.kern s ((((N + 1 + k : ℕ) : ℝ) : ℂ) * e4) y with hF
  set B : ℝ → ℂ := fun y => e4⁻¹ * RSMellin.kern (s - 1) (((N : ℝ) : ℂ) * e4) y with hB
  have hrpos : ∀ k : ℕ, (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ) := fun k => by positivity
  have hre_r : ∀ a : ℝ, 0 < a → 0 < ((a : ℂ) * e4).re := fun a ha => by
    rw [Complex.re_ofReal_mul, e4_re]; exact mul_pos ha (by positivity)
  have hFint : ∀ k, IntegrableOn (F k) (Ioi 0) := fun k =>
    RSMellin.integrableOn_kern hs0 (hre_r _ (hrpos k))
  have hBint : IntegrableOn B (Ioi 0) :=
    (RSMellin.integrableOn_kern hs1 (hre_r _ hNpos)).const_mul _
  have hsplit : EqOn (fun y : ℝ => (y : ℂ) ^ (s - 1) • fN N y) (fun y => (∑' k, F k y) - B y) (Ioi 0) :=
    fun y hy => integrand_split N s hy
  have hmc : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (s - 1) • fN N y) (Ioi 0) := mellinConvergent_fN N hN hs0
  have hSint : IntegrableOn (fun y => ∑' k, F k y) (Ioi 0) := by
    refine (hmc.add hBint).congr_fun (fun y hy => ?_) measurableSet_Ioi
    have h1 := hsplit hy
    simp only at h1
    simp only [Pi.add_apply]; rw [h1]; ring
  have hsum : Summable fun k => ∫ y in Ioi (0 : ℝ), ‖F k y‖ := by
    have e : (fun k => ∫ y in Ioi (0 : ℝ), ‖F k y‖)
        = fun k : ℕ => (Real.sqrt 2) ^ s.re * Real.Gamma s.re * ((k + (N + 1) : ℕ) : ℝ) ^ (-s.re) := by
      funext k
      rw [hF]; simp only
      rw [norm_kern_integral hs0 (hrpos k)]
      have : (N + 1 + k : ℕ) = (k + (N + 1) : ℕ) := by ring
      rw [this]; ring
    rw [e]
    apply Summable.mul_left
    exact (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-s.re)) (N + 1)).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
  have hT : ∫ y in Ioi (0 : ℝ), ∑' k, F k y = ∑' k, ∫ y in Ioi (0 : ℝ), F k y :=
    (integral_tsum_of_summable_integral_norm hFint hsum).symm
  have hval : ∀ k : ℕ, ∫ y in Ioi (0 : ℝ), F k y
      = (((N + 1 + k : ℕ) : ℝ) : ℂ) ^ (-s) * exp (-(((π / 4 : ℝ) : ℂ) * I * s)) * Gamma s := fun k =>
    lap_n s hs0 (hrpos k)
  have hBval : ∫ y in Ioi (0 : ℝ), B y
      = e4⁻¹ * (((N : ℝ) : ℂ) ^ (-(s - 1)) * exp (-(((π / 4 : ℝ) : ℂ) * I * (s - 1))) * Gamma (s - 1)) := by
    rw [hB, integral_const_mul]; congr 1; exact lap_n (s - 1) hs1 hNpos
  have hmel : mellin (fN N) s = (∑' k, ∫ y in Ioi (0 : ℝ), F k y) - ∫ y in Ioi (0 : ℝ), B y := by
    unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_sub hSint hBint, hT]
  rw [hmel, hBval]
  simp_rw [hval]
  rw [tsum_mul_right, tsum_mul_right, ← zeta_tail N hs]
  have hG : Gamma s = (s - 1) * Gamma (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by ring]
    exact Complex.Gamma_add_one _ (by intro h; rw [h] at hs1; simp at hs1)
  have hs1' : s - 1 ≠ 0 := by intro h; rw [h] at hs1; simp at hs1
  have hq : exp (((π / 4 : ℝ) : ℂ) * I) = e4 := exp_quarter
  have hE : exp (((π / 4 : ℝ) : ℂ) * I * s) * exp (-(((π / 4 : ℝ) : ℂ) * I * s)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hE2 : exp (((π / 4 : ℝ) : ℂ) * I * s) * e4⁻¹ * exp (-(((π / 4 : ℝ) : ℂ) * I * (s - 1))) = 1 := by
    rw [← hq, mul_assoc, mul_comm (exp _)⁻¹, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_neg,
      ← Complex.exp_add]
    simp; ring_nf; simp
  have hNs : ((N : ℝ) : ℂ) ^ (-(s - 1)) = ((N : ℝ) : ℂ) ^ (1 - s) := by ring_nf
  rw [hNs, hG]
  field_simp
  linear_combination (Gamma (s - 1) * (s - 1) * (riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))) * hE
    - (Gamma (s - 1) * ((N : ℝ) : ℂ) ^ (1 - s)) * hE2

#print axioms mellin_identity_gt1

/-- **S2.** For `0 < Re s` and `0 < Im s`: `e^{iπs/4}·M[h(e4·)](s) = Γ(s)(ζ(s) − Σ_{n≤N} n^{−s} − N^{1−s}/(s−1))`. -/
theorem mellin_identity (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (ht : 0 < s.im) :
    exp (((π / 4 : ℝ) : ℂ) * I * s) * mellin (fN N) s
      = Gamma s * (riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)
          - ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1)) := by
  set U : Set ℂ := {z | 0 < z.re ∧ 0 < z.im} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hne1 : ∀ z ∈ U, z ≠ 1 := fun z hz h => by
    have := hz.2; rw [h] at this; simp at this
  have hGam : ∀ z ∈ U, ∀ m : ℕ, z ≠ -m := fun z hz m h => by
    have := hz.1; rw [h] at this; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hN0 : ((N : ℝ) : ℂ) ≠ 0 := by norm_cast; omega
  have hf : AnalyticOnNhd ℂ (fun z => exp (((π / 4 : ℝ) : ℂ) * I * z) * mellin (fN N) z) U :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (((differentiableAt_id.const_mul _).cexp).mul
        (differentiableAt_mellin_fN N hN hz.1)).differentiableWithinAt) hUo
  have hg : AnalyticOnNhd ℂ (fun z => Gamma z * (riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)
      - ((N : ℝ) : ℂ) ^ (1 - z) / (z - 1))) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    apply DifferentiableAt.differentiableWithinAt
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (hne1 z hz)
    have hz0 : -z ≠ 0 := by
      intro h; have := hz.1; rw [neg_eq_zero.mp h] at this; simp at this
    apply (Complex.differentiableAt_Gamma z (hGam z hz)).mul
    apply DifferentiableAt.sub
    · apply DifferentiableAt.sub (differentiableAt_riemannZeta (hne1 z hz))
      apply DifferentiableAt.fun_sum
      intro n _
      exact (differentiableAt_id.neg).const_cpow (Or.inr hz0)
    · have h1 : DifferentiableAt ℂ (fun z : ℂ => ((N : ℝ) : ℂ) ^ (1 - z)) z :=
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hN0)
      have h2 : DifferentiableAt ℂ (fun z : ℂ => z - 1) z := differentiableAt_id.sub_const 1
      exact h1.div h2 hz1
  have hz0 : (2 + I : ℂ) ∈ U := by simp [hU]
  have hev : (fun z => exp (((π / 4 : ℝ) : ℂ) * I * z) * mellin (fN N) z)
      =ᶠ[𝓝 (2 + I)] (fun z => Gamma z * (riemannZeta z - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)
        - ((N : ℝ) : ℂ) ^ (1 - z) / (z - 1))) := by
    have hm : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 + I) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hm] with z hz
    exact mellin_identity_gt1 N hN hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc hz0 hev ⟨hs, ht⟩

#print axioms mellin_identity

end

end RSCZeta
