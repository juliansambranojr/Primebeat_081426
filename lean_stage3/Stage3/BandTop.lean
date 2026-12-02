/-
BandTop — the top term of the main sum at the bottom of its band, for every M: its cosine from the tree's Stirling
series, and its cancellation against the rounding term.
Block T14 of `lean_stage3/design/table_to_proof.md`, design slug
`table_to_proof.md#t14`. 2026-12-01.

  exp_phaseTheta        ⊢ exp(i·phaseTheta t) = exp(i·(Im logG(1/4 + it/2) − (t/2)·log π))
  cos_phaseTheta_sub    ⊢ cos(phaseTheta t − x) = cos(Im logG(1/4 + it/2) − (t/2)·log π − x)
  im_stirMain3          0 < t ⊢ Im of the Stirling main part at 1/4 + it/2, written out
  log_one_sub_bounds    0 ≤ y ≤ 1/2 ⊢ |Re log(1 − iy)| ≤ y², |Im log(1 − iy) + y| ≤ y²
  abs_sig3_le           1 ≤ t ⊢ |sig3 t| ≤ (1/4)/t
  top_term_cos          1 ≤ M ⊢ ∃ E, |E| ≤ 1/bandLo M ∧
                          cos(phaseTheta (bandLo M) − bandLo M·log M) = (−1)^M·cos(π/8 − E)
  top_plus_round        1 ≤ M ⊢ the term n = M of the main sum plus the rounding term, at bandLo M,
                          = (−1)^M·M^(−1/2)·(2·cos(π/8 − E) − cos(π/8))
  zTrunc_bandLo_split   ⊢ zTrunc (k+1) at bandLo (k+1) = the main sum over n ≤ k + that number
  bracket_pos           1 ≤ M, |E| ≤ 1/bandLo M ⊢ 0 < 2·cos(π/8 − E) − cos(π/8)

The sizes. The error `E` is `(t/2)·Re log(1 − iy) − Im log(1 − iy)/4 + sig3 t + ε` with `y = 1/(2t)`, `t = 2π·M²`, and
`ε` the remainder of `StirlingSeries.im_logG_ball`. Its four parts are at most `1/8`, `3/16`, `1/4` and `2/5` over `t`,
together `77/80` over `t`, so `|E| ≤ 1/t`. No factor that grows with `M` is lost; the bound shrinks like `1/M²`.

The integers are used twice. `t/2π = M²` exactly, so `(t/2)·log(t/2) − (t/2)·log π − t·log M = 0`. And `M²` has the
parity of `M`, so `cos(x + M²·π) = (−1)^M·cos x`.

OPEN: `0 < |zTrunc (k+1) (bandLo (k+1))|`. After `zTrunc_bandLo_split` the goal holds the main sum over `n` from 1 to
`k` at the one height `2π·(k+1)²` against the number `(−1)^(k+1)·(k+1)^(−1/2)·(2·cos(π/8 − E) − cos(π/8))`.

What the next slice needs: the main sum over `n ≤ M − 1` at `2π·M²`, with its signs.

Pinned: cos_phaseTheta_sub, top_term_cos, top_plus_round, zTrunc_bandLo_split, bracket_pos.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.BandEnds
import Stage3.BandPolar
import Stage3.StirlingSeriesPhase

namespace BandTop

open Complex BandTrunc SignData StirlingSeries

noncomputable section


/-- STEP 1. The tree's phase is the imaginary part of `log Γ(1/4 + it/2)` less `(t/2)·log π`, up to turns:
the two have the same exponential. -/
theorem exp_phaseTheta (t : ℝ) :
    exp (I * (Stage3.phaseTheta t : ℂ))
      = exp (I * (((Stirling.logG (zz t)).im - t / 2 * Real.log Real.pi : ℝ) : ℂ)) := by
  have hz : 0 < (zz t).re := by rw [zz_re]; norm_num
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = -(Real.log Real.pi : ℂ) / 2 * (1 / 2 + (t : ℂ) * I) + Stirling.logG (zz t) :=
    ⟨_, rfl⟩
  have hΓ : Gammaℝ (1 / 2 + (t : ℂ) * I) = exp w := by
    rw [Stage3.gammaR_eq_exp_mul, hw, Complex.exp_add, Stirling.exp_logG hz]
    have e : (1 / 2 + (t : ℂ) * I) / 2 = zz t := lineS_div_two t
    rw [e]
  have hpol := BandPolar.gammaR_polar t
  rw [hΓ, Complex.norm_exp] at hpol
  have hwim : w.im = (Stirling.logG (zz t)).im - t / 2 * Real.log Real.pi := by
    rw [hw]
    simp [Complex.add_im, Complex.mul_im]
    ring
  have hsplit : w = ((w.re : ℝ) : ℂ) + I * ((w.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have h1 : exp w = ((Real.exp w.re : ℝ) : ℂ) * exp (I * ((w.im : ℝ) : ℂ)) := by
    conv_lhs => rw [hsplit]
    rw [Complex.exp_add, Complex.ofReal_exp]
  rw [h1] at hpol
  have hne : ((Real.exp w.re : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos w.re).ne'
  have := mul_left_cancel₀ hne hpol
  rw [← this, hwim]

/-- STEP 2. So a cosine of the phase less any real `x` can be read from `log Γ`. -/
theorem cos_phaseTheta_sub (t x : ℝ) :
    Real.cos (Stage3.phaseTheta t - x)
      = Real.cos ((Stirling.logG (zz t)).im - t / 2 * Real.log Real.pi - x) := by
  have h := exp_phaseTheta t
  have e1 : exp (((Stage3.phaseTheta t - x : ℝ) : ℂ) * I)
      = exp (I * (Stage3.phaseTheta t : ℂ)) * exp (-((x : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : exp ((((Stirling.logG (zz t)).im - t / 2 * Real.log Real.pi - x : ℝ) : ℂ) * I)
      = exp (I * (((Stirling.logG (zz t)).im - t / 2 * Real.log Real.pi : ℝ) : ℂ)) * exp (-((x : ℂ) * I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h3 : exp (((Stage3.phaseTheta t - x : ℝ) : ℂ) * I)
      = exp ((((Stirling.logG (zz t)).im - t / 2 * Real.log Real.pi - x : ℝ) : ℂ) * I) := by
    rw [e1, e2, h]
  have h4 := congrArg Complex.re h3
  rwa [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h4

/-- STEP 3. The imaginary part of the Stirling main part at `1/4 + it/2`, written out, `t > 0`. -/
theorem im_stirMain3 {t : ℝ} (ht : 0 < t) :
    (stirMain 3 (zz t)).im
      = t / 2 * (Real.log (t / 2) + (log (1 + cx 0 (-(1 / (2 * t))))).re)
        - (Real.pi / 2 + (log (1 + cx 0 (-(1 / (2 * t))))).im) / 4 - t / 2 + sig3 t := by
  unfold stirMain
  rw [Complex.add_im, Complex.sub_im, stirSum3_im, log_zz_eq ht, Complex.mul_im]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, zz_re, zz_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  norm_num
  ring

/-- STEP 4. The logarithm in the Stirling main part is small: for `0 ≤ y ≤ 1/2`,
`|Re log(1 − iy)| ≤ y²` and `|Im log(1 − iy) + y| ≤ y²`. -/
theorem log_one_sub_bounds {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    |(log (1 + cx 0 (-y))).re| ≤ y ^ 2 ∧ |(log (1 + cx 0 (-y))).im + y| ≤ y ^ 2 := by
  have hn : ‖cx 0 (-y)‖ = y := by
    have : cx 0 (-y) = ((-y : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [cx]
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hy]
  have h := Complex.norm_log_one_add_sub_self_le (z := cx 0 (-y)) (by rw [hn]; linarith)
  rw [hn] at h
  have hb : y ^ 2 * (1 - y)⁻¹ / 2 ≤ y ^ 2 := by
    have h1 : (1 - y)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [sq_nonneg y]
  have hre := (Complex.abs_re_le_norm (log (1 + cx 0 (-y)) - cx 0 (-y))).trans (h.trans hb)
  have him := (Complex.abs_im_le_norm (log (1 + cx 0 (-y)) - cx 0 (-y))).trans (h.trans hb)
  rw [Complex.sub_re, cx_re, sub_zero] at hre
  rw [Complex.sub_im, cx_im, sub_neg_eq_add] at him
  exact ⟨hre, him⟩

/-- STEP 5. The Stirling correction is small: `|sig3 t| ≤ (1/4)/t` for `t ≥ 1`. -/
theorem abs_sig3_le {t : ℝ} (ht : 1 ≤ t) : |sig3 t| ≤ 1 / 4 / t := by
  have ht0 : 0 < t := by linarith
  have hz : t / 2 ≤ ‖zz t‖ := by
    have := norm_zz_ge t
    rwa [abs_of_pos ht0] at this
  have hz0 : 0 < ‖zz t‖ := lt_of_lt_of_le (by positivity) hz
  have hinv : ‖zz t‖⁻¹ ≤ 2 / t := by
    rw [inv_le_comm₀ hz0 (by positivity)]
    have : (2 / t)⁻¹ = t / 2 := by field_simp
    rw [this]; exact hz
  have h2t : 2 / t ≤ 2 := by
    rw [div_le_iff₀ ht0]; linarith
  have hinv3 : (‖zz t‖ ^ 3)⁻¹ ≤ 8 / t := by
    rw [← inv_pow]
    have h3 : ‖zz t‖⁻¹ ^ 3 ≤ (2 / t) ^ 3 := pow_le_pow_left₀ (inv_nonneg.mpr hz0.le) hinv 3
    have h4 : (2 / t) ^ 3 ≤ 8 / t := by
      have e : (2 / t) ^ 3 = (2 / t) * ((2 / t) * (2 / t)) := by ring
      have h5 : (2 / t) * (2 / t) ≤ 4 := by nlinarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) ht0.le]
      have e2 : (8 : ℝ) / t = (2 / t) * 4 := by ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_left h5 (div_nonneg (by norm_num) ht0.le)
    exact h3.trans h4
  rw [← stirSum3_im, stirSum3_eq]
  refine (Complex.abs_im_le_norm _).trans ?_
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow]
  have e1 : ‖(1 / 12 : ℂ)‖ = 1 / 12 := by norm_num
  have e2 : ‖(1 / 360 : ℂ)‖ = 1 / 360 := by norm_num
  rw [e1, e2]
  have hfin : (1 : ℝ) / 12 * (2 / t) + 1 / 360 * (8 / t) ≤ 1 / 4 / t := by
    have e : (1 : ℝ) / 12 * (2 / t) + 1 / 360 * (8 / t) = (17 / 90) / t := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by norm_num) ht0.le
  nlinarith [hinv, hinv3]

/-- **THE STEP, with `M` free.** The top term of the main sum at the bottom of band `M`:
its cosine is `(−1)^M·cos(π/8 − E)` with `|E| ≤ 1 / (2π·M²)`. -/
theorem top_term_cos (M : ℕ) (hM : 1 ≤ M) :
    ∃ E : ℝ, |E| ≤ 1 / bandLo M ∧
      Real.cos (Stage3.phaseTheta (bandLo M) - bandLo M * Real.log M)
        = (-1 : ℝ) ^ M * Real.cos (Real.pi / 8 - E) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = bandLo M := ⟨_, rfl⟩
  have ht2 : t / 2 = Real.pi * (M : ℝ) ^ 2 := by rw [htd]; unfold bandLo; ring
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    nlinarith [Real.pi_gt_three]
  have ht0 : 0 < t := by linarith
  have hlog : Real.log (t / 2) = Real.log Real.pi + 2 * Real.log M := by
    rw [ht2, Real.log_mul Real.pi_pos.ne' (by positivity), Real.log_pow]
    push_cast; ring
  obtain ⟨y, hyd⟩ : ∃ y : ℝ, y = 1 / (2 * t) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hyd]; positivity
  have hy1 : y ≤ 1 / 2 := by
    rw [hyd, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hyt : y * t = 1 / 2 := by rw [hyd]; field_simp
  obtain ⟨hLre, hLim⟩ := log_one_sub_bounds hy0 hy1
  obtain ⟨Lre, hLred⟩ : ∃ a : ℝ, a = (log (1 + cx 0 (-y))).re := ⟨_, rfl⟩
  obtain ⟨Lim, hLimd⟩ : ∃ a : ℝ, a = (log (1 + cx 0 (-y))).im := ⟨_, rfl⟩
  rw [← hLred] at hLre
  rw [← hLimd] at hLim
  have him := im_stirMain3 ht0
  rw [← hyd, ← hLred, ← hLimd] at him
  have hball := im_logG_ball (t := t) (by rw [abs_of_pos ht0]; exact ht1)
  rw [abs_of_pos ht0] at hball
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = (Stirling.logG (zz t)).im - (stirMain 3 (zz t)).im := ⟨_, rfl⟩
  rw [← hεd] at hball
  have hsig := abs_sig3_le ht1
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = t / 2 * Lre - Lim / 4 + sig3 t + ε := ⟨_, rfl⟩
  refine ⟨E, ?_, ?_⟩
  · -- the size of E
    rw [← htd]
    have hy2 : y ^ 2 ≤ y / 2 := by nlinarith
    have b1 : |t / 2 * Lre| ≤ 1 / 8 / t := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t / 2)]
      have : t / 2 * y ^ 2 = 1 / 8 / t := by
        rw [hyd]; field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hLre (by positivity : (0 : ℝ) ≤ t / 2)]
    have b2 : |Lim / 4| ≤ 3 / 16 / t := by
      have hLa : |Lim| ≤ y + y ^ 2 := by
        have := abs_sub_abs_le_abs_sub Lim (-y)
        rw [sub_neg_eq_add, abs_neg, abs_of_nonneg hy0] at this
        linarith
      have h3 : y + y ^ 2 ≤ 3 / 4 / t := by
        have hyv : y = 1 / 2 / t := by rw [hyd]; field_simp
        have : y / 2 = 1 / 4 / t := by rw [hyv]; ring
        rw [hyv] at hy2 ⊢
        have : (1 : ℝ) / 2 / t + 1 / 2 / t / 2 = 3 / 4 / t := by ring
        linarith
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have : (3 : ℝ) / 16 / t = 3 / 4 / t / 4 := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (hLa.trans h3) (by norm_num)
    have b4 : |ε| ≤ 2 / 5 / t := by
      refine hball.trans ?_
      have ht3 : t ≤ t ^ 3 := by nlinarith [sq_nonneg t, mul_pos ht0 ht0]
      exact div_le_div_of_nonneg_left (by norm_num) ht0 ht3
    have hsum : |E| ≤ 1 / 8 / t + 3 / 16 / t + 1 / 4 / t + 2 / 5 / t := by
      rw [hEd]
      have t1 := abs_add_le (t / 2 * Lre - Lim / 4 + sig3 t) ε
      have t2 := abs_add_le (t / 2 * Lre - Lim / 4) (sig3 t)
      have t3 := abs_sub (t / 2 * Lre) (Lim / 4)
      linarith
    have hfin : (1 : ℝ) / 8 / t + 3 / 16 / t + 1 / 4 / t + 2 / 5 / t ≤ 1 / t := by
      have e : (1 : ℝ) / 8 / t + 3 / 16 / t + 1 / 4 / t + 2 / 5 / t = (77 / 80) / t := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (by norm_num) ht0.le
    exact hsum.trans hfin
  · -- the cosine
    rw [← htd, cos_phaseTheta_sub]
    have hG : (Stirling.logG (zz t)).im = (stirMain 3 (zz t)).im + ε := by rw [hεd]; ring
    have harg : (Stirling.logG (zz t)).im - t / 2 * Real.log Real.pi - t * Real.log M
        = -((Real.pi / 8 - E) + ((M ^ 2 : ℕ) : ℝ) * Real.pi) := by
      rw [hG, him, hEd]
      push_cast
      linear_combination (t / 2) * hlog - ht2
    rw [harg, Real.cos_neg, Real.cos_add_nat_mul_pi]
    have hpar : (-1 : ℝ) ^ (M ^ 2) = (-1) ^ M := by
      rw [neg_one_pow_eq_pow_mod_two (n := M ^ 2), neg_one_pow_eq_pow_mod_two (n := M), Nat.pow_mod]
      rcases Nat.mod_two_eq_zero_or_one M with h | h <;> simp [h]
    rw [hpar]

/-- **The top term and the rounding term, joined, for every `M ≥ 1`.** At the bottom of band `M` the term `n = M`
of the main sum plus the rounding term is `(−1)^M·M^(−1/2)·(2·cos(π/8 − E) − cos(π/8))`. -/
theorem top_plus_round (M : ℕ) (hM : 1 ≤ M) :
    ∃ E : ℝ, |E| ≤ 1 / bandLo M ∧
      2 * ((M : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta (bandLo M) - bandLo M * Real.log M))
          + roundTerm M (bandLo M)
        = (-1 : ℝ) ^ M * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.cos (Real.pi / 8 - E) - Real.cos (Real.pi / 8)) := by
  obtain ⟨E, hE, hcos⟩ := top_term_cos M hM
  refine ⟨E, hE, ?_⟩
  rw [BandEnds.roundTerm_bandLo M hM, hcos, pow_succ]
  ring

/-- **`zTrunc` at the bottom of band `k + 1`, with its top term and rounding term joined.** -/
theorem zTrunc_bandLo_split (k : ℕ) :
    ∃ E : ℝ, |E| ≤ 1 / bandLo (k + 1) ∧
      zTrunc (k + 1) (bandLo (k + 1))
        = 2 * ∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ (-(1 / 2 : ℝ))
            * Real.cos (Stage3.phaseTheta (bandLo (k + 1)) - bandLo (k + 1) * Real.log n)
          + (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
            * (2 * Real.cos (Real.pi / 8 - E) - Real.cos (Real.pi / 8)) := by
  obtain ⟨E, hE, h⟩ := top_plus_round (k + 1) (by omega)
  refine ⟨E, hE, ?_⟩
  unfold zTrunc mainSum
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, add_assoc, h]

/-- The number left at the bottom of band `M` has a sign: for `M ≥ 1` and `|E| ≤ 1/bandLo M`,
`2·cos(π/8 − E) − cos(π/8)` is positive. `M ≥ 1` gives `bandLo M ≥ 2π`, so `|π/8 − E| < π/3`
and the cosine is above `1/2`. -/
theorem bracket_pos (M : ℕ) (hM : 1 ≤ M) (E : ℝ) (hE : |E| ≤ 1 / bandLo M) :
    0 < 2 * Real.cos (Real.pi / 8 - E) - Real.cos (Real.pi / 8) := by
  have hpi := Real.pi_gt_three
  have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hsq : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM'
  have hlo : 2 * Real.pi ≤ bandLo M := by
    unfold bandLo; nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hE' : |E| ≤ 1 / (2 * Real.pi) := hE.trans (one_div_le_one_div_of_le (by positivity) hlo)
  have h6 : 1 / (2 * Real.pi) < 1 / 6 := by
    rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
  have habs : |Real.pi / 8 - E| < Real.pi / 3 := by
    rw [abs_lt]; obtain ⟨h1, h2⟩ := abs_le.mp hE'; constructor <;> linarith
  have hcos : 1 / 2 < Real.cos (Real.pi / 8 - E) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs
  linarith [Real.cos_le_one (Real.pi / 8)]

/-- info: 'BandTop.cos_phaseTheta_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cos_phaseTheta_sub

/-- info: 'BandTop.top_term_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms top_term_cos

/-- info: 'BandTop.top_plus_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms top_plus_round

/-- info: 'BandTop.zTrunc_bandLo_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zTrunc_bandLo_split

/-- info: 'BandTop.bracket_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bracket_pos

end

end BandTop
