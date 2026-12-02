/-
BandPoint18 — a test of the objects at one point: the truncation of band 1 with its rounding term at height 18.
Block T9 of `lean_stage3/design/table_to_proof.md`, design slug
`table_to_proof.md#t9`. 2026-12-01.

  cos_theta_18                 ⊢ 7/10 ≤ cos (phaseTheta 18)
  roundTerm_one_18_pos         ⊢ 0 < roundTerm 1 18
  one_le_abs_zTrunc_one_18     ⊢ 1 ≤ |zTrunc 1 18|

The sizes. In band 1 the main sum is `2 · cos (phaseTheta 18)`. The tree's ball `SignData.p18_zeta` and the sign
`SignData.sign_18` give the phase through `BandPolar.gammaR_polar`: `Re ζ ≥ 2`, `‖ζ‖ ≤ 11/4`, so the cosine is at
least `8/11 > 7/10`. The rounding at 18 lies in `(1/4, 3/4)`, where both cosines of `c0` are negative.

This is one point of one band. Its phase comes from a certified ball, which is per point. It is a test of the
objects and proves no part of the statement for every `M`.

What the next slice needs: nothing from this module; the bound for every `M` is `BandExtrema`'s.

Pinned: one_le_abs_zTrunc_one_18.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.BandPolar
import Stage3.SignDataPt18

namespace BandPoint18

open Complex

noncomputable section

/-- **The phase at height 18.** From the tree's ball for zeta at height 18 and the sign of the completed zeta there. -/
theorem cos_theta_18 : (7 / 10 : ℝ) ≤ Real.cos (Stage3.phaseTheta 18) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Stage3.phaseTheta 18 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = riemannZeta (1 / 2 + ((18 : ℝ) : ℂ) * I) := ⟨_, rfl⟩
  have hpos := (LevinsonLine.line_facts 18).2.2
  have hg : 0 < ‖Gammaℝ (1 / 2 + ((18 : ℝ) : ℂ) * I)‖ :=
    norm_pos_iff.mpr (Gammaℝ_ne_zero_of_re_pos hpos)
  have hΛ : completedRiemannZeta (1 / 2 + ((18 : ℝ) : ℂ) * I)
      = (‖Gammaℝ (1 / 2 + ((18 : ℝ) : ℂ) * I)‖ : ℂ) * (exp (I * (θ : ℂ)) * z) := by
    rw [Stage3.completed_eq_gammaR_mul_zeta' hpos, hθ, hz]
    conv_lhs => rw [BandPolar.gammaR_polar 18]
    rw [mul_assoc]
  have him : (exp (I * (θ : ℂ)) * z).im = 0 := by
    have h := HardyZ.xi_line_real 18
    rw [hΛ, Complex.im_ofReal_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hg.ne'
  have hre : 0 < (exp (I * (θ : ℂ)) * z).re := by
    have h := SignData.sign_18
    have e : SignData.lineS 18 = 1 / 2 + ((18 : ℝ) : ℂ) * I := rfl
    rw [e, hΛ, Complex.re_ofReal_mul] at h
    exact (mul_pos_iff_of_pos_left hg).mp h
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (exp (I * (θ : ℂ)) * z).re := ⟨_, rfl⟩
  have hw : exp (I * (θ : ℂ)) * z = (r : ℂ) := by
    apply Complex.ext
    · simp [hr]
    · simp [him]
  have hr0 : 0 < r := by rw [hr]; exact hre
  have hE : exp (-(I * (θ : ℂ))) * exp (I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hzr : z = exp (-(I * (θ : ℂ))) * (r : ℂ) := by
    rw [← hw, ← mul_assoc, hE, one_mul]
  have hexp : -(I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
  have hzre : z.re = Real.cos θ * r := by
    rw [hzr, Complex.re_mul_ofReal, hexp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hznorm : ‖z‖ = r := by
    rw [hzr, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
  have hball := SignData.p18_zeta
  have e : SignData.lineS 18 = 1 / 2 + ((18 : ℝ) : ℂ) * I := rfl
  rw [e, ← hz] at hball
  have hRe : (2 : ℝ) ≤ z.re := by
    have h1 := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hball)).1
    rw [Complex.sub_re, SignData.cx_re] at h1
    linarith
  have hN : r ≤ 11 / 4 := by
    have hc : ‖SignData.cx (2.341386472951516414253823092853) (-0.190099253329220454011483517665)‖
        ≤ 51 / 20 := by
      refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
      rw [SignData.cx_re, SignData.cx_im, abs_of_pos (by norm_num), abs_of_neg (by norm_num)]
      norm_num
    have h2 : ‖z‖ ≤ ‖z - SignData.cx (2.341386472951516414253823092853)
        (-0.190099253329220454011483517665)‖
        + ‖SignData.cx (2.341386472951516414253823092853) (-0.190099253329220454011483517665)‖ := by
      have := norm_add_le (z - SignData.cx (2.341386472951516414253823092853)
        (-0.190099253329220454011483517665))
        (SignData.cx (2.341386472951516414253823092853) (-0.190099253329220454011483517665))
      rwa [sub_add_cancel] at this
    rw [← hznorm]
    linarith
  rw [← hθ]
  by_contra hcon
  have hlt : Real.cos θ < 7 / 10 := not_le.mp hcon
  have h3 : Real.cos θ * r ≤ 7 / 10 * r := mul_le_mul_of_nonneg_right hlt.le hr0.le
  nlinarith

/-- **The rounding term at height 18 is positive.** -/
theorem roundTerm_one_18_pos : 0 < BandTrunc.roundTerm 1 18 := by
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_lt_four
  have hπ0 := Real.pi_pos
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (18 / (2 * Real.pi)) := ⟨_, rfl⟩
  have hs1 : 5 / 4 < s := by
    rw [hs, Real.lt_sqrt (by norm_num), lt_div_iff₀ (by positivity)]
    nlinarith
  have hs2 : s < 7 / 4 := by
    rw [hs, Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]
    nlinarith
  have hden : Real.cos (2 * Real.pi * (s - 1)) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
  have hnum : Real.cos (2 * Real.pi * ((s - 1) ^ 2 - (s - 1) - 1 / 16)) < 0 := by
    have e : 2 * Real.pi * ((s - 1) ^ 2 - (s - 1) - 1 / 16)
        = -(2 * Real.pi * ((s - 1) - (s - 1) ^ 2 + 1 / 16)) := by ring
    rw [e, Real.cos_neg]
    have hq : 3 / 16 < (s - 1) - (s - 1) ^ 2 := by nlinarith
    have hq2 : (s - 1) - (s - 1) ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 - 1 / 2)]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
  unfold BandTrunc.roundTerm BandTrunc.c0 BandTrunc.roundP
  rw [← hs]
  have h1 : ((-1 : ℝ)) ^ (1 + 1) = 1 := by norm_num
  have hrp : 0 < (18 / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  rw [h1, one_mul, Nat.cast_one]
  exact mul_pos hrp (div_pos_of_neg_of_neg hnum hden)

/-- **The truncation with its rounding term at height 18, in band 1, has size at least 1.** -/
theorem one_le_abs_zTrunc_one_18 : 1 ≤ |BandTrunc.zTrunc 1 18| := by
  have hc := cos_theta_18
  have hr := roundTerm_one_18_pos
  have hm : BandTrunc.mainSum 1 18 = 2 * Real.cos (Stage3.phaseTheta 18) := by
    simp [BandTrunc.mainSum]
  have h : 1 ≤ BandTrunc.zTrunc 1 18 := by
    unfold BandTrunc.zTrunc
    rw [hm]
    linarith
  exact le_trans h (le_abs_self _)

/-- info: 'BandPoint18.one_le_abs_zTrunc_one_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_le_abs_zTrunc_one_18

end

end BandPoint18
