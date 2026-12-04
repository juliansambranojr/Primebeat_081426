import Mathlib
import RSCSecond
import RSCPhase
import RSFinal

/-!
RSCFinal2 — stage S6 of `lean_stage3/design/rs_correction.md`: the Riemann–Siegel bound with the rounding
term kept.

* `residue_line`: the residues of the rectangle, turned by `e^{iθ}/Γ(s)`, are the short mirror sum times
  `e^{−iθ}(1 + e^{iπs})`.
* `band_le`: for `N ≥ 1`, `t ≥ 1`, `cos 2πp ≠ 0`, the line value less the rounding term is at most `Bnew N t`.
* `E`: the smaller of `RSFinal.E` and `‖Γℝ‖·Bnew` where the conditions hold, else `RSFinal.E`.
* `rsBound`: `BandAssembly.StmtRSBound E`, proved without RH.
-/

namespace RSCFinal2

open Complex Set Filter Topology MeasureTheory RSCMordell RSCZeta RSCRect RSCCancel RSCSaddle RSCSecond
open scoped Real

noncomputable section

/-- The second-order term `∫ Φ1·e4·nd`, kept as a complex number. -/
def C1 (N : ℕ) (t : ℝ) : ℂ := ∫ x : ℝ, Phi1 t (uof N t x) * (e4 * nd N t x)

/-- The remainder integrals of the top line past second order. -/
def I2 (N : ℕ) (t : ℝ) : ℝ :=
  (∫ x in Ioi (0 : ℝ), ‖exp (Phi t (uof N t x)) - 1 - Phi1 t (uof N t x)‖ * ‖nd N t x‖)
    + ∫ x in Iic (0 : ℝ), ‖1 + Phi1 t (uof N t x)‖ * ‖nd N t x‖

/-- The left side of the rectangle. -/
def Lft (N : ℕ) (t : ℝ) : ℝ := ∫ y in (0 : ℝ)..cH N, ‖g N (sL t) (((0 : ℝ) : ℂ) + (y : ℂ) * I)‖

/-- The boundary term of the cancellation. -/
def bd (N : ℕ) (t : ℝ) : ℂ :=
  (q0 N (sL t) (((0 : ℝ) : ℂ) + (cH N : ℂ) * I)
      + N * e4 * (I • ∫ y in (0 : ℝ)..cH N, q0 N (sL t) (((0 : ℝ) : ℂ) + (y : ℂ) * I)))
    / (e4 * (sL t - 1))

/-- **The new bound on `|Re(e^{iθ}W) − roundTerm|`.** -/
def Bnew (N : ℕ) (t : ℝ) : ℝ :=
  |BandTrunc.roundTerm N t| * (1 / t + ‖exp (π * I * sL t)‖)
    + (‖Pf N t‖ * (‖C1 N t‖ + I2 N t) + ‖exp (((π / 4 : ℝ) : ℂ) * I * sL t)‖ * (Lft N t + ‖bd N t‖))
      / ‖Gamma (sL t)‖
    + ‖exp (π * I * sL t)‖ * ‖∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (sL t - 1)‖

/-- One residue, turned: `2cos(πs/2)(2π)^{−s}·e^{iπs/4}·2πi·w_m^{s−1}/e4 = (1 + e^{iπs})·m^{s−1}`. -/
theorem residue_term (t : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    2 * Complex.cos (Real.pi * sL t / 2) * (2 * Real.pi : ℂ) ^ (-sL t)
        * exp (((π / 4 : ℝ) : ℂ) * I * sL t) * (2 * π * I) * (wp m ^ (sL t - 1) / e4)
      = (1 + exp (Real.pi * I * sL t)) * (m : ℂ) ^ (sL t - 1) := by
  set s := sL t with hs
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hw : wp m = (((2 * π * m : ℝ)) : ℂ) * e4 := by
    unfold wp stp e4
    push_cast
    field_simp
    linear_combination ((m : ℂ) * (1 + I)) * sqrt2_sq
  have hc0 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2π.ne'
  have hsplit : ((2 * π * m : ℝ) : ℂ) ^ (s - 1) = (2 * Real.pi : ℂ) ^ s / (2 * Real.pi : ℂ) * (m : ℂ) ^ (s - 1) := by
    rw [show (2 * π * m : ℝ) = (2 * π) * m by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg h2π.le hmR.le, Complex.ofReal_natCast]
    push_cast
    rw [Complex.cpow_sub _ _ hc0, Complex.cpow_one]
  rw [hw, real_mul_e4_cpow (by positivity), hsplit, Complex.cpow_neg, e4_cpow]
  set A := exp (((π / 4 : ℝ) : ℂ) * I * s) with hA
  have hA0 : A ≠ 0 := Complex.exp_ne_zero _
  have hcos : 2 * Complex.cos (Real.pi * s / 2) = A ^ 2 + (A ^ 2)⁻¹ := by
    rw [Complex.two_cos, hA, ← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 2 <;> push_cast <;> ring
  have he1 : exp (((π / 4 : ℝ) : ℂ) * I * (s - 1)) = A * e4⁻¹ := by
    rw [← exp_quarter, ← Complex.exp_neg, hA, ← Complex.exp_add]; congr 1; ring
  have he4 : exp (Real.pi * I * s) = A ^ 4 := by
    rw [hA, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hX : (2 * Real.pi : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hc0]; exact Complex.exp_ne_zero _
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [hcos, he1, he4]
  have he := e4_ne
  field_simp
  linear_combination (-((m : ℂ) ^ (s - 1) * (A ^ 4 + 1))) * e4_sq

/-- **The residues, turned by `e^{iθ}/Γ(s)`.** -/
theorem residue_line (N : ℕ) (t : ℝ) :
    exp (I * (Stage3.phaseTheta t : ℂ)) / Gamma (sL t)
        * (exp (((π / 4 : ℝ) : ℂ) * I * sL t) * (2 * π * I * ∑ m ∈ Finset.Icc 1 N, (wp m) ^ (sL t - 1) / e4))
      = exp (-(I * (Stage3.phaseTheta t : ℂ))) * (1 + exp (Real.pi * I * sL t))
        * ∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (sL t - 1) := by
  rw [RSCPhase.inv_Gamma_line]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  linear_combination exp (-(I * (Stage3.phaseTheta t : ℂ))) * residue_term t (Finset.mem_Icc.mp hm).1

theorem ratio_sL (t : ℝ) : RSSum.ratio (sL t) = exp (-(2 * I * (Stage3.phaseTheta t : ℂ))) := by
  rw [RSSum.ratio]; exact RSMellin.ratio_line t

/-- **The band bound with the rounding term kept.** -/
theorem band_le (N : ℕ) (hN1 : 1 ≤ N) {t : ℝ} (ht1 : 1 ≤ t)
    (hc : Real.cos (2 * Real.pi * pof N t) ≠ 0) :
    |(exp (I * (Stage3.phaseTheta t : ℂ))
        * (riemannZeta (sL t) - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-sL t)
          - RSSum.ratio (sL t) * ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (sL t - 1))).re
      - BandTrunc.roundTerm N t| ≤ Bnew N t := by
  have ht0 : 0 < t := by linarith
  set s := sL t with hs
  have hsre : s.re = 1 / 2 := by rw [hs]; unfold sL; simp
  have hsim : s.im = t := by rw [hs]; unfold sL; simp
  have hΓ : Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [hsre]; norm_num)
  have hz := zeta_split N hN1 (s := s) (by rw [hsre]; norm_num) (by rw [hsre]; norm_num) (by rw [hsim]; exact ht0)
  obtain ⟨E, hE, hlead⟩ := RSCPhase.lead_phase N ht1 hc
  set θ : ℂ := (Stage3.phaseTheta t : ℂ) with hθ
  set K := exp (I * θ) / Gamma s with hKdef
  have hK : exp (I * θ) = K * Gamma s := by rw [hKdef, div_mul_cancel₀ _ hΓ]
  have hres := residue_line N t
  rw [← hs, ← hKdef] at hres
  have hratio := ratio_sL t
  rw [← hs] at hratio
  have hth : exp (I * θ) * exp (-(2 * I * θ)) = exp (-(I * θ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  set q := exp (((π / 4 : ℝ) : ℂ) * I * s) with hq
  set e := exp (Real.pi * I * s) with he
  set Q := ∫ x in Ioi (0 : ℝ), q0 N s ((x : ℂ) + (cH N : ℂ) * I) / psi ((x : ℂ) + (cH N : ℂ) * I) with hQ
  set L := ∫ y in (0 : ℝ)..cH N, g N s (((0 : ℝ) : ℂ) + (y : ℂ) * I) with hL
  set S' := ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (s - 1) with hS'
  set D := q * Q - Pf N t * (G (pof N t) (pof N t) (hof N t) + C1 N t) with hD
  have hDle : ‖D‖ ≤ ‖Pf N t‖ * I2 N t := top_second_le N hN1 ht0
  have hlead' : K * (Pf N t * G (pof N t) (pof N t) (hof N t))
      = (BandTrunc.roundTerm N t : ℂ) * (1 + e) * exp (-(I * E)) := by
    rw [← hlead, hKdef]; ring
  set r : ℂ := (BandTrunc.roundTerm N t : ℂ) with hr
  have hdec : exp (I * θ) * (riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) - RSSum.ratio s * S') - r
      = r * ((exp (-(I * E)) - 1) + e * exp (-(I * E)))
        + K * (Pf N t * C1 N t + D + q * (I • L + bd N t))
        + exp (-(I * θ)) * e * S' := by
    rw [hD]
    unfold bd
    rw [← hs]
    linear_combination (riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) * hK + K * hz + hres
      + hlead' - exp (I * θ) * S' * hratio - S' * hth
  -- sizes
  have hθn : ‖exp (I * θ)‖ = 1 := by rw [hθ, Complex.norm_exp]; simp
  have hθn' : ‖exp (-(I * θ))‖ = 1 := by rw [hθ, Complex.norm_exp]; simp
  have hEn : ‖exp (-(I * (E : ℂ)))‖ = 1 := by rw [Complex.norm_exp]; simp
  have hE1 : ‖exp (-(I * (E : ℂ))) - 1‖ ≤ 1 / t := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -E)
    rw [show I * ((-E : ℝ) : ℂ) = -(I * (E : ℂ)) by push_cast; ring, Real.norm_eq_abs, abs_neg] at this
    linarith
  have hKn : ‖K‖ = 1 / ‖Gamma s‖ := by rw [hKdef, norm_div, hθn]
  have hLn : ‖I • L‖ ≤ Lft N t := by
    rw [norm_smul, Complex.norm_I, one_mul, hL, Lft, ← hs]
    have hH0 : (0 : ℝ) ≤ cH N := by unfold cH; positivity
    exact intervalIntegral.norm_integral_le_integral_norm hH0
  have hGpos : 0 < ‖Gamma s‖ := norm_pos_iff.mpr hΓ
  have h1 : ‖r * ((exp (-(I * E)) - 1) + e * exp (-(I * E)))‖
      ≤ |BandTrunc.roundTerm N t| * (1 / t + ‖e‖) := by
    rw [norm_mul, hr, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hEn, mul_one]
    linarith
  have h2 : ‖K * (Pf N t * C1 N t + D + q * (I • L + bd N t))‖
      ≤ (‖Pf N t‖ * (‖C1 N t‖ + I2 N t) + ‖q‖ * (Lft N t + ‖bd N t‖)) / ‖Gamma s‖ := by
    rw [norm_mul, hKn, one_div_mul_eq_div]
    apply div_le_div_of_nonneg_right _ hGpos.le
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans ?_) ?_
    · rw [norm_mul]; nlinarith [norm_nonneg (Pf N t)]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)
  have h3 : ‖exp (-(I * θ)) * e * S'‖ = ‖e‖ * ‖S'‖ := by
    rw [norm_mul, norm_mul, hθn', one_mul]
  have hre : |(exp (I * θ) * (riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)
      - RSSum.ratio s * S')).re - BandTrunc.roundTerm N t|
      ≤ ‖exp (I * θ) * (riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) - RSSum.ratio s * S') - r‖ := by
    refine le_of_eq_of_le ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, hr, Complex.ofReal_re]
  refine hre.trans ?_
  rw [hdec]
  unfold Bnew
  rw [← hs, ← hq, ← he, ← hS']
  refine (norm_add_le _ _).trans ?_
  rw [h3]
  exact add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) le_rfl

/-- The conditions under which the second-order bound is used. -/
def good (t : ℝ) : Prop :=
  1 ≤ RSFinal.Mof t ∧ 1 ≤ t ∧ Real.cos (2 * Real.pi * pof (RSFinal.Mof t) t) ≠ 0

open Classical in
/-- **The new `E`**: where the conditions hold, the smaller of the old bound and the second-order one. -/
def E (t : ℝ) : ℝ :=
  if good t then min (RSFinal.E t) (‖Gammaℝ (1 / 2 + t * I)‖ * Bnew (RSFinal.Mof t) t) else RSFinal.E t

theorem lin_eq (M : ℕ) (t : ℝ) :
    BandMargin.lineRe t - BandTrunc.bandF M t
      = ‖Gammaℝ (1 / 2 + t * I)‖
        * ((exp (I * (Stage3.phaseTheta t : ℂ))
            * (riemannZeta (sL t) - ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-sL t)
              - RSSum.ratio (sL t) * ∑ k ∈ Finset.Icc 1 M, (k : ℂ) ^ (sL t - 1))).re
          - BandTrunc.roundTerm M t) := by
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hsdef
  have hsL : sL t = s := rfl
  rw [hsL]
  set W : ℂ := riemannZeta s - ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)
      - RSSum.ratio s * ∑ k ∈ Finset.Icc 1 M, (k : ℂ) ^ (s - 1) with hW
  rw [BandPolar.lineRe_eq, BandTrunc.bandF, BandTrunc.zTrunc, RSFinal.mainSum_eq, hW]
  simp only [← hsdef]
  rw [show riemannZeta s = W + (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)
    + RSSum.ratio s * ∑ k ∈ Finset.Icc 1 M, (k : ℂ) ^ (s - 1)) by rw [hW]; ring]
  rw [mul_add, Complex.add_re]
  ring_nf

/-- **The tree's Riemann–Siegel bound with the rounding term kept, proved without RH.** -/
theorem rsBound : BandAssembly.StmtRSBound E := by
  intro M t hlo hhi
  have hold := RSFinal.rsBound M t hlo hhi
  have hM := RSFinal.Mof_eq hlo hhi
  unfold E
  split_ifs with hg
  · refine le_min hold ?_
    unfold good at hg
    rw [hM] at hg ⊢
    obtain ⟨hN1, ht1, hc⟩ := hg
    rw [lin_eq, abs_mul, abs_norm]
    exact mul_le_mul_of_nonneg_left (band_le M hN1 ht1 hc) (norm_nonneg _)
  · exact hold

#print axioms residue_line
#print axioms band_le
#print axioms rsBound

end

end RSCFinal2
