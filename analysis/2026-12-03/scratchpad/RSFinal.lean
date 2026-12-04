import RSTotal
import Stage3.BandAssembly

/-!
RSFinal — the tree's Riemann–Siegel bound `BandAssembly.StmtRSBound E`, with `E` written out.

For `t` in band `M`, the line function differs from `bandF M t` by at most the Gamma factor's size times the
error of zeta against the short sum and its mirror (`RSTotal.zeta_err`) plus the size of the rounding term.
-/

namespace RSFinal

open Real Complex MeasureTheory Set Filter Topology ZetaAppendix RSOsc RSPieces RSMellin RSLeft RSSum RSTotal

noncomputable section

/-- The real part of the short sum and its mirror, turned by the phase, is the tree's `mainSum`. -/
theorem term_re (t : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (exp (I * (Stage3.phaseTheta t : ℂ)) * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))).re
      + (exp (I * (Stage3.phaseTheta t : ℂ)) * (exp (-(2 * I * (Stage3.phaseTheta t : ℂ)))
          * (n : ℂ) ^ ((1 / 2 + (t : ℂ) * I) - 1))).re
      = 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta t - t * Real.log n)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hnR.le, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    Complex.exp_re, Complex.exp_re, Real.rpow_def_of_pos hnR]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat,
    Complex.im_ofNat]
  have hc : Real.cos (-Stage3.phaseTheta t + Real.log n * t)
      = Real.cos (Stage3.phaseTheta t - Real.log n * t) := by
    rw [← Real.cos_neg]; ring_nf
  ring_nf
  ring_nf at hc
  rw [hc]
  ring

theorem mainSum_eq (M : ℕ) (t : ℝ) :
    BandTrunc.mainSum M t
      = (exp (I * (Stage3.phaseTheta t : ℂ)) * (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))
          + ratio (1 / 2 + (t : ℂ) * I) * ∑ k ∈ Finset.Icc 1 M, (k : ℂ) ^ ((1 / 2 + (t : ℂ) * I) - 1))).re := by
  rw [ratio, ratio_line, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Complex.add_re,
    Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib, BandTrunc.mainSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  exact (term_re t n (Finset.mem_Icc.mp hn).1).symm

#print axioms mainSum_eq

/-- The band of a height: `⌈√(t/2π)⌉ − 1`. -/
def Mof (t : ℝ) : ℕ := ⌈Real.sqrt (t / (2 * π))⌉₊ - 1

/-- The far end of the Poisson sum at height `t` in band `M`: the half-integer `⌊t⌋ + 3M + 5/2`. -/
def Aof (t : ℝ) (M : ℕ) : ℝ := (⌊t⌋₊ : ℝ) + 3 * M + 5 / 2

/-- **The error of zeta against the short sum and its mirror** at height `t` in band `M`. -/
def errB (t : ℝ) (M : ℕ) : ℝ :=
  ((M : ℝ) + 1 / 2) ^ (1 / 2 : ℝ) / ‖1 - (1 / 2 + (t : ℂ) * I)‖
    + (headB (1 / 2 + (t : ℂ) * I) M ((M : ℝ) + 1 / 2) (Aof t M)
      + farB ((1 / 2 + (t : ℂ) * I).im / (2 * π)) ((M : ℝ) + 1 / 2) (Aof t M))
    + Aof t M ^ (-(1 / 2) : ℝ) / 12 + Aof t M ^ (-(3 / 2) : ℝ) / 2

/-- **The explicit `E`**: the Gamma factor's size times the error of zeta plus the size of the rounding term. -/
def E (t : ℝ) : ℝ :=
  ‖Gammaℝ (1 / 2 + t * I)‖ * (errB t (Mof t) + |BandTrunc.roundTerm (Mof t) t|)

theorem Mof_eq {M : ℕ} {t : ℝ} (hlo : BandTrunc.bandLo M < t) (hhi : t ≤ BandTrunc.bandHi M) :
    Mof t = M := by
  unfold BandTrunc.bandLo at hlo
  unfold BandTrunc.bandHi at hhi
  have h1 : (M : ℝ) ^ 2 < t / (2 * π) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have h2 : t / (2 * π) ≤ ((M : ℝ) + 1) ^ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hc : ⌈Real.sqrt (t / (2 * π))⌉₊ = M + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · rw [show M + 1 - 1 = M by omega]
      exact Real.lt_sqrt (Nat.cast_nonneg M) |>.mpr h1
    · push_cast
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
  unfold Mof; rw [hc]; rfl

/-- **The tree's Riemann–Siegel bound, with `E` explicit, proved without RH.** -/
theorem rsBound : BandAssembly.StmtRSBound E := by
  intro M t hlo hhi
  have hM := Mof_eq hlo hhi
  unfold E
  rw [hM]
  have ht : 0 < t := lt_of_le_of_lt (BandTrunc.bandLo_nonneg M) hlo
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hsdef
  have hs : s.re = 1 / 2 := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hT : 0 < s.im := by rw [hsim]; exact ht
  unfold BandTrunc.bandLo at hlo
  unfold BandTrunc.bandHi at hhi
  have hc1 : (M : ℝ) ^ 2 < s.im / (2 * π) := by rw [hsim, lt_div_iff₀ (by positivity)]; linarith
  have hc2 : s.im / (2 * π) ≤ ((M : ℝ) + 1) ^ 2 := by rw [hsim, div_le_iff₀ (by positivity)]; linarith
  have hTA : s.im < Aof t M := by
    rw [hsim, Aof]
    have := Nat.lt_floor_add_one t
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have h3A : 3 * ((M : ℝ) + 1 / 2) < Aof t M := by
    rw [Aof]; have := (Nat.cast_nonneg ⌊t⌋₊ : (0 : ℝ) ≤ _); linarith
  have hAh : (Aof t M).IsHalfInteger := ⟨⌊t⌋₊ + 3 * M + 2, by rw [Aof]; push_cast; ring⟩
  have hz := zeta_err hs hT (x := (M : ℝ) + 1 / 2) rfl hc1 hc2 hTA h3A hAh
  set W : ℂ := riemannZeta s - ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)
      - ratio s * ∑ k ∈ Finset.Icc 1 M, (k : ℂ) ^ (s - 1) with hW
  have hlin : BandMargin.lineRe t - BandTrunc.bandF M t
      = ‖Gammaℝ (1 / 2 + t * I)‖
        * ((exp (I * (Stage3.phaseTheta t : ℂ)) * W).re - BandTrunc.roundTerm M t) := by
    rw [BandPolar.lineRe_eq, BandTrunc.bandF, BandTrunc.zTrunc, mainSum_eq, hW]
    simp only [← hsdef]
    rw [show riemannZeta s = W + (∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)
      + ratio s * ∑ k ∈ Finset.Icc 1 M, (k : ℂ) ^ (s - 1)) by rw [hW]; ring]
    rw [mul_add, Complex.add_re]
    ring_nf
  rw [hlin, abs_mul, abs_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hre : |(exp (I * (Stage3.phaseTheta t : ℂ)) * W).re| ≤ ‖W‖ := by
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_exp]
    simp
  have hW' : ‖W‖ ≤ errB t M := hz
  calc |(exp (I * (Stage3.phaseTheta t : ℂ)) * W).re - BandTrunc.roundTerm M t|
      ≤ |(exp (I * (Stage3.phaseTheta t : ℂ)) * W).re| + |BandTrunc.roundTerm M t| := abs_sub _ _
    _ ≤ errB t M + |BandTrunc.roundTerm M t| := by linarith

#print axioms rsBound

end

end RSFinal
