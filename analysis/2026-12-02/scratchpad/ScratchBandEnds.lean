import Stage3.BandExtrema

namespace BandEnds

open Finset BandTrunc

noncomputable section

/-- At the bottom of band `M` the rounding is exactly `0`. This uses that `M` is an integer: `√(M²) = M`. -/
theorem roundP_bandLo (M : ℕ) : roundP M (bandLo M) = 0 := by
  unfold roundP bandLo
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have e : 2 * Real.pi * (M : ℝ) ^ 2 / (2 * Real.pi) = (M : ℝ) ^ 2 := by field_simp
  rw [e, Real.sqrt_sq (Nat.cast_nonneg M), sub_self]

/-- At the top of band `M` the rounding is exactly `1`. -/
theorem roundP_bandHi (M : ℕ) : roundP M (bandHi M) = 1 := by
  unfold roundP bandHi
  have e : 2 * Real.pi * ((M : ℝ) + 1) ^ 2 / (2 * Real.pi) = ((M : ℝ) + 1) ^ 2 := by field_simp
  rw [e, Real.sqrt_sq (by positivity)]
  ring

/-- `c0` at the rounding `0`. -/
theorem c0_zero : c0 0 = Real.cos (Real.pi / 8) := by
  unfold c0
  have e : 2 * Real.pi * ((0 : ℝ) ^ 2 - 0 - 1 / 16) = -(Real.pi / 8) := by ring
  rw [e, Real.cos_neg, mul_zero, Real.cos_zero, div_one]

/-- `c0` at the rounding `1`. -/
theorem c0_one : c0 1 = Real.cos (Real.pi / 8) := by
  unfold c0
  have e : 2 * Real.pi * ((1 : ℝ) ^ 2 - 1 - 1 / 16) = -(Real.pi / 8) := by ring
  rw [e, Real.cos_neg, mul_one, Real.cos_two_pi, div_one]

/-- **The rounding term at the bottom of band `M`, in closed form, for every `M ≥ 1`.** -/
theorem roundTerm_bandLo (M : ℕ) (hM : 1 ≤ M) :
    roundTerm M (bandLo M) = (-1 : ℝ) ^ (M + 1) * (M : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Real.pi / 8) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  unfold roundTerm
  rw [roundP_bandLo, c0_zero]
  unfold bandLo
  have e : 2 * Real.pi * (M : ℝ) ^ 2 / (2 * Real.pi) = (M : ℝ) ^ 2 := by field_simp
  have h4 : ((M : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) = (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    norm_num
  rw [e, h4]

/-- **The rounding term at the top of band `M`, in closed form, for every `M`.** -/
theorem roundTerm_bandHi (M : ℕ) :
    roundTerm M (bandHi M)
      = (-1 : ℝ) ^ (M + 1) * ((M : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.cos (Real.pi / 8) := by
  have hM0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  unfold roundTerm
  rw [roundP_bandHi, c0_one]
  unfold bandHi
  have e : 2 * Real.pi * ((M : ℝ) + 1) ^ 2 / (2 * Real.pi) = ((M : ℝ) + 1) ^ 2 := by field_simp
  have h4 : (((M : ℝ) + 1) ^ 2) ^ (-(1 / 4 : ℝ)) = ((M : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    norm_num
  rw [e, h4]

/-- THE TARGET at the bottom end, with `M` free. The steps above are used; the proof stops at the goal they leave. -/
theorem zTrunc_pos_at_bandLo (M : ℕ) (hM : 1 ≤ M) : 0 < |zTrunc M (bandLo M)| := by
  by_contra h0
  have hz : zTrunc M (bandLo M) = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp h0) (abs_nonneg _))
  unfold zTrunc at hz
  rw [roundTerm_bandLo M hM] at hz
  unfold mainSum at hz
  have hc : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  done

end

end BandEnds
