/-
BandEnds — the truncation at the two ends of its band, for every M: the rounding term in closed form.
Block T13 of `lean_stage3/design/table_to_proof.md`, design slug
`table_to_proof.md#t13`. 2026-12-01.

  roundP_bandLo, roundP_bandHi        ⊢ the rounding is 0 at the bottom of band M and 1 at the top
  c0_zero, c0_one                     ⊢ c0 0 = c0 1 = cos(π/8)
  roundTerm_bandLo                    1 ≤ M ⊢ roundTerm M (bandLo M) = (−1)^(M+1)·M^(−1/2)·cos(π/8)
  roundTerm_bandHi                    ⊢ roundTerm M (bandHi M) = (−1)^(M+1)·(M+1)^(−1/2)·cos(π/8)
  zTrunc_bandLo_eq, zTrunc_bandHi_eq  ⊢ zTrunc M at each end = the main sum there + that number

The sizes. Identities. The integer `M` is used once: the ends are `2π·M²` and `2π·(M+1)²`, and `√(M²) = M`.

The rule "the extrema plus the two ends" gives a full run in bands 1 to 8, measured in unit 0699.

OPEN: `0 < |zTrunc M (bandLo M)|` and the same at the top. After these steps the goal at the bottom holds only the
main sum at the one height `2π·M²` against the fixed number: `M` terms, weight `n^(−1/2)`, phase
`phaseTheta (2π·M²) − 2π·M²·log n`. At the extrema the goal is `BandExtrema`'s `hgoal`.

What the next slice needs: the size of the main sum at `2π·M²`, with its signs.

Pinned: roundTerm_bandLo, roundTerm_bandHi, zTrunc_bandLo_eq.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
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

/-- **`zTrunc M` at the bottom of its band**: the main sum there plus a fixed number. -/
theorem zTrunc_bandLo_eq (M : ℕ) (hM : 1 ≤ M) :
    zTrunc M (bandLo M)
      = mainSum M (bandLo M) + (-1 : ℝ) ^ (M + 1) * (M : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Real.pi / 8) := by
  unfold zTrunc
  rw [roundTerm_bandLo M hM]

/-- **`zTrunc M` at the top of its band**: the main sum there plus a fixed number. -/
theorem zTrunc_bandHi_eq (M : ℕ) :
    zTrunc M (bandHi M)
      = mainSum M (bandHi M)
        + (-1 : ℝ) ^ (M + 1) * ((M : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * Real.cos (Real.pi / 8) := by
  unfold zTrunc
  rw [roundTerm_bandHi M]

/-- info: 'BandEnds.roundTerm_bandLo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms roundTerm_bandLo

/-- info: 'BandEnds.roundTerm_bandHi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms roundTerm_bandHi

/-- info: 'BandEnds.zTrunc_bandLo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zTrunc_bandLo_eq

end

end BandEnds
