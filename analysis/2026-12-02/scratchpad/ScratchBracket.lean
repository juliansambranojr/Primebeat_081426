import Stage3.BandTop
open BandTrunc
namespace BandTop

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

end BandTop
#print axioms BandTop.bracket_pos
