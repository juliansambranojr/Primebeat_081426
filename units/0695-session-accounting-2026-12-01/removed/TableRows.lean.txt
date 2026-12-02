import TableClose
import Stage3.TableLower

namespace TableRows

/-- The rows from below at every `θ > 1/2`, in the kernel: from the square-root cells that
`CellResidual.cells_of_RH` gives on `TableClose.rh_of_table_region`. -/
theorem stmtRowsLower {θ : ℝ} (hθ : 1 / 2 < θ) : TableLower.StmtRowsLower θ := by
  obtain ⟨C, r₀, h⟩ := CellResidual.cells_of_RH TableClose.rh_of_table_region
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = θ - 1 / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / (δ * Real.log 2) := ⟨_, rfl⟩
  have hc0 : 0 ≤ 1 / (δ * Real.log 2) := by positivity
  have hK0 : 0 < K := by rw [hK]; linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1 + (2 : ℝ) ^ (-(1 : ℝ) / 2) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨|C| * A * K, max (r₀ + 1) 0, fun a ha r hr => ?_⟩
  have hr0 : (0 : ℤ) ≤ r := le_trans (le_max_right _ _) hr
  have hr1 : r₀ + ((0 + 1 : ℕ) : ℤ) ≤ r := by
    have := le_trans (le_max_left (r₀ + 1) 0) hr
    simpa using this
  have hcell := h a ha 0 r hr1
  have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hpow : (r : ℝ) + 1 ≤ K * (2 : ℝ) ^ ((r : ℝ) * δ) := by
    have he : 1 + (r : ℝ) * δ * Real.log 2 ≤ (2 : ℝ) ^ ((r : ℝ) * δ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := Real.add_one_le_exp (Real.log 2 * ((r : ℝ) * δ))
      linarith
    have hx : 1 / (δ * Real.log 2) * ((r : ℝ) * δ * Real.log 2) = r := by
      field_simp
    have hy : 0 ≤ (r : ℝ) * δ * Real.log 2 := by positivity
    have hexp : K * (1 + (r : ℝ) * δ * Real.log 2)
        = 1 + (r : ℝ) * δ * Real.log 2 + 1 / (δ * Real.log 2) + r := by
      rw [hK]; linear_combination hx
    calc (r : ℝ) + 1 ≤ K * (1 + (r : ℝ) * δ * Real.log 2) := by rw [hexp]; linarith
      _ ≤ K * (2 : ℝ) ^ ((r : ℝ) * δ) := mul_le_mul_of_nonneg_left he hK0.le
  have hsplit : (2 : ℝ) ^ ((r : ℝ) * θ) = (2 : ℝ) ^ ((r : ℝ) / 2) * (2 : ℝ) ^ ((r : ℝ) * δ) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    rw [hδ]; ring
  have h2 : 0 ≤ (2 : ℝ) ^ ((r : ℝ) / 2) := by positivity
  have hsize : CellResidual.cellSize r 0 ≤ A * K * (2 : ℝ) ^ ((r : ℝ) * θ) := by
    unfold CellResidual.cellSize
    rw [hsplit, ← hA]
    simp only [zero_add, pow_one]
    calc A * ((r : ℝ) + 1) * 2 ^ ((r : ℝ) / 2)
        ≤ A * (K * 2 ^ ((r : ℝ) * δ)) * 2 ^ ((r : ℝ) / 2) := by gcongr
      _ = A * K * (2 ^ ((r : ℝ) / 2) * 2 ^ ((r : ℝ) * δ)) := by ring
  have hcs : 0 ≤ CellResidual.cellSize r 0 := by
    unfold CellResidual.cellSize
    positivity
  have hC : C * CellResidual.cellSize r 0 ≤ |C| * (A * K * (2 : ℝ) ^ ((r : ℝ) * θ)) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) hcs)
      (mul_le_mul_of_nonneg_left hsize (abs_nonneg C))
  have hlow := (abs_le.mp hcell).1
  have e : |C| * A * K * (2 : ℝ) ^ ((r : ℝ) * θ) = |C| * (A * K * (2 : ℝ) ^ ((r : ℝ) * θ)) := by ring
  rw [e]
  linarith

end TableRows

#print axioms TableRows.stmtRowsLower
