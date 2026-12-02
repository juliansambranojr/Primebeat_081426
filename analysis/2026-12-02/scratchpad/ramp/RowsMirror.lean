import Stage3.TableLower

open CellResidual

namespace RowsMirror

/-- The composites up to the rung `a·2^m`, less their smooth count. -/
noncomputable def compResid (a : ℝ) (m : ℤ) : ℝ :=
  ((⌊a * (2 : ℝ) ^ (m : ℝ)⌋₊ : ℝ) - (Nat.primeCounting ⌊a * (2 : ℝ) ^ (m : ℝ)⌋₊ : ℝ))
    - ((⌊a * (2 : ℝ) ^ (m : ℝ)⌋₊ : ℝ) - Stage3.Li (a * (2 : ℝ) ^ (m : ℝ)))

/-- The mirror on one rung: the primes' residual is minus the composites'. -/
theorem resid_eq_neg_comp (a : ℝ) (m : ℤ) : resid a m = -compResid a m := by
  unfold resid compResid; ring

/-- The mirror on the rows: the prime rows from below are the composite rows from above. -/
theorem rowsLower_iff (θ : ℝ) :
    TableLower.StmtRowsLower θ ↔
      ∃ C : ℝ, ∃ r₀ : ℤ, ∀ a ∈ Set.Icc (1 : ℝ) 2, ∀ r : ℤ, r₀ ≤ r →
        compResid a r - compResid a (r - 1) ≤ C * (2 : ℝ) ^ ((r : ℝ) * θ) := by
  unfold TableLower.StmtRowsLower
  refine exists_congr fun C => exists_congr fun r₀ => forall_congr' fun a => forall_congr' fun _ =>
    forall_congr' fun r => forall_congr' fun _ => ?_
  rw [TableLower.cellResid_zero, resid_eq_neg_comp, resid_eq_neg_comp]
  constructor <;> intro h <;> linarith

theorem rowsLower (θ : ℝ) (h1 : 1 / 2 < θ) (h2 : θ < 1) : TableLower.StmtRowsLower θ := by
  rw [rowsLower_iff]

end RowsMirror
#print axioms RowsMirror.rowsLower_iff
