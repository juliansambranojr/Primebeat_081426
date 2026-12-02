import Mathlib
import Stage3.TablePort.Construction

open Finset Construction

namespace TableBackward

/-- Pascal's rule on the signed sum. -/
theorem alt_succ (n : ℕ) (a : ℕ → ℤ) :
    ∑ j ∈ range (n + 2), (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) * a j
      = ∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) * a j
        - ∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) * a (j + 1) := by
  rw [Finset.sum_range_succ' _ (n + 1),
    Finset.sum_range_succ' (fun j => (-1 : ℤ) ^ j * (n.choose j : ℤ) * a j) n]
  have e : ∀ j, (-1 : ℤ) ^ (j + 1) * ((n + 1).choose (j + 1) : ℤ) * a (j + 1)
      = -((-1 : ℤ) ^ j * (n.choose j : ℤ) * a (j + 1))
        + (-1 : ℤ) ^ (j + 1) * (n.choose (j + 1) : ℤ) * a (j + 1) := by
    intro j; rw [Nat.choose_succ_succ]; push_cast; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_range_succ (fun j => (-1 : ℤ) ^ (j + 1) * (n.choose (j + 1) : ℤ) * a (j + 1)) n]
  simp [Nat.choose_succ_self]
  ring

/-- One step back along a row of the table. -/
theorem step_back (N : ℤ → ℤ) (x : ℤ) (d : ℕ) :
    tableFrom N (x - 1) d = tableFrom N x d - tableFrom N x (d + 1) := by
  have h : tableFrom N x (d + 1) = tableFrom N x d - tableFrom N (x - 1) d := rfl
  omega

/-- **The table read backward.** A cell `n` rows up is the signed Pascal sum of the cells of
row `r` at the next `n` depths: the formula that builds the cells from the rows. -/
theorem cell_back (N : ℤ → ℤ) (n : ℕ) : ∀ (r : ℤ) (d : ℕ),
    tableFrom N (r - n) d
      = ∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) * tableFrom N r (d + j) := by
  induction n with
  | zero => intro r d; simp
  | succ n ih =>
    intro r d
    rw [alt_succ]
    have hr : r - ((n + 1 : ℕ) : ℤ) = (r - n) - 1 := by push_cast; ring
    rw [hr, step_back, ih r d, ih r (d + 1)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_assoc, add_comm 1 j]

/-- **The rows from the cells.** Row `r − n` is the signed Pascal sum of the cells of row `r`
at depths `0` to `n`. -/
theorem row_from_cells (N : ℤ → ℤ) (r : ℤ) (n : ℕ) :
    N (r - n) = ∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) * tableFrom N r j := by
  have h := cell_back N n r 0
  simp only [zero_add] at h
  exact h

end TableBackward
#print axioms TableBackward.row_from_cells
