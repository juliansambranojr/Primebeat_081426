import Stage3.HalfSieve
import Stage3.TableRoute
import Stage3.TablePort.ZerosStencil

namespace ZeroInherit

open Finset

noncomputable section

/-- The count at the doublings, as an integer row. `rowN` is its first difference. -/
def piRow (m : ℤ) : ℤ := (Nat.primeCounting ⌊(2 : ℝ) ^ (m : ℝ)⌋₊ : ℤ)

/-- A table of first differences is the table of the sums one depth deeper. -/
theorem tableFrom_diff (P : ℤ → ℤ) (r : ℤ) (d : ℕ) :
    Construction.tableFrom (fun m => P m - P (m - 1)) r d = Construction.tableFrom P r (d + 1) := by
  induction d generalizing r with
  | zero => simp [Construction.tableFrom]
  | succ d ih =>
    rw [Construction.tableFrom, ih, ih, ← Construction.tableFrom]

theorem rowN_eq (m : ℤ) : TableRoute.rowN m = piRow m - piRow (m - 1) := rfl

theorem piRow_nat (n : ℕ) : piRow (n : ℤ) = (Nat.primeCounting (2 ^ n) : ℤ) := by
  unfold piRow
  have h : (2 : ℝ) ^ (((n : ℤ) : ℝ)) = ((2 ^ n : ℕ) : ℝ) := by
    rw [Int.cast_natCast, Real.rpow_natCast]; push_cast; rfl
  rw [h, Nat.floor_natCast]

/-- **The sieve step at a doubling.** Row `2m` is row `m` less the wobble at `2^(2m)`. -/
theorem resid_double {m : ℕ} (hm : 1 ≤ m) :
    HalfSieve.resid (2 ^ (2 * m)) = HalfSieve.resid (2 ^ m) - HalfSieve.wobble (2 ^ (2 * m)) := by
  have h2 : 2 ≤ 2 ^ (2 * m) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs : Nat.sqrt (2 ^ (2 * m)) = 2 ^ m := by
    rw [show 2 * m = m * 2 by ring, pow_mul, Nat.sqrt_eq']
  rw [HalfSieve.resid_step h2, hs]

/-- **The sieve step, `j` doublings down.** -/
theorem resid_doublings {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    HalfSieve.resid (2 ^ (2 ^ j * m))
      = HalfSieve.resid (2 ^ m) - ∑ i ∈ Icc 1 j, HalfSieve.wobble (2 ^ (2 ^ i * m)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : 1 ≤ 2 ^ j * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by ring
    rw [e, resid_double hj, ih, Finset.sum_Icc_succ_top (by omega), e]
    ring

/-- **A zero of the table, carried down the doublings.** If the cell `(r, d)` of the π table is
zero, then at every doubling depth `j` the residual cell on the rows `2^j·(r − k)` equals minus the
smooth cell at row `r` less the wobble cells of the depths `1, …, j`. -/
theorem zero_inherits {r d : ℕ} (hr : d + 2 ≤ r)
    (hz : Construction.tableFrom TableRoute.rowN (r : ℤ) d = 0) (j : ℕ) :
    ∑ k ∈ range (d + 2), (-1 : ℝ) ^ k * ((d + 1).choose k : ℝ)
        * HalfSieve.resid (2 ^ (2 ^ j * (r - k)))
      = -(∑ k ∈ range (d + 2), (-1 : ℝ) ^ k * ((d + 1).choose k : ℝ)
            * Stage3.Li ((2 ^ (r - k) : ℕ) : ℝ))
        - ∑ i ∈ Icc 1 j, ∑ k ∈ range (d + 2), (-1 : ℝ) ^ k * ((d + 1).choose k : ℝ)
            * HalfSieve.wobble (2 ^ (2 ^ i * (r - k))) := by
  -- the zero as a sum over the counts
  have hrow : TableRoute.rowN = fun m => piRow m - piRow (m - 1) := funext rowN_eq
  rw [hrow, tableFrom_diff, Zeros.tableFrom_eq_stencil, Zeros.stencil] at hz
  have hzR : ∑ k ∈ range (d + 2), (-1 : ℝ) ^ k * ((d + 1).choose k : ℝ)
      * (Nat.primeCounting (2 ^ (r - k)) : ℝ) = 0 := by
    have hz' : ∑ k ∈ range (d + 1 + 1), (-1 : ℤ) ^ k * ((d + 1).choose k : ℤ)
        * (Nat.primeCounting (2 ^ (r - k)) : ℤ) = 0 := by
      rw [← hz]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ r := by simp at hk; omega
      rw [show ((r : ℤ) - (k : ℤ)) = ((r - k : ℕ) : ℤ) by push_cast [hk']; ring, piRow_nat]
    exact_mod_cast hz'
  -- each row carried down
  have hstep : ∀ k ∈ range (d + 2), HalfSieve.resid (2 ^ (2 ^ j * (r - k)))
      = ((Nat.primeCounting (2 ^ (r - k)) : ℝ) - Stage3.Li ((2 ^ (r - k) : ℕ) : ℝ))
        - ∑ i ∈ Icc 1 j, HalfSieve.wobble (2 ^ (2 ^ i * (r - k))) := by
    intro k hk
    have hk1 : 1 ≤ r - k := by simp at hk; omega
    rw [resid_doublings hk1 j]
    rfl
  rw [Finset.sum_congr rfl fun k hk => by rw [hstep k hk]]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := range (d + 2)) (t := Icc 1 j), hzR]
  ring

end

end ZeroInherit

#print axioms ZeroInherit.zero_inherits
#print axioms ZeroInherit.resid_doublings
#check @ZeroInherit.zero_inherits
