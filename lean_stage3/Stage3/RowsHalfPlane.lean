/-
RowsHalfPlane — a zero-free half-plane gives the rows of the table from below. Block T19 of
`lean_stage3/design/table_to_proof.md`, design slug `table_to_proof.md#t19`. 2026-12-03.

  pi_bound_no_log            θ < θ', |π x − Li x| ≤ C x^θ log² x from x₀ ⊢ |π x − Li x| ≤ K x^θ' from X
  rowsLower_of_piTheta       0 ≤ θ < θ', the same π bound ⊢ StmtRowsLower θ'
  rowsLower_of_zeroFree      StmtZeroFreeRight B, 1/2 ≤ B < 1, B < θ' ⊢ StmtRowsLower θ'
  rowsLower_of_sevenEighths  ζ s ≠ 0 for 7/8 < Re s, 7/8 < θ' ⊢ StmtRowsLower θ'

`StmtRowsLower θ` for every θ in (1/2, 1) is the hypothesis of `TableLandauClose.rh_of_table`. This module gives it
for θ right of a zero-free half-plane. The last theorem takes, as a hypothesis, the statement of OpenAI's
`OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re` (openai-math commit 3344da599); that proof is not in this tree.
The goal on (1/2, 7/8] is open.
-/

import Stage3.ThetaPi
import Stage3.TableLower

namespace RowsHalfPlane

open Stage3

/-- The π bound at `θ` with `log²` gives a π bound with no log at every `θ' > θ`. -/
theorem pi_bound_no_log {θ θ' C x₀ : ℝ} (hθ : θ < θ')
    (h : StmtSchoenfeldWeakTheta θ C 2 x₀ (fun x => (Nat.primeCounting ⌊x⌋₊ : ℝ)) Stage3.Li) :
    ∃ K X : ℝ, 0 ≤ K ∧ 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - Stage3.Li x| ≤ K * x ^ θ' := by
  have hε : 0 < (θ' - θ) / 2 := by linarith
  have hlo := isLittleO_log_rpow_atTop hε
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (hlo.bound one_pos)
  refine ⟨max C 0, max (max x₀ X1) 1, le_max_right _ _, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX1 : X1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxpos : 0 < x := by linarith
  have hl : Real.log x ^ 2 ≤ x ^ (θ' - θ) := by
    have h1 := hX1 x hxX1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at h1
    calc Real.log x ^ 2 = |Real.log x| ^ 2 := (sq_abs _).symm
      _ ≤ (x ^ ((θ' - θ) / 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = x ^ (θ' - θ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hxpos.le _
  calc |(Nat.primeCounting ⌊x⌋₊ : ℝ) - Stage3.Li x| ≤ C * x ^ θ * Real.log x ^ 2 := h x hx0
    _ ≤ max C 0 * x ^ θ * Real.log x ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxθ) (sq_nonneg _)
    _ ≤ max C 0 * x ^ θ * x ^ (θ' - θ) :=
        mul_le_mul_of_nonneg_left hl (mul_nonneg (le_max_right _ _) hxθ)
    _ = max C 0 * x ^ θ' := by
        rw [mul_assoc, ← Real.rpow_add hxpos]; ring_nf

/-- **The rows from below, from a π bound.** A π bound at `θ ≥ 0` with `log²` gives the rows of
every ladder from below at every `θ' > θ`. -/
theorem rowsLower_of_piTheta {θ θ' C x₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < θ')
    (h : StmtSchoenfeldWeakTheta θ C 2 x₀ (fun x => (Nat.primeCounting ⌊x⌋₊ : ℝ)) Stage3.Li) :
    TableLower.StmtRowsLower θ' := by
  obtain ⟨K, X, hK, hX1, hb⟩ := pi_bound_no_log hθ h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
  have hθ'0 : 0 ≤ θ' := by linarith
  have hKp : 0 ≤ K * (2 : ℝ) ^ θ' := mul_nonneg hK (Real.rpow_nonneg (by norm_num) _)
  refine ⟨2 * (K * (2 : ℝ) ^ θ'), (n : ℤ) + 1, fun a ha r hr => ?_⟩
  have hres : ∀ m : ℤ, (n : ℤ) ≤ m →
      |CellResidual.resid a m| ≤ K * (2 : ℝ) ^ θ' * (2 : ℝ) ^ ((m : ℝ) * θ') := by
    intro m hm
    have h2m : (2 : ℝ) ^ (((n : ℤ) : ℝ)) ≤ (2 : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hm)
    rw [Int.cast_natCast, Real.rpow_natCast] at h2m
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hxX : X ≤ a * (2 : ℝ) ^ (m : ℝ) := by
      calc X ≤ (2 : ℝ) ^ (m : ℝ) := by linarith
        _ ≤ a * (2 : ℝ) ^ (m : ℝ) := le_mul_of_one_le_left hpos ha.1
    have hx_le : a * (2 : ℝ) ^ (m : ℝ) ≤ 2 * (2 : ℝ) ^ (m : ℝ) :=
      mul_le_mul_of_nonneg_right ha.2 hpos
    have hxpos : 0 ≤ a * (2 : ℝ) ^ (m : ℝ) := mul_nonneg (by linarith [ha.1]) hpos
    calc |CellResidual.resid a m|
        = |(Nat.primeCounting ⌊a * (2 : ℝ) ^ (m : ℝ)⌋₊ : ℝ) - Stage3.Li (a * (2 : ℝ) ^ (m : ℝ))| := rfl
      _ ≤ K * (a * (2 : ℝ) ^ (m : ℝ)) ^ θ' := hb _ hxX
      _ ≤ K * (2 * (2 : ℝ) ^ (m : ℝ)) ^ θ' :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxpos hx_le hθ'0) hK
      _ = K * (2 : ℝ) ^ θ' * (2 : ℝ) ^ ((m : ℝ) * θ') := by
          rw [Real.mul_rpow (by norm_num) hpos, ← Real.rpow_mul (by norm_num)]; ring
  have e1 := hres r (by omega)
  have e2 := hres (r - 1) (by omega)
  have hmono : (2 : ℝ) ^ ((((r - 1 : ℤ)) : ℝ) * θ') ≤ (2 : ℝ) ^ ((r : ℝ) * θ') := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; nlinarith
  have e2' := mul_le_mul_of_nonneg_left hmono hKp
  have a1 := neg_abs_le (CellResidual.resid a r)
  have a2 := le_abs_self (CellResidual.resid a (r - 1))
  rw [TableLower.cellResid_zero]
  nlinarith

/-- **A zero-free half-plane gives the rows from below right of it.** -/
theorem rowsLower_of_zeroFree {B θ' : ℝ} (hB : StmtZeroFreeRight B) (hBlo : 1 / 2 ≤ B) (hBhi : B < 1)
    (h : B < θ') : TableLower.StmtRowsLower θ' := by
  obtain ⟨C, -, x₀, hS⟩ := schoenfeldWeakTheta_of_zeroFree hB hBlo hBhi
  exact rowsLower_of_piTheta (by linarith) h hS

/-- **The 7/8 statement, in the form OpenAI's `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`
states it, gives the rows from below at every `θ' > 7/8`.** The statement is a hypothesis here. -/
theorem rowsLower_of_sevenEighths
    (hOAI : ∀ {s : ℂ}, (7 / 8 : ℝ) < s.re → riemannZeta s ≠ 0) {θ' : ℝ} (h : 7 / 8 < θ') :
    TableLower.StmtRowsLower θ' :=
  rowsLower_of_zeroFree (fun s hs _ => hOAI hs) (by norm_num) (by norm_num) h

/-- info: 'RowsHalfPlane.rowsLower_of_zeroFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rowsLower_of_zeroFree

/-- info: 'RowsHalfPlane.rowsLower_of_sevenEighths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rowsLower_of_sevenEighths

end RowsHalfPlane
