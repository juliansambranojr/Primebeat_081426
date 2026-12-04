/-
PrimeFloor — the prime part of the floor. Block T25 of
`lean_stage3/design/table_to_proof.md`, design slug `table_to_proof.md#t25`. 2026-12-03.

  term_norm_le  (none) ⊢ ‖Λ(n)/(n^(1/2+it) log n)‖ ≤ n^(−1/2)
  sum_rpow_le   (none) ⊢ Σ_{1 ≤ n ≤ X} n^(−1/2) ≤ 2√X
  norm_PX_ge    (none) ⊢ exp(−2√X) ≤ ‖P_X(1/2 + it)‖

Moved from `analysis/2026-12-03/scratchpad/` into the tree.

Pinned: term_norm_le, sum_rpow_le, norm_PX_ge.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Mathlib

/-!
PrimeFloor — the prime part of the floor, from the primes alone.

Gonek–Hughes–Keating (Duke 2007, Theorem 1, unconditional) write `ζ(s) = P_X(s)·Z_X(s)·(1 + error)` with
`P_X(s) = exp(Σ_{n ≤ X} Λ(n)/(n^s log n))`. On the line `P_X` is never small: its size is at least
`exp(−2√X)`, from `Λ(n) ≤ log n` and `Σ_{n ≤ X} n^(−1/2) ≤ 2√X`. No zero enters.

  PX                 the partial Euler product of Gonek–Hughes–Keating
  term_norm_le       ‖Λ(n)/(n^(1/2+it) log n)‖ ≤ n^(−1/2)
  sum_rpow_le        Σ_{1 ≤ n ≤ X} n^(−1/2) ≤ 2√X
  norm_PX_ge         exp(−2√X) ≤ ‖P_X(1/2 + it)‖
-/

namespace PrimeFloor

open Complex ArithmeticFunction

noncomputable section

/-- The partial Euler product of Gonek–Hughes–Keating, over `n ≤ X`. -/
def PX (X : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (∑ n ∈ Finset.Icc 1 X, (vonMangoldt n : ℂ) / ((n : ℂ) ^ s * (Real.log n : ℂ)))

/-- **One term on the line is at most `n^(−1/2)`.** -/
theorem term_norm_le (n : ℕ) (t : ℝ) :
    ‖(vonMangoldt n : ℂ) / ((n : ℂ) ^ ((1 / 2 : ℂ) + t * I) * (Real.log n : ℂ))‖
      ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · have hn0 : (0 : ℝ) < n := by positivity
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hre : ((1 / 2 : ℂ) + t * I).re = 1 / 2 := by simp
    have hcp : ‖(n : ℂ) ^ ((1 / 2 : ℂ) + t * I)‖ = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega), hre]
    have hL : ‖(vonMangoldt n : ℂ)‖ = vonMangoldt n := by
      rw [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    have hl : ‖(Real.log n : ℂ)‖ = Real.log n := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlog.le]
    have hp : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn0 _
    rw [norm_div, norm_mul, hcp, hL, hl, Real.rpow_neg hn0.le, div_le_iff₀ (mul_pos hp hlog)]
    have hle : vonMangoldt n ≤ Real.log n := vonMangoldt_le_log
    have e : ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 2 : ℝ) * Real.log n) = Real.log n := by
      field_simp
    rw [e]
    exact hle

/-- **The half-power sum up to `X` is at most `2√X`.** -/
theorem sum_rpow_le (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt X := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    set a := Real.sqrt ((X + 1 : ℕ) : ℝ) with ha
    set b := Real.sqrt (X : ℝ) with hb
    have hX1 : (0 : ℝ) < ((X + 1 : ℕ) : ℝ) := by positivity
    have ha0 : 0 < a := Real.sqrt_pos.mpr hX1
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have ha2 : a ^ 2 = (X : ℝ) + 1 := by
      rw [ha, Real.sq_sqrt hX1.le]; push_cast; ring
    have hb2 : b ^ 2 = (X : ℝ) := by
      rw [hb, Real.sq_sqrt (Nat.cast_nonneg X)]
    have hterm : ((X + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / a := by
      rw [Real.rpow_neg hX1.le, ← Real.sqrt_eq_rpow, one_div]
    rw [hterm]
    have key : 1 / a ≤ 2 * a - 2 * b := by
      rw [div_le_iff₀ ha0]
      nlinarith [sq_nonneg (a - b)]
    linarith

/-- **The prime part of the floor.** On the line, the partial Euler product of Gonek–Hughes–Keating
has size at least `exp(−2√X)`. -/
theorem norm_PX_ge (X : ℕ) (t : ℝ) :
    Real.exp (-(2 * Real.sqrt X)) ≤ ‖PX X ((1 / 2 : ℂ) + t * I)‖ := by
  unfold PX
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  set S := ∑ n ∈ Finset.Icc 1 X,
    (vonMangoldt n : ℂ) / ((n : ℂ) ^ ((1 / 2 : ℂ) + t * I) * (Real.log n : ℂ)) with hS
  have h1 : -‖S‖ ≤ S.re := by
    have := Complex.abs_re_le_norm S
    linarith [neg_abs_le S.re]
  have h2 : ‖S‖ ≤ ∑ n ∈ Finset.Icc 1 X, (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => term_norm_le n t)
  have h3 := sum_rpow_le X
  linarith

/-- info: 'PrimeFloor.term_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms term_norm_le
/-- info: 'PrimeFloor.sum_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sum_rpow_le
/-- info: 'PrimeFloor.norm_PX_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms norm_PX_ge

end

end PrimeFloor
