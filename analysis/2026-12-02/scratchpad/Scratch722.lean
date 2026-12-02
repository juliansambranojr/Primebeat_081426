import Stage3.TableLower
import Stage3.LandauMellin

open Complex MeasureTheory Set
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

example {p : ℕ} (hp : p.Prime) : Λ p = Real.log p := ArithmeticFunction.vonMangoldt_apply_prime hp
example {n : ℕ} : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
example {n : ℕ} : Λ n ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
example (n : ℕ) : (Nat.primesLE n).card = Nat.primeCounting n := Nat.primesLE_card_eq_primeCounting n
example (n : ℕ) : Nat.primesLE n = Finset.filter Nat.Prime (Finset.range (n + 1)) := Nat.primesLE_eq_filter_range n
example (n : ℕ) : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
example {f : ℕ → ℂ} {s : ℂ} (hs : 1 < s.re) (h : ∀ n ≠ 0, ‖f n‖ ≤ 1) : LSeriesSummable f s :=
  LSeriesSummable_of_bounded_of_one_lt_re h hs
example {s : ℂ} (hs : 1 < s.re) {c : ℝ} (hc : 0 < c) :
    (∫ t : ℝ in Ioi c, (t : ℂ) ^ (-s - 1)) = -(c : ℂ) ^ (-s - 1 + 1) / (-s - 1 + 1) :=
  integral_Ioi_cpow_of_lt (by simp; linarith) hc
example (c : ℝ) (f : ℝ → ℂ) : ∫ t in Ici c, f t = ∫ t in Ioi c, f t := integral_Ici_eq_integral_Ioi
example (θ : ℝ) (h : TableLower.StmtPiLower θ) : ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    -(C * x ^ θ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) - Stage3.Li x := h
example (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : n ≤ ⌊x⌋₊ ↔ (n : ℝ) ≤ x := Nat.le_floor_iff hx
example (f : ℕ → ℂ) (s : ℂ) (n : ℕ) : ‖LSeries.term f s n‖ = if n = 0 then 0 else ‖f n‖ / n ^ s.re :=
  LSeries.norm_term_eq f s n
example (s : ℂ) (n : ℕ) (r : ℝ) : ((r : ℝ) : ℂ) * (n : ℂ) ^ (-s) = LSeries.term (fun _ => (r : ℂ)) s n ∨ True := Or.inr trivial
