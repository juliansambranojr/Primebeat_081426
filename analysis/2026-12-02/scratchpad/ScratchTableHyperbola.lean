import Mathlib

namespace TableHyperbola

open Finset

open scoped ArithmeticFunction

noncomputable section

def psiN (n : ℕ) : ℝ := ∑ q ∈ Ioc 0 n, Λ q

theorem log_eq_sum {n k : ℕ} (hk : k ∈ Ioc 0 n) :
    Real.log k = ∑ q ∈ Ioc 0 n, if q ∣ k then Λ q else 0 := by
  rw [mem_Ioc] at hk
  rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hd, hk0⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), le_trans (Nat.le_of_dvd (by omega) hd) hk.2⟩, hd⟩
  · rintro ⟨_, hd⟩
    exact ⟨hd, by omega⟩

theorem sum_log_eq (n : ℕ) :
    ∑ k ∈ Ioc 0 n, Real.log k = ∑ q ∈ Ioc 0 n, Λ q * ((n / q : ℕ) : ℝ) := by
  rw [sum_congr rfl (fun k hk => log_eq_sum hk), sum_comm]
  refine sum_congr rfl (fun q _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div, mul_comm]

theorem psiN_sub {a b : ℕ} (hab : a ≤ b) : ∑ q ∈ Ioc a b, Λ q = psiN b - psiN a := by
  have h := sum_Ioc_consecutive (fun q => (Λ q : ℝ)) (Nat.zero_le a) hab
  unfold psiN
  linarith

theorem sum_large (n M Q : ℕ) (h1 : M * Q ≤ n) (h2 : n < (M + 1) * (Q + 1)) :
    ∑ q ∈ Ioc Q n, Λ q * ((n / q : ℕ) : ℝ) = ∑ m ∈ Ioc 0 M, (psiN (n / m) - psiN Q) := by
  have hcard : ∀ q ∈ Ioc Q n, ((n / q : ℕ) : ℝ) = ∑ m ∈ Ioc 0 M, if q ≤ n / m then (1 : ℝ) else 0 := by
    intro q hq
    rw [mem_Ioc] at hq
    have hq0 : 0 < q := by omega
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have : {m ∈ Ioc 0 M | q ≤ n / m} = Ioc 0 (n / q) := by
      ext m
      simp only [mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨hm0, _⟩, hqm⟩
        exact ⟨hm0, (Nat.le_div_iff_mul_le hq0).mpr (by
          have := (Nat.le_div_iff_mul_le hm0).mp hqm
          rw [mul_comm]; exact this)⟩
      · rintro ⟨hm0, hmq⟩
        have hmq' : m * q ≤ n := (Nat.le_div_iff_mul_le hq0).mp hmq
        have hM : n / q < M + 1 := by
          rw [Nat.div_lt_iff_lt_mul hq0]
          exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ (by omega))
        exact ⟨⟨hm0, by omega⟩, (Nat.le_div_iff_mul_le hm0).mpr (by rw [mul_comm]; exact hmq')⟩
    rw [this, Nat.card_Ioc, Nat.sub_zero]
  rw [sum_congr rfl (fun q hq => by rw [hcard q hq, mul_sum]), sum_comm]
  refine sum_congr rfl (fun m hm => ?_)
  rw [mem_Ioc] at hm
  have hQ : Q ≤ n / m := (Nat.le_div_iff_mul_le hm.1).mpr
    (le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_right Q hm.2) h1)
  rw [← psiN_sub hQ]
  have hf : {q ∈ Ioc Q n | q ≤ n / m} = Ioc Q (n / m) := by
    ext q
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨h, _⟩, h'⟩
      exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨⟨h, le_trans h' (Nat.div_le_self n m)⟩, h'⟩
  rw [← hf, sum_filter]
  refine sum_congr rfl (fun q _ => ?_)
  split_ifs <;> simp

theorem chebyshev_hyperbola (n M Q : ℕ) (hM : 1 ≤ M) (h1 : M * Q ≤ n) (h2 : n < (M + 1) * (Q + 1)) :
    ∑ k ∈ Ioc 0 n, Real.log k
      = ∑ m ∈ Ioc 0 M, psiN (n / m) + ∑ q ∈ Ioc 0 Q, Λ q * ((n / q : ℕ) : ℝ) - M * psiN Q := by
  have hQn : Q ≤ n := le_trans (Nat.le_mul_of_pos_left Q (by omega)) h1
  have hs := sum_Ioc_consecutive (fun q => Λ q * ((n / q : ℕ) : ℝ)) (Nat.zero_le Q) hQn
  rw [sum_log_eq, ← hs, sum_large n M Q h1 h2, sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul]
  simp only [Nat.sub_zero]
  ring

theorem cast_div_bounds (n : ℕ) {q : ℕ} (hq : 0 < q) :
    ((n / q : ℕ) : ℝ) ≤ (n : ℝ) / q ∧ (n : ℝ) / q ≤ ((n / q : ℕ) : ℝ) + 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_le_iff₀ hq']
  have h : n < (n / q + 1) * q := by
    have h1 := Nat.div_add_mod n q
    have h2 := Nat.mod_lt n hq
    nlinarith
  exact_mod_cast h.le

theorem functional_bounds (n M Q : ℕ) (hM : 1 ≤ M) (h1 : M * Q ≤ n) (h2 : n < (M + 1) * (Q + 1)) :
    0 ≤ ∑ m ∈ Ioc 0 M, psiN (n / m) + n * ∑ q ∈ Ioc 0 Q, Λ q / q - M * psiN Q
          - ∑ k ∈ Ioc 0 n, Real.log k
      ∧ ∑ m ∈ Ioc 0 M, psiN (n / m) + n * ∑ q ∈ Ioc 0 Q, Λ q / q - M * psiN Q
          - ∑ k ∈ Ioc 0 n, Real.log k ≤ psiN Q := by
  rw [chebyshev_hyperbola n M Q hM h1 h2]
  have e : ∑ m ∈ Ioc 0 M, psiN (n / m) + n * ∑ q ∈ Ioc 0 Q, Λ q / q - M * psiN Q
      - (∑ m ∈ Ioc 0 M, psiN (n / m) + ∑ q ∈ Ioc 0 Q, Λ q * ((n / q : ℕ) : ℝ) - M * psiN Q)
      = ∑ q ∈ Ioc 0 Q, Λ q * ((n : ℝ) / q - ((n / q : ℕ) : ℝ)) := by
    have h : ∑ q ∈ Ioc 0 Q, Λ q * ((n : ℝ) / q - ((n / q : ℕ) : ℝ))
        = (n : ℝ) * ∑ q ∈ Ioc 0 Q, Λ q / q - ∑ q ∈ Ioc 0 Q, Λ q * ((n / q : ℕ) : ℝ) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl (fun q _ => by ring)
    rw [h]
    ring
  rw [e]
  constructor
  · refine sum_nonneg (fun q hq => ?_)
    rw [mem_Ioc] at hq
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith [(cast_div_bounds n hq.1).1])
  · unfold psiN
    refine sum_le_sum (fun q hq => ?_)
    rw [mem_Ioc] at hq
    have := (cast_div_bounds n hq.1).2
    have hΛ : (0 : ℝ) ≤ Λ q := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith

end

end TableHyperbola
