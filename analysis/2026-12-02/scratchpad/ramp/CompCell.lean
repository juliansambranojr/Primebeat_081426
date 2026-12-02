import Stage3.CompositeSplit

open Finset SieveExact CompositeSplit
open scoped Classical

/-- The numbers with least prime `p`, under any weight `f`. -/
theorem sum_least_prime' (f : ℕ → ℤ) (N : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ n ∈ (Icc 2 N).filter (fun n => n.minFac = p), f n
      = ∑ m ∈ (Icc 1 (N / p)).filter (fun m => ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ m), f (p * m) := by
  rw [least_prime_fiber N hp, Finset.sum_image (fun a _ b _ h => mul_right_injective₀ hp.ne_zero h)]

/-- The composite table under any weight `f`: every composite once, under its least prime. -/
theorem composites_any_weight (f : ℕ → ℤ) (N : ℕ) :
    (∑ n ∈ (Icc 2 N).filter (fun n => ¬ n.Prime), f n) + ∑ p ∈ smallPrimes N, f p
      = ∑ p ∈ smallPrimes N,
          ∑ m ∈ (Icc 1 (N / p)).filter (fun m => ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ m), f (p * m) := by
  have hfib : ∑ n ∈ (Icc 2 N).filter (fun n => ¬ n.Prime), f n
      = ∑ p ∈ smallPrimes N, ∑ n ∈ (Icc 2 N).filter (fun n => ¬ n.Prime ∧ n.minFac = p), f n := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac) (t := smallPrimes N)]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.filter_filter]
    · intro n hn
      rw [mem_filter, mem_Icc] at hn
      exact minFac_mem_smallPrimes hn.1.1 hn.1.2 hn.2
  rw [hfib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := hp
  unfold smallPrimes at hp'
  rw [mem_filter, mem_range] at hp'
  have hpN : p ≤ N := by
    have := Nat.sqrt_le_self N
    omega
  rw [← sum_least_prime' f N hp'.2]
  have hins : (Icc 2 N).filter (fun n => n.minFac = p)
      = insert p ((Icc 2 N).filter (fun n => ¬ n.Prime ∧ n.minFac = p)) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_insert]
    constructor
    · rintro ⟨hI, hmin⟩
      by_cases hn : n.Prime
      · left; rw [← hmin, Nat.Prime.minFac_eq hn]
      · right; exact ⟨hI, hn, hmin⟩
    · rintro (rfl | ⟨hI, _, hmin⟩)
      · exact ⟨⟨hp'.2.two_le, hpN⟩, Nat.Prime.minFac_eq hp'.2⟩
      · exact ⟨hI, hmin⟩
  have hnot : p ∉ (Icc 2 N).filter (fun n => ¬ n.Prime ∧ n.minFac = p) := by
    rw [mem_filter]; rintro ⟨_, hnp, _⟩; exact hnp hp'.2
  rw [hins, Finset.sum_insert hnot]; ring

/-- **The weight of a cell, from the composite table.** The composites up to `N` in the class `c`
modulo `Q`, with the primes up to `√N` of that class, are the sum over the primes `p` up to `√N` of
the rough numbers `m` up to `N / p` with `p * m` in the class `c`. -/
theorem composites_cell (Q c N : ℕ) :
    ((((Icc 2 N).filter (fun n => ¬ n.Prime)).filter (fun n => n % Q = c)).card : ℤ)
        + (((smallPrimes N).filter (fun p => p % Q = c)).card : ℤ)
      = ∑ p ∈ smallPrimes N,
          ((((Icc 1 (N / p)).filter (fun m => ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ m)).filter
            (fun m => (p * m) % Q = c)).card : ℤ) := by
  have h := composites_any_weight (fun n => if n % Q = c then 1 else 0) N
  simp only [Finset.sum_boole] at h
  exact h

#print axioms composites_cell
