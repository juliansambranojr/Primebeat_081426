import Stage3.CompositeSplit

open Finset SieveExact CompositeSplit
open scoped Classical

/-- The side of the `6k ± 1` lattice: `+1` at `6k+1`, `-1` at `6k-1`, `0` off the lattice. -/
def side (n : ℕ) : ℤ := if n % 6 = 1 then 1 else if n % 6 = 5 then -1 else 0

theorem side_mul (a b : ℕ) : side (a * b) = side a * side b := by
  unfold side
  have h := Nat.mul_mod a b 6
  have ha : a % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hb : b % 6 < 6 := Nat.mod_lt _ (by norm_num)
  generalize a % 6 = x at *
  generalize b % 6 = y at *
  rw [h]
  interval_cases x <;> interval_cases y <;> simp

/-- The lattice total up to `N` holds no primes: it is `0` or `1`. -/
theorem side_total (N : ℕ) :
    (∑ n ∈ Icc 1 N, side n = 0 ∧ (N % 6 = 0 ∨ N % 6 = 5)) ∨
    (∑ n ∈ Icc 1 N, side n = 1 ∧ (N % 6 = 1 ∨ N % 6 = 2 ∨ N % 6 = 3 ∨ N % 6 = 4)) := by
  induction N with
  | zero => left; simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hs : side (N + 1) = if (N + 1) % 6 = 1 then 1 else if (N + 1) % 6 = 5 then -1 else 0 := rfl
    rcases ih with ⟨h, hm⟩ | ⟨h, hm⟩
    · rw [h, hs]
      rcases hm with hm | hm
      · right; refine ⟨?_, by omega⟩
        rw [if_pos (by omega)]; norm_num
      · left; refine ⟨?_, by omega⟩
        rw [if_neg (by omega), if_neg (by omega)]; norm_num
    · rw [h, hs]
      by_cases h4 : N % 6 = 4
      · left; refine ⟨?_, by omega⟩
        rw [if_neg (by omega), if_pos (by omega)]; norm_num
      · right; refine ⟨?_, by omega⟩
        rw [if_neg (by omega), if_neg (by omega)]; norm_num

/-- **The pair identity on the lattice.** The prime race and the composite race add to `-1` or `0`. -/
theorem race_pair (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ (Icc 2 N).filter (fun n => n.Prime), side n)
      + (∑ n ∈ (Icc 2 N).filter (fun n => ¬ n.Prime), side n)
      = (∑ n ∈ Icc 1 N, side n) - 1 := by
  rw [Finset.sum_filter_add_sum_filter_not]
  have : Icc 1 N = insert 1 (Icc 2 N) := by
    ext n; simp only [mem_Icc, mem_insert]; omega
  rw [this, Finset.sum_insert (by simp)]
  simp [side]

/-- The numbers with least prime `p`, weighted by a multiplicative `f`: `f p` times the table's
rough numbers at the scale `N / p`, weighted by `f`. -/
theorem sum_least_prime (f : ℕ → ℤ) (hf : ∀ a b, f (a * b) = f a * f b) (N : ℕ) {p : ℕ}
    (hp : p.Prime) :
    ∑ n ∈ (Icc 2 N).filter (fun n => n.minFac = p), f n
      = f p * ∑ m ∈ (Icc 1 (N / p)).filter (fun m => ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ m), f m := by
  rw [least_prime_fiber N hp, Finset.sum_image (fun a _ b _ h => mul_right_injective₀ hp.ne_zero h),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => hf p m

/-- **The composite table with a weight, no signs from the sieve.** For multiplicative `f`, the
composites up to `N` weighted by `f`, with `f p` for each prime up to `√N`, are the sum over those
primes of `f p` times the weighted rough numbers at the scale `N / p`. -/
theorem composites_weighted (f : ℕ → ℤ) (hf : ∀ a b, f (a * b) = f a * f b) (N : ℕ) :
    (∑ n ∈ (Icc 2 N).filter (fun n => ¬ n.Prime), f n) + ∑ p ∈ smallPrimes N, f p
      = ∑ p ∈ smallPrimes N,
          f p * ∑ m ∈ (Icc 1 (N / p)).filter (fun m => ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ m), f m := by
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
  rw [← sum_least_prime f hf N hp'.2]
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

/-- **The prime race from the composite table.** The prime race on the `6k ± 1` lattice up to `N`
is the lattice total less one, less the composite table's weighted parts, plus the small primes. -/
theorem race_from_composites (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ (Icc 2 N).filter (fun n => n.Prime), side n
      = (∑ n ∈ Icc 1 N, side n) - 1 + ∑ p ∈ smallPrimes N, side p
        - ∑ p ∈ smallPrimes N,
            side p * ∑ m ∈ (Icc 1 (N / p)).filter (fun m => ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ m),
              side m := by
  have h1 := race_pair N hN
  have h2 := composites_weighted side side_mul N
  linarith

#print axioms race_from_composites
