import Stage3.CompositeSplit

open Finset SieveExact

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

theorem side_prod (T : Finset ℕ) : side (∏ p ∈ T, p) = ∏ p ∈ T, side p := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [side]
  | insert a T ha ih => rw [prod_insert ha, prod_insert ha, side_mul, ih]

/-- The lattice total up to `k`. It holds no primes. -/
def sideTotal (k : ℕ) : ℤ := ∑ m ∈ Icc 1 k, side m

/-- Inclusion and exclusion with a weight. -/
lemma sum_filter_not_dvd (f : ℕ → ℤ) (A s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∑ n ∈ A.filter (fun n => ∀ p ∈ s, ¬ p ∣ n), f n =
      ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * ∑ n ∈ A.filter (fun n => (∏ p ∈ T, p) ∣ n), f n := by
  have key : ∀ n, (if ∀ p ∈ s, ¬ p ∣ n then (1 : ℤ) else 0) =
      ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * (if (∏ p ∈ T, p) ∣ n then 1 else 0) := by
    intro n
    rw [← Finset.prod_boole]
    have h1 : ∏ p ∈ s, (if ¬ p ∣ n then (1 : ℤ) else 0) =
        ∏ p ∈ s, ((fun _ => (1 : ℤ)) p - (fun p => if p ∣ n then (1 : ℤ) else 0) p) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases h : p ∣ n <;> simp [h]
    rw [h1, Finset.prod_sub]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_powerset] at hT
    simp only [Finset.prod_const_one, mul_one]
    rw [Finset.prod_boole]
    congr 1
    exact if_congr (forall_dvd_iff_prod_dvd T (fun p hp => hs p (hT hp)) n) rfl rfl
  have h2 : ∑ n ∈ A.filter (fun n => ∀ p ∈ s, ¬ p ∣ n), f n
      = ∑ n ∈ A, f n * (if ∀ p ∈ s, ¬ p ∣ n then (1 : ℤ) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [h2]
  simp_rw [key, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> ring

/-- The multiples of `d` up to `N`, with their sides: the side of `d` times the lattice total
at `N / d`. -/
lemma sum_side_multiples (N d : ℕ) (hd : 0 < d) :
    ∑ n ∈ (Icc 1 N).filter (fun n => d ∣ n), side n = side d * sideTotal (N / d) := by
  have himg : (Icc 1 N).filter (fun n => d ∣ n) = (Icc 1 (N / d)).image (fun m => d * m) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, hN⟩, m, rfl⟩
      refine ⟨m, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at h1), ?_⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le hd, mul_comm]; exact hN
    · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
      rw [Nat.le_div_iff_mul_le hd, mul_comm] at hmN
      exact ⟨⟨Nat.mul_pos hd hm1, hmN⟩, dvd_mul_right d m⟩
  rw [himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd h), sideTotal,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => side_mul d m

/-- **The sided sieve.** The survivors of the sieve, with their sides, are the signed sum over the
sets `T` of primes up to `√N` of the side of `∏ T` times the lattice total at `N / ∏ T`. -/
theorem side_sieve (N : ℕ) :
    ∑ n ∈ survivors N, side n =
      ∑ T ∈ (smallPrimes N).powerset,
        (-1 : ℤ) ^ T.card * (side (∏ p ∈ T, p) * sideTotal (N / ∏ p ∈ T, p)) := by
  unfold survivors
  rw [sum_filter_not_dvd side _ _ (fun p hp => prime_of_mem_smallPrimes hp)]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [sum_side_multiples]
  exact Finset.prod_pos fun p hp =>
    (prime_of_mem_smallPrimes (Finset.mem_powerset.mp hT hp)).pos

/-- **The smooth part is zero.** From `N = 49` on, the signed sides of the products add to `0`:
the prime `7` is on the `6k+1` side. -/
theorem side_smooth_zero (N : ℕ) (hN : 49 ≤ N) :
    ∑ T ∈ (smallPrimes N).powerset, (-1 : ℤ) ^ T.card * side (∏ p ∈ T, p) = 0 := by
  have h7 : 7 ∈ smallPrimes N := by
    unfold smallPrimes
    rw [mem_filter, mem_range]
    refine ⟨?_, by norm_num⟩
    have : 7 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    omega
  have hprod : ∏ p ∈ smallPrimes N, ((fun _ => (1 : ℤ)) p - side p) = 0 :=
    Finset.prod_eq_zero h7 (by simp [side])
  rw [Finset.prod_sub] at hprod
  rw [← hprod]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [Finset.prod_const_one, mul_one]
  rw [side_prod]

/-- **The prime race above the square root, as rounding alone.** For `49 ≤ N`, the sides of the
primes in `(√N, N]` add to `-1` plus the sided sieve sum, and any constant `c` may be taken from
every lattice total. -/
theorem race_as_rounding (N : ℕ) (hN : 49 ≤ N) (c : ℤ) :
    ∑ n ∈ (Icc 1 N).filter (fun n => Nat.Prime n ∧ Nat.sqrt N < n), side n
      = -1 + ∑ T ∈ (smallPrimes N).powerset,
          (-1 : ℤ) ^ T.card * (side (∏ p ∈ T, p) * (sideTotal (N / ∏ p ∈ T, p) - c)) := by
  have h1 := side_sieve N
  rw [survivors_eq N (by omega), Finset.sum_insert (by simp [Nat.not_prime_one])] at h1
  have h0 := side_smooth_zero N hN
  have hsplit : ∑ T ∈ (smallPrimes N).powerset,
      (-1 : ℤ) ^ T.card * (side (∏ p ∈ T, p) * (sideTotal (N / ∏ p ∈ T, p) - c))
      = (∑ T ∈ (smallPrimes N).powerset,
          (-1 : ℤ) ^ T.card * (side (∏ p ∈ T, p) * sideTotal (N / ∏ p ∈ T, p)))
        - c * ∑ T ∈ (smallPrimes N).powerset, (-1 : ℤ) ^ T.card * side (∏ p ∈ T, p) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun T _ => by ring
  rw [hsplit, h0, ← h1]
  simp [side]

#print axioms race_as_rounding
