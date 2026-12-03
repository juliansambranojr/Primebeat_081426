import Stage3.RoundPeriod

namespace RowPattern

open Finset SieveExact

/-- The product of the odd primes of a set. -/
def oddCore (P : Finset ℕ) : ℕ := ∏ p ∈ P.erase 2, p

theorem smallPrimes_prime {N p : ℕ} (h : p ∈ smallPrimes N) : p.Prime := by
  unfold smallPrimes at h; exact (Finset.mem_filter.mp h).2

theorem prod_pos_of_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) : 0 < ∏ p ∈ T, p :=
  Finset.prod_pos fun p hp => (hT p hp).pos

theorem smallPrimes_mono {a b : ℕ} (h : a ≤ b) : smallPrimes a ⊆ smallPrimes b := by
  intro p hp
  unfold smallPrimes at hp ⊢
  rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨lt_of_lt_of_le hp.1 (Nat.succ_le_succ (Nat.sqrt_le_sqrt h)), hp.2⟩

/-- A shift by a multiple of a period mod `c` is a period mod each divisor of `c`. -/
theorem shift_of_dvd {q c D : ℕ} (hq : 0 < q) (hqc : q ∣ c) (hD : 2 ^ D % c = 1 % c) (m k : ℕ) :
    Int.fract (((2 ^ (m + k * D) : ℕ) : ℚ) / (q : ℚ)) = Int.fract (((2 ^ m : ℕ) : ℚ) / (q : ℚ)) := by
  apply RoundPeriod.rounding_shift q m _ hq
  have h1 : 2 ^ D ≡ 1 [MOD q] := Nat.ModEq.of_dvd hqc hD
  have h2 : (2 ^ D) ^ k ≡ 1 ^ k [MOD q] := Nat.ModEq.pow k h1
  rw [one_pow, ← pow_mul, mul_comm] at h2
  exact h2

/-- **An old term repeats.** A set `T` of primes of `P`, at a row `m ≥ 1`, has the same rounding at
row `m + k·D` whenever `2^D` is one mod the odd core of `P`. -/
theorem term_repeat {P T : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hT : T ⊆ P) {D : ℕ}
    (hD : 2 ^ D % oddCore P = 1 % oddCore P) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    Int.fract (((2 ^ (m + k * D) : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ))
      = Int.fract (((2 ^ m : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ)) := by
  have hTp : ∀ p ∈ T, p.Prime := fun p hp => hP p (hT hp)
  have hdvd : ∏ p ∈ T.erase 2, p ∣ oddCore P :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset_erase 2 hT)
  have hpos' : 0 < ∏ p ∈ T.erase 2, p :=
    prod_pos_of_primes fun p hp => hTp p (Finset.mem_of_mem_erase hp)
  by_cases h2 : 2 ∈ T
  · have hsplit : ∏ p ∈ T, p = 2 * ∏ p ∈ T.erase 2, p := (Finset.mul_prod_erase T id h2).symm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hsplit, show m' + 1 + k * D = (m' + k * D) + 1 by ring, RoundPeriod.rounding_even,
      RoundPeriod.rounding_even, shift_of_dvd hpos' hdvd hD]
  · have he : T.erase 2 = T := Finset.erase_eq_of_notMem h2
    rw [he] at hdvd hpos'
    exact shift_of_dvd hpos' hdvd hD m k

/-- The odd core of a set of primes is prime to `2`. -/
theorem oddCore_coprime {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : Nat.Coprime 2 (oddCore P) := by
  refine Nat.Coprime.prod_right fun p hp => ?_
  exact (Nat.coprime_primes Nat.prime_two (hP p (Finset.mem_of_mem_erase hp))).mpr
    fun e => (Finset.ne_of_mem_erase hp) e.symm

/-- **The step of the pattern.** For a set of primes, the order `D` of `2` mod its odd core is at least
`1`, and `2^D` is one mod the core. -/
theorem step_exists {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    1 ≤ orderOf (2 : ZMod (oddCore P)) ∧
      2 ^ orderOf (2 : ZMod (oddCore P)) % oddCore P = 1 % oddCore P := by
  have hpos : 0 < oddCore P := prod_pos_of_primes fun p hp => hP p (Finset.mem_of_mem_erase hp)
  refine ⟨(RoundPeriod.rounding_period _ 0 hpos (oddCore_coprime hP)).1, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  exact pow_orderOf_eq_one _

/-- The terms at row `N` whose sets hold a prime outside `P`. -/
def newTerms (P : Finset ℕ) (N : ℕ) : ℚ :=
  ∑ T ∈ (smallPrimes N).powerset.filter (fun T => ¬ T ⊆ P),
    (-1 : ℚ) ^ T.card * Int.fract ((N : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ))

/-- **The pattern and the slack.** At row `n + k·D`, with `D` the step of the primes of row `n`, the
rounding sum is the rounding sum of row `n` plus the terms whose sets hold a prime that joined the sieve
after row `n`. -/
theorem pattern_and_slack {n : ℕ} (hn : 1 ≤ n) :
    ∃ D, 1 ≤ D ∧ ∀ k : ℕ,
      netRounding (2 ^ (n + k * D))
        = netRounding (2 ^ n) + newTerms (smallPrimes (2 ^ n)) (2 ^ (n + k * D)) := by
  set P := smallPrimes (2 ^ n) with hPdef
  have hP : ∀ p ∈ P, p.Prime := fun p hp => smallPrimes_prime hp
  obtain ⟨hD1, hD⟩ := step_exists hP
  refine ⟨_, hD1, fun k => ?_⟩
  set D := orderOf (2 : ZMod (oddCore P))
  have hsub : P ⊆ smallPrimes (2 ^ (n + k * D)) :=
    smallPrimes_mono (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold netRounding newTerms
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun T => T ⊆ P)]
  congr 1
  have hfilt : (smallPrimes (2 ^ (n + k * D))).powerset.filter (fun T => T ⊆ P) = P.powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hsub, h⟩⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mem_powerset] at hT
  rw [term_repeat hP hT hD hn k]

end RowPattern

#print axioms RowPattern.pattern_and_slack
