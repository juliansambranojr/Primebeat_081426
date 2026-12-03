/-
RowTower — the sieve's roundings down the rows of the table: one step for all the old terms, the slack of the
new primes, and the tower the steps make. Block T20 of `lean_stage3/design/table_to_proof.md`, design slug
`table_to_proof.md#t20`. 2026-12-03.

  term_repeat       T ⊆ P, 2^D ≡ 1 mod oddCore P, 1 ≤ m ⊢ the term over ∏T at row m + k·D is its term at row m
  pattern_step      1 ≤ n ⊢ netRounding (2^(n + k·D)) = netRounding (2^n) + newTerms P (2^(n + k·D)),
                    P the primes of row n, D = step P
  pattern_and_slack 1 ≤ n ⊢ ∃ D ≥ 1, the same for every k
  step_dvd_rows     n ≤ n' ⊢ step of row n ∣ step of row n'
  slack_split       P ⊆ Q ⊢ newTerms P N = midTerms P Q N + newTerms Q N
  mid_repeat        Q ⊆ primes of row m, 1 ≤ m ⊢ midTerms P Q (2^(m + k·step Q)) = midTerms P Q (2^m)
  tower_step        1 ≤ n ≤ n', step of row n ∣ n' + k·D' − n ⊢ netRounding (2^(n' + k·D'))
                    = netRounding (2^n) + midTerms (row n) (row n') (2^n') + newTerms (row n') (2^(n' + k·D'))

The step of a set of primes is the order of 2 mod the product of its odd primes. T18 gave each term its own
period; here all the terms built from the primes of one row come back together. The steps nest, so the slack of
one row splits into a level that repeats with the next row's step and a smaller slack. Identities; no bound.
-/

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

/-- The step of a set of primes: the order of `2` mod its odd core. -/
noncomputable abbrev step (P : Finset ℕ) : ℕ := orderOf (2 : ZMod (oddCore P))

/-- **The pattern and the slack, at the step of the row.** At row `n + k·D`, with `D` the step of the primes
of row `n`, the rounding sum is the rounding sum of row `n` plus the terms whose sets hold a prime that joined
the sieve after row `n`. -/
theorem pattern_step {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    netRounding (2 ^ (n + k * step (smallPrimes (2 ^ n))))
      = netRounding (2 ^ n) + newTerms (smallPrimes (2 ^ n)) (2 ^ (n + k * step (smallPrimes (2 ^ n)))) := by
  set P := smallPrimes (2 ^ n) with hPdef
  have hP : ∀ p ∈ P, p.Prime := fun p hp => smallPrimes_prime hp
  obtain ⟨-, hD⟩ := step_exists hP
  have hsub : P ⊆ smallPrimes (2 ^ (n + k * step P)) :=
    smallPrimes_mono (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold netRounding newTerms
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun T => T ⊆ P)]
  congr 1
  have hfilt : (smallPrimes (2 ^ (n + k * step P))).powerset.filter (fun T => T ⊆ P) = P.powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hsub, h⟩⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mem_powerset] at hT
  rw [term_repeat hP hT hD hn k]

/-- **The pattern and the slack.** The same, with the step named as a number `D ≥ 1`. -/
theorem pattern_and_slack {n : ℕ} (hn : 1 ≤ n) :
    ∃ D, 1 ≤ D ∧ ∀ k : ℕ,
      netRounding (2 ^ (n + k * D))
        = netRounding (2 ^ n) + newTerms (smallPrimes (2 ^ n)) (2 ^ (n + k * D)) :=
  ⟨_, (step_exists fun _ hp => smallPrimes_prime (N := 2 ^ n) hp).1, pattern_step hn⟩

/-- **The steps nest.** If `P ⊆ Q`, the step of `P` divides the step of `Q`. -/
theorem step_dvd {P Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (hPQ : P ⊆ Q) : step P ∣ step Q := by
  have hdvd : oddCore P ∣ oddCore Q :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset_erase 2 hPQ)
  obtain ⟨-, hD⟩ := step_exists hQ
  apply orderOf_dvd_of_pow_eq_one
  have h1 : 2 ^ step Q ≡ 1 [MOD oddCore P] := Nat.ModEq.of_dvd hdvd hD
  have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
  push_cast at h2
  exact h2

/-- **The steps nest down the rows.** For `n ≤ n'`, the step of row `n` divides the step of row `n'`. -/
theorem step_dvd_rows {n n' : ℕ} (h : n ≤ n') :
    step (smallPrimes (2 ^ n)) ∣ step (smallPrimes (2 ^ n')) :=
  step_dvd (fun p hp => smallPrimes_prime hp)
    (smallPrimes_mono (Nat.pow_le_pow_right (by norm_num) h))

/-- The terms at row `N` whose sets lie in `Q` and hold a prime outside `P`. -/
def midTerms (P Q : Finset ℕ) (N : ℕ) : ℚ :=
  ∑ T ∈ (smallPrimes N).powerset.filter (fun T => T ⊆ Q ∧ ¬ T ⊆ P),
    (-1 : ℚ) ^ T.card * Int.fract ((N : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ))

/-- **The slack splits.** For `P ⊆ Q`, the slack over `P` is the middle terms plus the slack over `Q`. -/
theorem slack_split {P Q : Finset ℕ} (hPQ : P ⊆ Q) (N : ℕ) :
    newTerms P N = midTerms P Q N + newTerms Q N := by
  unfold newTerms midTerms
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun T => T ⊆ Q), Finset.filter_filter,
    Finset.filter_filter]
  congr 1
  · refine Finset.sum_congr (Finset.filter_congr fun T _ => ?_) fun _ _ => rfl
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  · refine Finset.sum_congr (Finset.filter_congr fun T _ => ?_) fun _ _ => rfl
    exact ⟨fun h => h.2, fun h => ⟨fun hP => h (hP.trans hPQ), h⟩⟩

/-- **The middle terms repeat with the step of `Q`.** -/
theorem mid_repeat {P Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {m : ℕ} (hm : 1 ≤ m)
    (hQm : Q ⊆ smallPrimes (2 ^ m)) (k : ℕ) :
    midTerms P Q (2 ^ (m + k * step Q)) = midTerms P Q (2 ^ m) := by
  obtain ⟨-, hD⟩ := step_exists hQ
  have hidx : ∀ N, Q ⊆ smallPrimes N →
      (smallPrimes N).powerset.filter (fun T => T ⊆ Q ∧ ¬ T ⊆ P)
        = Q.powerset.filter (fun T => ¬ T ⊆ P) := by
    intro N hN; ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨h.1.trans hN, h.1, h.2⟩⟩
  have hQm' : Q ⊆ smallPrimes (2 ^ (m + k * step Q)) :=
    hQm.trans (smallPrimes_mono (Nat.pow_le_pow_right (by norm_num) (by omega)))
  unfold midTerms
  rw [hidx _ hQm', hidx _ hQm]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  rw [term_repeat hQ hT.1 hD hm k]

/-- **The tower, one level.** At rows `n ≤ n'`, every row `n' + k·D'`, with `D'` the step of row `n'`, is
also a row `n + k'·D` with `D` the step of row `n`; its rounding sum is the rounding sum of row `n`, plus the
middle terms of the level from `n` to `n'` (which repeat with `D'`), plus the slack over row `n'`. -/
theorem tower_step {n n' : ℕ} (hn : 1 ≤ n) (h : n ≤ n') (k : ℕ)
    (hD : step (smallPrimes (2 ^ n)) ∣ n' + k * step (smallPrimes (2 ^ n')) - n) :
    netRounding (2 ^ (n' + k * step (smallPrimes (2 ^ n'))))
      = netRounding (2 ^ n)
        + midTerms (smallPrimes (2 ^ n)) (smallPrimes (2 ^ n')) (2 ^ n')
        + newTerms (smallPrimes (2 ^ n')) (2 ^ (n' + k * step (smallPrimes (2 ^ n')))) := by
  obtain ⟨j, hj⟩ := hD
  have hk : n ≤ n' + k * step (smallPrimes (2 ^ n')) := le_trans h (Nat.le_add_right _ _)
  have hrow : n' + k * step (smallPrimes (2 ^ n')) = n + j * step (smallPrimes (2 ^ n)) := by
    rw [mul_comm j]; omega
  have hsub : smallPrimes (2 ^ n) ⊆ smallPrimes (2 ^ n') :=
    smallPrimes_mono (Nat.pow_le_pow_right (by norm_num) h)
  have hQ : ∀ p ∈ smallPrimes (2 ^ n'), p.Prime := fun p hp => smallPrimes_prime hp
  calc netRounding (2 ^ (n' + k * step (smallPrimes (2 ^ n'))))
      = netRounding (2 ^ (n + j * step (smallPrimes (2 ^ n)))) := by rw [hrow]
    _ = netRounding (2 ^ n) + newTerms (smallPrimes (2 ^ n)) (2 ^ (n + j * step (smallPrimes (2 ^ n)))) :=
        pattern_step hn j
    _ = netRounding (2 ^ n) + newTerms (smallPrimes (2 ^ n)) (2 ^ (n' + k * step (smallPrimes (2 ^ n')))) := by
        rw [hrow]
    _ = netRounding (2 ^ n)
        + (midTerms (smallPrimes (2 ^ n)) (smallPrimes (2 ^ n')) (2 ^ (n' + k * step (smallPrimes (2 ^ n'))))
          + newTerms (smallPrimes (2 ^ n')) (2 ^ (n' + k * step (smallPrimes (2 ^ n'))))) := by
        rw [slack_split hsub]
    _ = _ := by rw [mid_repeat hQ (le_trans hn h) subset_rfl k]; ring

/-- info: 'RowPattern.pattern_and_slack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pattern_and_slack

/-- info: 'RowPattern.step_dvd_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_dvd_rows

/-- info: 'RowPattern.slack_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slack_split

/-- info: 'RowPattern.mid_repeat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mid_repeat

/-- info: 'RowPattern.tower_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tower_step

end RowPattern
