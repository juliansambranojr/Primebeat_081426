/-
TableSplit — the integers up to n, split by largest prime factor.
Block B7.4 of `lean_stage3/design/table_side.md`, design slug
`table_side.md#b74`. 2026-12-01.

  smoothCount n s      the integers 2 ≤ k ≤ n whose prime factors are all ≤ s
  bigPairs n s         the pairs (m, p): 1 ≤ m ≤ s, p prime, s < p ≤ n / m
  card_primes_Ioc      a ≤ b ⊢ #{p ∈ (a, b] | p prime} + π a = π b
  card_bigPairs        S1 s·s ≤ n ⊢ #bigPairs n s + s·π s = Σ_{m ∈ [1, s]} π(n / m)
  card_nonsmooth       S2 n < (s+1)·(s+1) ⊢ #bigPairs n s = #{k ∈ [2, n] | k has a prime factor > s}
  split                S0 1 ≤ n, S1, S2 ⊢ n + s·π s = 1 + Σ_{m ∈ [1, s]} π(n / m) + smoothCount n s
  split_sqrt           S0 ⊢ the same at s = Nat.sqrt n

The sizes. The statement is an identity in ℕ, so nothing is lost. An integer k ≤ n < (s+1)² has at
most one prime factor above s, counted with multiplicity: two would multiply to at least (s+1)².
So k = m·p with p > s has one such pair, and m ≤ s. The term m = 1 of the sum is π n.

The table's exactness enters as `Nat.card_Icc`: the integers 2..n number n − 1.

What the next slice needs: the smooth count through the primes up to s, and a bound on the signed
sum over the points n / m that does not go term by term.

Pinned: card_bigPairs, card_nonsmooth, split, split_sqrt.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Mathlib

namespace TableSplit

open Finset

noncomputable section

open Classical in
/-- **The smooth count.** The integers `2 ≤ k ≤ n` whose prime factors are all at most `s`. -/
def smoothCount (n s : ℕ) : ℕ :=
  #{k ∈ Icc 2 n | ∀ p : ℕ, p.Prime → p ∣ k → p ≤ s}

/-- **The pairs with a large prime.** The pairs `(m, p)` with `1 ≤ m ≤ s`, `p` prime and
`s < p ≤ n / m`. -/
def bigPairs (n s : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 s).sigma (fun m => {p ∈ Ioc s (n / m) | p.Prime})

/-- **The primes of an interval.** The primes in `(a, b]` number `π b − π a`. -/
theorem card_primes_Ioc {a b : ℕ} (hab : a ≤ b) :
    #{p ∈ Ioc a b | p.Prime} + Nat.primeCounting a = Nat.primeCounting b := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [← card_union_of_disjoint, ← filter_union]
  · congr 1
    ext x
    simp only [mem_filter, mem_union, mem_Ioc, mem_range]
    constructor
    · rintro ⟨h | h, hp⟩ <;> exact ⟨by omega, hp⟩
    · rintro ⟨h, hp⟩
      exact ⟨by omega, hp⟩
  · refine disjoint_left.mpr (fun x hx hy => ?_)
    simp only [mem_filter, mem_Ioc, mem_range] at hx hy
    omega

/-- **The pairs, counted by `m`.** The pairs number `Σ_{m ≤ s} (π(n / m) − π s)`. -/
theorem card_bigPairs (n s : ℕ) (hs : s * s ≤ n) :
    #(bigPairs n s) + s * Nat.primeCounting s = ∑ m ∈ Icc 1 s, Nat.primeCounting (n / m) := by
  have h1 : ∑ m ∈ Icc 1 s, (#{p ∈ Ioc s (n / m) | p.Prime} + Nat.primeCounting s)
      = ∑ m ∈ Icc 1 s, Nat.primeCounting (n / m) := by
    refine sum_congr rfl (fun m hm => ?_)
    rw [mem_Icc] at hm
    refine card_primes_Ioc ?_
    rw [Nat.le_div_iff_mul_le (by omega)]
    exact le_trans (Nat.mul_le_mul_left s hm.2) hs
  rw [← h1, sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, bigPairs, card_sigma]
  simp

open Classical in
/-- **The pairs are the integers with a large prime factor.** For `n < (s + 1)²` the map
`(m, p) ↦ m·p` is a bijection from the pairs onto the integers `2 ≤ k ≤ n` that have a prime
factor above `s`. -/
theorem card_nonsmooth (n s : ℕ) (hn : n < (s + 1) * (s + 1)) :
    #(bigPairs n s) = #{k ∈ Icc 2 n | ¬ ∀ p : ℕ, p.Prime → p ∣ k → p ≤ s} := by
  refine card_bij (fun q _ => q.1 * q.2) ?_ ?_ ?_
  · rintro ⟨m, p⟩ hq
    simp only [bigPairs, mem_sigma, mem_Icc, mem_filter, mem_Ioc] at hq
    obtain ⟨⟨hm1, hms⟩, ⟨hsp, hpn⟩, hp⟩ := hq
    have hmp : p * m ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hpn
    have h2 : 2 ≤ m * p := le_trans hp.two_le (Nat.le_mul_of_pos_left p (by omega))
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨h2, by rw [mul_comm]; exact hmp⟩, fun h => ?_⟩
    have := h p hp (Dvd.intro_left m rfl)
    omega
  · rintro ⟨m, p⟩ hq ⟨m', p'⟩ hq' heq
    simp only [bigPairs, mem_sigma, mem_Icc, mem_filter, mem_Ioc] at hq hq'
    obtain ⟨⟨hm1, hms⟩, ⟨hsp, hpn⟩, hp⟩ := hq
    obtain ⟨⟨hm1', hms'⟩, ⟨hsp', hpn'⟩, hp'⟩ := hq'
    simp only at heq
    have hpp : p = p' := by
      have hd : p ∣ m' * p' := ⟨m, by rw [← heq, mul_comm]⟩
      rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
      · have := Nat.le_of_dvd (by omega) h
        omega
      · exact (Nat.prime_dvd_prime_iff_eq hp hp').mp h
    subst hpp
    have hmm : m = m' := Nat.eq_of_mul_eq_mul_right hp.pos heq
    subst hmm
    rfl
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨⟨hk2, hkn⟩, hns⟩ := hk
    push Not at hns
    obtain ⟨p, hp, ⟨m, rfl⟩, hsp⟩ := hns
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; omega
      · exact h
    have hms : m ≤ s := by
      by_contra hcon
      have : (s + 1) * (s + 1) ≤ p * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    refine ⟨⟨m, p⟩, ?_, mul_comm m p⟩
    simp only [bigPairs, mem_sigma, mem_Icc, mem_filter, mem_Ioc]
    exact ⟨⟨hm1, hms⟩, ⟨hsp, (Nat.le_div_iff_mul_le (by omega)).mpr hkn⟩, hp⟩

/-- **The split by largest prime factor.** For `s² ≤ n < (s + 1)²`, the integers up to `n` are `1`,
the pairs, and the smooth integers. -/
theorem split (n s : ℕ) (hn1 : 1 ≤ n) (hs : s * s ≤ n) (hn : n < (s + 1) * (s + 1)) :
    n + s * Nat.primeCounting s
      = 1 + (∑ m ∈ Icc 1 s, Nat.primeCounting (n / m)) + smoothCount n s := by
  classical
  have h1 := card_bigPairs n s hs
  have h2 := card_nonsmooth n s hn
  have h3 := card_filter_add_card_filter_not (s := Icc 2 n)
    (fun k => ∀ p : ℕ, p.Prime → p ∣ k → p ≤ s)
  rw [Nat.card_Icc] at h3
  unfold smoothCount
  omega

/-- **The split at `s = √n`.** -/
theorem split_sqrt (n : ℕ) (hn1 : 1 ≤ n) :
    n + Nat.sqrt n * Nat.primeCounting (Nat.sqrt n)
      = 1 + (∑ m ∈ Icc 1 (Nat.sqrt n), Nat.primeCounting (n / m)) + smoothCount n (Nat.sqrt n) :=
  split n (Nat.sqrt n) hn1 (Nat.sqrt_le n) (Nat.lt_succ_sqrt n)

/-- info: 'TableSplit.card_bigPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_bigPairs

/-- info: 'TableSplit.card_nonsmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms card_nonsmooth

/-- info: 'TableSplit.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split

/-- info: 'TableSplit.split_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_sqrt

end

end TableSplit
