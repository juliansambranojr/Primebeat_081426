/-
RoundSquare — the sieve's roundings at a row of the table, squared down one doubling. Block T17 of
`lean_stage3/design/table_to_proof.md`, design slug `table_to_proof.md#t17`. 2026-12-03.

  fract_nat_div         0 < q ⊢ fract (a / q) = (a mod q) / q
  pow_two_mod_sq        ⊢ 2^(2k) mod q = (2^k mod q)² mod q
  rounding_double       0 < q ⊢ fract (2^(2k) / q) = fract (q·fract (2^k / q)²)
  smallPrimes_double    ⊢ smallPrimes (2^(2m)) ⊆ smallPrimes (2^(2·2m))
  sieve_term_double     T ⊆ smallPrimes (2^(2m)) ⊢ T ⊆ smallPrimes (2^(2·2m)) ∧
                          fract (2^(2·2m) / ∏T) = fract (∏T·fract (2^(2m) / ∏T)²)

The integers are used once. At a row `2^n` of the table every rounding of the sieve is a remainder over `∏T`, and
the remainder at `2^(2n)` is the square of the remainder at `2^n`. So each term of `netRounding` at row `4m` is read
from the same term at row `2m` by the map `x ↦ fract(q·x²)`.

OPEN: the sum. The terms whose sets hold a prime in `(2^m, 2^(2m)]` are new at row `4m` and have no term at row
`2m`. A bound on the wobble is `HalfSieve.WobbleSqrt`.

Pinned: rounding_double, sieve_term_double.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.HalfSieve

namespace RoundSquare

open Finset SieveExact

/-- A rounding of a natural number over a positive one is its remainder over the divisor. -/
theorem fract_nat_div (a q : ℕ) (hq : 0 < q) :
    Int.fract ((a : ℚ) / (q : ℚ)) = ((a % q : ℕ) : ℚ) / (q : ℚ) := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have e : (a : ℚ) = (q : ℚ) * ((a / q : ℕ) : ℚ) + ((a % q : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod a q).symm
  rw [e, add_div, mul_div_cancel_left₀ _ hq'.ne', Int.fract_natCast_add, Int.fract_eq_self]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hq']
  exact_mod_cast Nat.mod_lt a hq

/-- **The squaring of the remainders.** `2^(2k) mod q` is the square of `2^k mod q`, mod `q`. -/
theorem pow_two_mod_sq (q k : ℕ) : 2 ^ (2 * k) % q = (2 ^ k % q) ^ 2 % q := by
  rw [← Nat.pow_mod, ← pow_mul, mul_comm]

/-- **A rounding at the doubled exponent is the square of the rounding, scaled by `q`.** -/
theorem rounding_double (q k : ℕ) (hq : 0 < q) :
    Int.fract (((2 ^ (2 * k) : ℕ) : ℚ) / (q : ℚ))
      = Int.fract ((q : ℚ) * (Int.fract (((2 ^ k : ℕ) : ℚ) / (q : ℚ))) ^ 2) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [fract_nat_div _ _ hq, fract_nat_div _ _ hq]
  have e : (q : ℚ) * (((2 ^ k % q : ℕ) : ℚ) / (q : ℚ)) ^ 2
      = (((2 ^ k % q) ^ 2 : ℕ) : ℚ) / (q : ℚ) := by
    rw [Nat.cast_pow]
    field_simp
  rw [e, fract_nat_div _ _ hq, pow_two_mod_sq]

/-- The sieve's primes at `2^(2m)` are among its primes at `2^(2·(2m))`. -/
theorem smallPrimes_double (m : ℕ) :
    smallPrimes (2 ^ (2 * m)) ⊆ smallPrimes (2 ^ (2 * (2 * m))) := by
  intro p hp
  unfold smallPrimes at hp ⊢
  rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
  refine ⟨lt_of_lt_of_le hp.1 (Nat.succ_le_succ (Nat.sqrt_le_sqrt ?_)), hp.2⟩
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **A term of the sieve, one doubling of the row down.** For a set `T` of the sieve's primes at
row `2m`, `T` is among the sieve's primes at row `4m`, and its rounding there is the rounding at row
`2m` squared and scaled by `∏ T`, taken mod one. -/
theorem sieve_term_double {m : ℕ} {T : Finset ℕ} (hT : T ⊆ smallPrimes (2 ^ (2 * m))) :
    T ⊆ smallPrimes (2 ^ (2 * (2 * m))) ∧
      Int.fract (((2 ^ (2 * (2 * m)) : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ))
        = Int.fract (((∏ p ∈ T, p : ℕ) : ℚ)
            * (Int.fract (((2 ^ (2 * m) : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ))) ^ 2) := by
  have hpos : 0 < ∏ p ∈ T, p := by
    refine Finset.prod_pos fun p hp => ?_
    have h := hT hp
    unfold smallPrimes at h
    exact (Finset.mem_filter.mp h).2.pos
  exact ⟨hT.trans (smallPrimes_double m), rounding_double _ _ hpos⟩


/-- info: 'RoundSquare.rounding_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rounding_double

/-- info: 'RoundSquare.sieve_term_double' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sieve_term_double

