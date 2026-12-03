import Stage3.RoundSquare

namespace RoundPeriod

open Finset SieveExact

/-- **The shift.** If `2^L` leaves remainder `1` mod `q`, the rounding at row `n + L` is the rounding at row `n`. -/
theorem rounding_shift (q n L : ℕ) (hq : 0 < q) (hL : 2 ^ L % q = 1 % q) :
    Int.fract (((2 ^ (n + L) : ℕ) : ℚ) / (q : ℚ)) = Int.fract (((2 ^ n : ℕ) : ℚ) / (q : ℚ)) := by
  rw [RoundSquare.fract_nat_div _ _ hq, RoundSquare.fract_nat_div _ _ hq, pow_add, Nat.mul_mod, hL,
    ← Nat.mul_mod, mul_one]

/-- **The period, by the order of `2`.** For `q` prime to `2`, the order `L` of `2` mod `q` is at least `1`,
and the rounding at row `n + L` is the rounding at row `n`. -/
theorem rounding_period (q n : ℕ) (hq : 0 < q) (h : Nat.Coprime 2 q) :
    1 ≤ orderOf (2 : ZMod q) ∧
      Int.fract (((2 ^ (n + orderOf (2 : ZMod q)) : ℕ) : ℚ) / (q : ℚ))
        = Int.fract (((2 ^ n : ℕ) : ℚ) / (q : ℚ)) := by
  haveI : NeZero q := ⟨hq.ne'⟩
  refine ⟨?_, rounding_shift q n _ hq ?_⟩
  · have hu : orderOf (2 : ZMod q) = orderOf (ZMod.unitOfCoprime 2 h) := by
      rw [← orderOf_units]; rfl
    rw [hu]
    exact orderOf_pos _
  · rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    exact pow_orderOf_eq_one _

/-- **The period, by Euler's totient.** For `q` prime to `2`, `φ q ≥ 1` and the rounding repeats after
`φ q` rows. -/
theorem rounding_totient (q n : ℕ) (hq : 0 < q) (h : Nat.Coprime 2 q) :
    1 ≤ Nat.totient q ∧
      Int.fract (((2 ^ (n + Nat.totient q) : ℕ) : ℚ) / (q : ℚ))
        = Int.fract (((2 ^ n : ℕ) : ℚ) / (q : ℚ)) :=
  ⟨Nat.totient_pos.mpr hq, rounding_shift q n _ hq (Nat.ModEq.pow_totient h)⟩

/-- **An even divisor.** The rounding of `2^(n+1)` over `2q` is the rounding of `2^n` over `q`. -/
theorem rounding_even (q n : ℕ) :
    Int.fract (((2 ^ (n + 1) : ℕ) : ℚ) / ((2 * q : ℕ) : ℚ))
      = Int.fract (((2 ^ n : ℕ) : ℚ) / (q : ℚ)) := by
  push_cast
  rw [pow_succ, mul_comm (2 : ℚ) (q : ℚ), mul_div_mul_right _ _ two_ne_zero]

/-- The product of a set of the sieve's primes without `2` is prime to `2`. -/
theorem coprime_prod {N : ℕ} {T : Finset ℕ} (hT : T ⊆ smallPrimes N) (h2 : 2 ∉ T) :
    Nat.Coprime 2 (∏ p ∈ T, p) := by
  refine Nat.Coprime.prod_right fun p hp => ?_
  have hpr : p.Prime := by
    have h := hT hp
    unfold smallPrimes at h
    exact (Finset.mem_filter.mp h).2
  exact (Nat.coprime_primes Nat.prime_two hpr).mpr fun e => h2 (e ▸ hp)

/-- **A term of the sieve, repeating.** For a set `T` of the sieve's primes at `N` without `2`, the rounding
of `2^n` over `∏T` repeats with period the order `L ≥ 1` of `2` mod `∏T`. -/
theorem sieve_term_period {N : ℕ} {T : Finset ℕ} (hT : T ⊆ smallPrimes N) (h2 : 2 ∉ T) (n : ℕ) :
    1 ≤ orderOf (2 : ZMod (∏ p ∈ T, p)) ∧
      Int.fract (((2 ^ (n + orderOf (2 : ZMod (∏ p ∈ T, p))) : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ))
        = Int.fract (((2 ^ n : ℕ) : ℚ) / ((∏ p ∈ T, p : ℕ) : ℚ)) := by
  have hpos : 0 < ∏ p ∈ T, p := by
    refine Finset.prod_pos fun p hp => ?_
    have h := hT hp
    unfold smallPrimes at h
    exact (Finset.mem_filter.mp h).2.pos
  exact rounding_period _ n hpos (coprime_prod hT h2)

end RoundPeriod

#print axioms RoundPeriod.rounding_period
#print axioms RoundPeriod.rounding_even
#print axioms RoundPeriod.sieve_term_period
