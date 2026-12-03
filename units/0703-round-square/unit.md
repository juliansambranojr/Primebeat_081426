---
id: 0703
date: 2026-12-03
type: formalization
title: "RoundSquare.lean: the sieve's roundings squared down a doubling, block T17"
refs: [lean_stage3/Stage3/RoundSquare.lean::rounding_double, lean_stage3/Stage3/RoundSquare.lean::sieve_term_double]
supersedes: []
follows: 0702
context: Julian asked what the next inheritance is after the zeros of unit 0702; the answer was the squaring of the sieve's roundings at the rows 2^n; he said to add the Lean lemma; proved in a scratch file, then moved into the tree; no prereg, no verdict
sealed: false
---

**Question.** Block `T17` of `table_to_proof.md` (`design` table_to_proof.md#t17). What does a row `2^(2m)` of the table pass to the row `2^(4m)` through the sieve's roundings?

**What was proved.** `module_lines` 88 lines, `theorems_proved` 5 theorems, `defs` 0 definitions, `pins` 2 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`fract_nat_div` reads a rounding of a natural number over a positive one as its remainder over the divisor. `pow_two_mod_sq` says the remainder of `2^(2k)` is the square of the remainder of `2^k`, taken again. `rounding_double` joins the two: the rounding at `2^(2k)` is the rounding at `2^k`, squared, scaled by `q`, taken mod one.

`smallPrimes_double` puts the sieve's primes at row `2m` among its primes at row `4m`. `sieve_term_double` applies `rounding_double` to each set `T` of those primes with `q = ∏T`. So every term of `netRounding` at row `2m` has a term at row `4m`, and that term is read from it by the map `x ↦ fract(q·x²)`.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 1 compile. In the scratch file: `scratch_passes` 1 pass, `scratch_fails` 0 fails. `open_goals` 1 goal, `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8838 jobs, package at `jobs_package` 9066. `steps_skipped` 0 steps. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: the sum. The sets that hold a prime above `2^m` are new at row `4m` and have no term at row `2m`. A bound on the wobble is `HalfSieve.WobbleSqrt`.
