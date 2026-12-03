---
id: 0704
date: 2026-12-03
type: formalization
title: "RoundPeriod.lean: each rounding of the sieve repeats down the rows, block T18"
refs: [lean_stage3/Stage3/RoundPeriod.lean::rounding_period, lean_stage3/Stage3/RoundPeriod.lean::rounding_even, lean_stage3/Stage3/RoundPeriod.lean::sieve_term_period]
supersedes: []
follows: 0703
context: Julian asked whether another inheritance follows the squaring of unit 0703; the answer was the period of each rounding, set by the order of 2 mod its divisor, with the one-row step already in the tree as Saddle.fold_rounding; he said to write it; proved in a scratch file, then moved into the tree; no prereg, no verdict
sealed: false
---

**Question.** Block `T18` of `table_to_proof.md` (`design` table_to_proof.md#t18). After the squaring, what does a rounding of the sieve carry down the rows of the table?

**What was proved.** `module_lines` 100 lines, `theorems_proved` 6 theorems, `defs` 0 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`rounding_shift` says that if `2^L` leaves remainder one mod `q`, the rounding at row `n + L` is the rounding at row `n`. `rounding_period` takes `L` as the order of two mod `q`, for `q` prime to two, and proves that order is at least one. `rounding_totient` takes `L` as Euler's totient of `q`. `rounding_even` says a factor two of the divisor costs one row.

`coprime_prod` says a set `T` of the sieve's primes without two has a product prime to two. `sieve_term_period` joins it to `rounding_period`. So each such term of `netRounding` comes back after the order of two mod `∏T` rows.

The one-row step was in the tree already as `Saddle.fold_rounding`. The squaring of unit 0703 is that step taken `n` times. The period is where the steps close up.

**The build.** In the tree: `errors_first` 0 error lines, `roots` 0 root causes, `builds` 1 compile. In the scratch files: `scratch_passes` 2 passes, `scratch_fails` 0 fails. `open_goals` 1 goal, `hyps_dropped` 0, `extra_theorems` 0, `assumed_pins` 1, `traps_added` 0. Module at `jobs_module` 8839 jobs, package at `jobs_package` 9067. `steps_skipped` 0 steps. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: the sum. The periods of the sets differ, and new primes join the sieve as the rows grow. A bound on the wobble is `HalfSieve.WobbleSqrt`.
