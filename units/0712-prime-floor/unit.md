---
id: 0712
date: 2026-12-03
type: formalization
title: "PrimeFloor.lean: the prime part of the floor, block T25"
refs: [lean_stage3/Stage3/PrimeFloor.lean::term_norm_le, lean_stage3/Stage3/PrimeFloor.lean::sum_rpow_le, lean_stage3/Stage3/PrimeFloor.lean::norm_PX_ge]
supersedes: []
follows: 0711
context: The floor of the band runs split, by Theorem 1 of Gonek–Hughes–Keating, into a prime part and a zero part; the reply offered the prime part in Lean and Julian said go; proved in a scratch file, then moved into the tree on his ask to move the files out of scratch; no prereg, no verdict
sealed: false
---

**Question.** Block `T25` of `table_to_proof.md` (`design` table_to_proof.md#t25). Is the prime factor of Gonek–Hughes–Keating bounded away from zero on the line, from the primes alone?

**What was proved.** `module_lines` 116 lines, `theorems_proved` 3 theorems, `defs` 1 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`PX X s` is the partial Euler product of Gonek–Hughes–Keating over `n` up to `X`. `term_norm_le` says each term on the line is at most `n` to the minus one half, from `Λ(n) ≤ log n`. `sum_rpow_le` says the sum of `n` to the minus one half up to `X` is at most twice the square root of `X`, by induction. `norm_PX_ge` says the size of `PX X` on the line is at least the exponential of minus twice the square root of `X`. No zero enters.

**The build.** In the tree: `errors_first` 0 error lines, `builds` 2 compiles; the second added the block header the pre-commit asked for. Module at `jobs_module` 8655 jobs, package at `jobs_package` 9075. Loop version `loop_version` 30, `loop_edits` 0 edits.

What remains: the zero part of the floor, and Theorem 1 of Gonek–Hughes–Keating itself; neither is in Lean.
