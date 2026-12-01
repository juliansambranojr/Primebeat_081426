---
id: 0683
date: 2026-12-01
type: formalization
title: "TableSplit.lean: the integers up to n split by largest prime factor, block B7.4"
refs: [lean_stage3/Stage3/TableSplit.lean::card_bigPairs, lean_stage3/Stage3/TableSplit.lean::card_nonsmooth, lean_stage3/Stage3/TableSplit.lean::split, lean_stage3/Stage3/TableSplit.lean::split_sqrt]
supersedes: []
follows: 0682
context: units 0678 to 0682 held fake prime systems to exact integer counts at spaced points; the real table has exact counts at every integer, and this unit writes that exactness as one identity between the table's counts
sealed: false
---

**Question.** Block `B7.4` of `table_side.md` (`design` table_side.md#b74). The integers count exactly at every point. What identity does that give between the count `π(n)` and the counts `π(n / m)` at the points `n / m`?

**What was proved.** `module_lines` 160 lines, `theorems_proved` 5 theorems, `defs` 2 definitions, `pins` 4 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`smoothCount n s` counts the integers from `2` to `n` whose prime factors are all at most `s`. `bigPairs n s` is the set of pairs `(m, p)` with `m` from `1` to `s`, `p` prime, and `s < p ≤ n / m`.

`card_primes_Ioc` says the primes in `(a, b]` number `π b − π a`, written as a sum. `card_bigPairs` takes `s·s ≤ n` and counts the pairs by `m`: their number plus `s·π(s)` is the sum of `π(n / m)` over `m` from `1` to `s`. `card_nonsmooth` takes `n < (s+1)·(s+1)` and says the pairs are as many as the integers from `2` to `n` that have a prime factor above `s`. The map is `(m, p) ↦ m·p`. `split` takes `1 ≤ n` and both bounds on `s` and gives

`n + s·π(s) = 1 + Σ_{m ∈ [1, s]} π(n / m) + smoothCount n s`.

`split_sqrt` is `split` at `s = Nat.sqrt n`, with only `1 ≤ n` as a hypothesis.

The proof of `card_nonsmooth` is the content. An integer `k ≤ n` below `(s+1)·(s+1)` cannot have two prime factors above `s`, because their product is at least `(s+1)·(s+1)`. So a product `m·p` with `p > s` comes from one pair, and its `m` is at most `s`. The proof of `split` adds the two halves of the integers from `2` to `n`, smooth and with a large prime factor, and `Nat.card_Icc` counts them. That count is where the exactness of the integers enters.

**What is and is not here.** The statement is an identity in the natural numbers. It bounds nothing. The term `m = 1` of the sum is `π(n)`, so the identity gives `π(n)` from the counts at the points `n / m` for `m ≥ 2`, the count `π(s)`, and the smooth count. The sizes of those parts are not in this unit.

**The build.** `errors_first` 2 error lines on the first build, from `roots` 1 root cause: a doc comment written before `open Classical in`. That is `traps_added` 1 new row in `TRAPS.md`. `builds` 2 compiles of the module. The whole proof was compiled first as a scratch file, in `scratch_passes` 2 passes with `scratch_fails` 1 failure. `hyps_dropped` 0 hypotheses dropped, `extra_theorems` 0 theorems outside the block, `assumed_pins` 1 ASSUMED pin in `PINS.md`. Module at `jobs_module` 8655 jobs, package at `jobs_package` 9054. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 30, with `loop_edits` 0 edits to `LOOP.md`.

What the next slice needs: the smooth count written through the primes up to `s`, and a bound on the signed sum over the points `n / m` that does not go term by term.
