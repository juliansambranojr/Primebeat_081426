---
id: 0632
date: 2026-11-28
type: formalization
title: "TablePiR.lean: Riemann's count is above π, takes the table's lower bound, and its Mellin form is L(Λ/log, s)/s, block B7.2.2"
refs: [lean_stage3/Stage3/TablePiR.lean::pi_le_PiR, lean_stage3/Stage3/TablePiR.lean::piRLower_of_piLower, lean_stage3/Stage3/TablePiR.lean::mellin_PiR]
supersedes: []
follows: 0629
context: the B7.2 rung of `lean_stage3/design/table_side.md` turns the table's lower bound on π into zeros of ζ; this block moves the bound to Riemann's prime-power count, whose Mellin transform is an L-series with nonnegative coefficients
sealed: false
---

**Question.** Block `B7.2.2` of `table_side.md` (`design` table_side.md#b722). Is Riemann's count `Π(x) = Σ_{n ≤ x} Λ(n)/log n` at least `π(⌊x⌋)`, does the table's lower bound pass to it, and is its Mellin transform on `Re s > 1` the L-series of `Λ/log` divided by `s`?

**What was proved.** `module_lines` 221 lines, `theorems_proved` 6 theorems, `defs` 3 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`lz n` is `Λ(n)/log n`. It is `1/k` at a prime power `p^k`, and `0` elsewhere. `PiR x` sums `lz n` over `n ≤ ⌊x⌋`. `lz_nonneg` and `lz_le_one` say each weight is in `[0, 1]`. `lz_prime` says a prime weighs exactly one.

`pi_le_PiR` says `π(⌊x⌋) ≤ PiR x` for every real `x`. The primes up to `⌊x⌋` are a subset of the range, each prime weighs one, and the other weights are nonnegative. `piRLower_of_piLower` takes `StmtPiLower θ` and gives the same bound for `PiR`, with the same `C` and `x₀`.

`mellin_PiR` says that for `Re s > 1` the integral over `(1, ∞)` of `PiR y · y^(−s−1)` is `L(lz, s)/s`. The proof copies `LandauMellin.mellin_rampSum`. The kernel of one `n ≥ 1` is the indicator of `[n, ∞)` times `y^(−s−1)`. Its integral over `(1, ∞)` is `n^(−s)/s`, and the integral of its norm is `n^(−σ)/σ`. The weights are bounded by one, so the L-series of `lz` is summable on `Re s > 1`, and the sum and the integral change places. No factor that grows with a parameter is lost.

**What is and is not here.** Nothing here is about the zeros of ζ. The bound on π is a hypothesis. The identity `exp L(lz, s) = ζ(s)` is not proved here.

**Where the block and the module differ.** `hyps_dropped` 1 hypothesis was dropped. The block gives `pi_le_PiR` the regime `1 ≤ x`; the build warned it was unused (TRAPS row 20), so the statement holds for every `x` and `piRLower_of_piLower` keeps `x₀` as it is. The block's sizes line compares each term of `L(lz, s)` with the term of `L(Λ, s)`. That comparison fails at `n` = 2, where the weight is one and `Λ` is `log 2`. The module uses the bound by one and `LSeriesSummable_of_bounded_of_one_lt_re`. Both changes are in `assumed_pins` 1 ASSUMED pin in `PINS.md`. `extra_theorems` 1 theorem, `lz_le_one`, is not in the block's Theorems line. `extra_defs` 1 definition, the kernel `piK`, is not in its Defs line.

**The build.** `errors_first` 4 error lines on the first build, from `roots` 2 root causes. The first was an auto-param theorem used with `.mpr`. The second was a set-valued almost-everywhere equality elaborated at `ℝ → Prop`. One more line was a cascade of the second, and one was a pin cascade (`TRAPS.md` row `19`). The second build showed one hidden cast, `((n : ℝ) : ℂ)` against `(n : ℂ)`, closed with `Complex.ofReal_natCast`. `builds` 3 compiles of the module. The names pass had `scratch_examples` 13 examples, all clean. `traps_added` 2 rows. Module at `jobs_module` 8782 jobs, package at `jobs_package` 9042. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 24, with `loop_edits` 0 edits to `LOOP.md`.

What the next slice needs: block `B7.2.3`, the identity `exp L(lz, s) = ζ(s)` for `Re s > 1`.
