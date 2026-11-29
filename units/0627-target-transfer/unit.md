---
id: 0627
date: 2026-11-28
type: formalization
title: "TargetTransfer.lean: the transfer and a log saving for G give Stage3.Target and RH; neither leaf is proved"
refs: [lean_stage3/Stage3/TargetTransfer.lean::windowBound_of_transfer, lean_stage3/Stage3/TargetTransfer.lean::target_of_transfer, lean_stage3/Stage3/TargetTransfer.lean::rh_of_transfer]
supersedes: []
follows: 0625
context: the design `lean_stage3/design/target_transfer.md` splits the proof of `Stage3.Target` into a transfer inequality and a log saving for `G`; this is its first block, the assembly on those two leaves
sealed: false
---

**Question.** Block `B6.1` of `target_transfer.md` (`design` target_transfer.md#b61). Do the two leaves `StmtTransfer` and `StmtGLogSaving` together give `Stage3.Target`, and so Mathlib's `RiemannHypothesis`?

**What was proved.** `module_lines` 142 lines, `theorems_proved` 3 theorems, `defs` 2 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

`StmtTransfer` says: for every `ε > 0` there are `K`, `c > 0` and `x₀` such that each `x ≥ x₀` has some `x₁ ≥ 1` with `x^c ≤ log x₁` and `G x ≤ K·x^(1/2+ε) + x^(1+ε)·|G x₁|/x₁`. `StmtGLogSaving` says: for every `B > 0`, `|G y| ≤ y/(log y)^B` for all large `y`.

`windowBound_of_transfer` takes `1/2 < θ`, `θ < 1` and the two leaves, and gives `∃ C, LandauWindow.WindowBound θ 1 C`. The proof takes `ε = θ − 1/2` and `B = 1/c`. Past a threshold built from `x₀`, `y₀` and `c`, the point `x₁` lies past `y₀` and `(log x₁)^B ≥ x`. So the second term is at most `x^ε ≤ x^θ`, the first is at most `|K|·x^θ`, and `G x ≤ (|K| + 1)·x^θ` for every large `x`. Every `y` in a window `[Y, Y^2]` with `Y` past the threshold is large. `target_of_transfer` takes `δ = 1`. `rh_of_transfer` applies `Stage3.rh_of_target`.

The proof does not use `θ < 1`. It stays in the statement because the block lists it, and the build gave no unused-variable warning for it.

**What is and is not here.** NEITHER LEAF IS PROVED. `StmtTransfer` and `StmtGLogSaving` are hypotheses of all three theorems. The Riemann hypothesis is not proved here. What is proved is that the two leaves together would give it.

**The build.** `errors_first` 0 error lines on the first build, so `roots` 0 root causes. `builds` 2 compiles of the module: the first, and one after the header was edited to carry the design slug. `hyps_dropped` 0 hypotheses were dropped. `traps_added` 1 row (row `trap_row` B12, a bench trap at the header check), `assumed_pins` 0. Module at `jobs_module` 8738 jobs, package at `jobs_package` 9038. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 22.

What the next slice needs: block `B6.2`, `StmtGLogSaving` from PNT+ `MediumPNT`. The transfer, `StmtTransfer`, is block `B6.3` and after.
