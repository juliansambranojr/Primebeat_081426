---
id: 0628
date: 2026-11-28
type: formalization
title: "PsiLogSaving.lean: for every B > 0, eventually |ψ t − t| ≤ t/(log t)^B, from PNT+'s MediumPNT"
refs: [lean_stage3/Stage3/PsiLogSaving.lean::psiLogSaving]
supersedes: []
follows: 0627
context: block `B6.1` of `lean_stage3/design/target_transfer.md` left the leaf `StmtGLogSaving`; `lean_stage3/design/target_logsaving.md` splits it into four blocks, and this is the first, the log saving for ψ
sealed: false
---

**Question.** Block `B6.2a` of `target_logsaving.md` (`design` target_logsaving.md#b62a). Does PNT+'s `MediumPNT` give, for every `B > 0`, a `t₀` past which `|ψ t − t| ≤ t/(log t)^B`?

**What was proved.** `lean_stage3/Stage3/PsiLogSaving.lean`: `module_lines` 96 lines, `theorems_proved` 1 theorem, `defs` 1 definition, `pins` 1 axiom pin at `axioms` 3 axioms, `sorries` 0 sorries.

`StmtPsiLogSaving` says: for every `B > 0` there is a `t₀` with `|ψ t − t| ≤ t/(log t)^B` for every `t ≥ t₀`. Here `ψ` is Mathlib's `Chebyshev.psi`, the object in `MediumPNT` and in `Stage3/WindowsOfRH.lean`.

`psiLogSaving` proves it. `MediumPNT` gives `c > 0` and the big-O bound of `ψ − id` by `x·exp(−c·(log x)^(1/10))`. `IsBigO.bound` turns that into a constant `A`. The power `(log x)^(1/10)` tends to infinity, so its `10B`-th power times `exp(−c·(log x)^(1/10))` tends to zero. That product is eventually at most `1/(|A| + 1)`, and it equals `(log x)^B·exp(…)` by `Real.rpow_mul`. On the eventual set where also `x > 1` and `log x > 1`, the bound is `|ψ x − x| ≤ |A|·x·exp(…) ≤ x/(log x)^B`. `Filter.eventually_atTop` gives `t₀`.

**The build.** `errors_first` 0 error lines on the first build, so `roots` 0 root causes. The scratch pass of names and casts had `scratch_errors` 3 error lines from one root: a stated `(ψ - id) x` elaborates the subtraction before its type is known, so the scratch examples carry `(ψ - id : ℝ → ℝ)`. The module never states that term; it rewrites the hypothesis `IsBigO.bound` hands it. `builds` 3 compiles of the module: the first, an elaboration for warnings (none), and the package build after the header was edited to carry the design slug. The slug edit is bench trap `trap_row` B12, met in the sibling unit before the first checker run. `traps_added` 0 rows, `assumed_pins` 0. Module at `jobs_module` 3607 jobs, package at `jobs_package` 9038. `steps_skipped` 0 steps. Built under loop version `loop_version` 22.

**The loop.** Another builder worked in the same tree on block `B6.1`. The scratch file went in the session scratchpad, so the two builders never shared `Stage3/Scratch.lean`. The names-and-casts step of LOOP.md now says so, at version `loop_edit` 23.

What the next slice needs: block `B6.2b`, the integrability of `E t / t²` on `(1, ∞)` and the tail bound `|r y| ≤ y/(B·(log y)^B)` from `StmtPsiLogSaving`. Then `B6.2c`, the constant is zero, and `B6.2d`, the leaf `StmtGLogSaving`.
