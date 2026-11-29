---
id: 0641
date: 2026-11-28
type: formalization
title: "GLogSaving.lean: under the ψ log saving the constant of G is zero and StmtGLogSaving holds, so RH follows from StmtTransfer alone"
refs: [lean_stage3/Stage3/GLogSaving.lean::c0_eq_zero, lean_stage3/Stage3/GLogSaving.lean::gLogSaving, lean_stage3/Stage3/GLogSaving.lean::rh_of_transfer_only]
supersedes: []
follows: 0631
context: block `B6.2b` of `lean_stage3/design/target_logsaving.md` gave `G = c₀y + r` and the tail bound on `r` under the ψ log saving; this block shows `c₀ = 0` and folds in `B6.2d`, the leaf `StmtGLogSaving` of block `B6.1`
sealed: false
---

**Question.** Block `B6.2c` of `target_logsaving.md` (`design` target_logsaving.md#b62c), with `B6.2d` folded in. Under `StmtPsiLogSaving`, is the constant `WindowsOfRH.c0` of `G` zero? Does `TargetTransfer.StmtGLogSaving` then hold, so that RH follows from `StmtTransfer` alone?

**What was proved.** `lean_stage3/Stage3/GLogSaving.lean`: `module_lines` 338 lines, `theorems_proved` 9 theorems, `defs` 0 definitions, `pins` 3 axiom pins at `axioms` 3 axioms, `sorries` 0 sorries.

`hasDerivAt_invLog` says `1/(t(1 + log t)²)` is the derivative of `−(1 + log t)⁻¹` for `t ≥ 1`.

`integrableOn_invLog` says that majorant is integrable on `(1, ∞)`. Its derivative is nonnegative and the antiderivative tends to zero, so Mathlib's improper-integral lemma for a nonnegative derivative applies.

`r_le_mul` says `|r y| ≤ y·C₀` for `y > 1`, where `C₀` is the integral of `|E/t²|` over `(1, ∞)`.

`r_div_le` says `|r y|/y²` is at most a constant `A` times the majorant on `(1, ∞)`. Below `y₀ = max(y₁, e)` it uses `r_le_mul`. Past `y₀` it uses the tail bound of `B6.2b` with the exponent set to two, and `1 + log y ≤ 2 log y`.

`phi_sub_pole_le_of` is `WindowsOfRH.phi_sub_pole_le` with any integrable majorant of `|r y|/y²` in place of the power bound. Its proof is the original's up to the rewrite by the difference of integrals. The pointwise step then uses `y^(−σ−1) ≤ y^(−2)` for `σ > 1`.

`const_eq_zero_of_bdd` is `WindowsOfRH.const_eq_zero` with the bound taken as a hypothesis. A bounded `Phi σ − c/(σ − 1)` and the regularity of `Phi` at 1 force `c = 0`.

`c0_eq_zero` composes these: the bound is the integral of `A` times the majorant, the same for every `σ > 1`.

`gLogSaving` is the leaf. With `c₀ = 0`, `G y = r y` for `y > 1`. The tail bound with the exponent `B + 1` gives `|r y| ≤ y/(log y)^B` once `log y ≥ 1`.

`rh_of_transfer_only` applies `TargetTransfer.rh_of_transfer` to `gLogSaving`.

**What is and is not here.** No factor is lost: the majorant does not depend on `σ`. The block's hand check at `y = e` is in the design file. `StmtTransfer` is the one open statement of the side route.

**Where the block and the module differ.** `hyps_dropped` 0 hypotheses were dropped and `extra_theorems` 0 theorems were added. Two proofs differ from the block's Proof line in a step. `r_le_mul` bounds the integral through `hint.abs`, where the block wrote `hint.norm`. `phi_sub_pole_le_of` calls `WindowsOfRH.mul_cpow_eq` and `WindowsOfRH.integral_cpow_neg` by their full names, since the copy sits outside that namespace. `PINS.md` carries `assumed_pins` 2 ASSUMED lines: the go for this slice, and the branch. The brief names `main`; the tree was on another branch, and the commit went there.

**The build.** `errors_first` 0 error lines on the first build, from `roots` 0 root causes, with `cascade_lines` 0 cascade lines. `traps_hit` 0 rows were hit. `builds` 1 compile of the module. The names pass ran `scratch_passes` 1 time on `scratch_examples` 15 examples. It printed `scratch_fails` 2 error lines, both the scratch file's own examples of noncomputable values; every composed name resolved. The orient gate made `gate_refusals` 2 refusals before the scratch pass. The first was a shell heredoc that wrote the names script and named the library path, `TRAPS.md` row `B11`; the file tool wrote the script instead. The second came after the session's crumb was lost, row `B13`. `traps_added` 0 rows were added and `traps_edited` 0 rows were edited. Module at `jobs_module` 8850 jobs, package at `jobs_package` 9052. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 29.

**The loop.** The scratch file went into the session scratchpad as `Scratch.lean`. A file of that name was already there, and it was overwritten. Builders spawned from one session share its scratchpad. The retrospective names the scratchpad file after the block, at version `loop_edit` 30.

What remains: `TargetTransfer.StmtTransfer`. With it, `rh_of_transfer_only` gives RH.
