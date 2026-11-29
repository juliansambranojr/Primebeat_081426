---
id: 0631
date: 2026-11-28
type: formalization
title: "PsiTail.lean: under the ψ log saving, E/t² is integrable, G = c₀y + r, and |r y| ≤ y(log y)^(−B)/B"
refs: [lean_stage3/Stage3/PsiTail.lean::integral_logTail, lean_stage3/Stage3/PsiTail.lean::E_div_integrableOn_of_saving, lean_stage3/Stage3/PsiTail.lean::G_eq_of_integrable, lean_stage3/Stage3/PsiTail.lean::r_le_of_saving]
supersedes: []
follows: 0628
context: block `B6.2a` of `lean_stage3/design/target_logsaving.md` gave the ψ log saving; this block is the next of them, the integrability of `E/t²` and the tail `r` under that saving
sealed: false
---

**Question.** Block `B6.2b` of `target_logsaving.md` (`design` target_logsaving.md#b62b). Under `StmtPsiLogSaving`, is `E t / t²` integrable on `(1, ∞)`, does `G y = c₀·y + r y` hold for `y > 1`, and is `|r y|` at most `y·(log y)^(−B)/B` eventually, for every `B > 0`?

**What was proved.** `lean_stage3/Stage3/PsiTail.lean`: `module_lines` 216 lines, `theorems_proved` 6 theorems, `defs` 0 definitions, `pins` 4 axiom pins at `axioms` 3 axioms, `sorries` 0 sorries.

`hasDerivAt_logTail` says the tail weight `(log t)^(−(B+1))/t` is the derivative of `−(log t)^(−B)/B` for `t > 1`.

`integral_logTail` says the weight is integrable on `(a, ∞)` for `a > 1`, with integral exactly `(log a)^(−B)/B`. The antiderivative is nonnegative in slope and tends to zero, so Mathlib's improper-integral lemmas for a nonnegative derivative give both parts.

`E_div_le_of_saving` turns the ψ saving at `B` into `|E t / t²| ≤ (log t)^(−B)/t` for `t ≥ max t₀ 2`.

`E_div_integrableOn_of_saving` proves `E/t²` integrable on `(1, ∞)` from `StmtPsiLogSaving`. It uses the saving at `B = 2`. On `(1, max t₀ 2]` the bound is a constant, copied from `WindowsOfRH.E_div_integrableOn`. Past `max t₀ 2` the bound is the tail weight with `B = 1`.

`G_eq_of_integrable` is `WindowsOfRH.G_eq` with the integrability as a hypothesis in place of `Saddle.NoRunaway`. Its proof is the original's with its opening line deleted.

`r_le_of_saving` uses the saving at `B + 1`. Past `max t₀ 2` the integral of `|E/t²|` over `(y, ∞)` is at most `(log y)^(−B)/B`, so `|r y| ≤ y·(log y)^(−B)/B`.

**The build.** `errors_first` 4 error lines on the first build, from `roots` 1 root cause. In `hasDerivAt_logTail`, `convert h using 1` on a derivative built with `.neg` went into the instances, because `.neg` builds a Pi negation. That is `TRAPS.md` rows `4` and `41`. The fix of row `41` closed it: state the built derivative as a typed `have`, then `congr_deriv`. The remaining error lines were the cascade of row `19` of the axiom pins. `builds_to_clean` 2 builds of the module; the second was clean. The scratch pass had `scratch_errors` 1 error line, the scratch file's own noncomputable example of `LandauWindow.G`; every composed name resolved. `traps_added` 0 rows, `assumed_pins` 0. Module at `jobs_module` 8847 jobs, package at `jobs_package` 9041. `steps_skipped` 0 steps. Built under loop version `loop_version` 24.

**The loop.** Another builder worked in the same tree. A build of this unit ran while the other builder's `lake` was running: the gate was `pgrep -x lake; pgrep -x lean;` followed by the build, and that form prints the processes and builds anyway. The build completed. The names-and-casts step of LOOP.md now gives the gate as `pgrep -x lake || pgrep -x lean || lake build …`, at version `loop_edit` 25.

What the next slice needs: block `B6.2c`, that `WindowsOfRH.c0` is zero under the log saving. Then `B6.2d` combines `G_eq_of_integrable` with `r_le_of_saving` into the leaf `StmtGLogSaving`.
