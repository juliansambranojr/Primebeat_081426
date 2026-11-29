---
id: 0633
date: 2026-11-28
type: formalization
title: "TableLiMellin.lean: the Mellin form of Li, J is an entire function minus log(s − 1) on re s > 1, block B7.2.4"
refs: [lean_stage3/Stage3/TableLiMellin.lean::K_differentiable, lean_stage3/Stage3/TableLiMellin.lean::hasDerivAt_J, lean_stage3/Stage3/TableLiMellin.lean::J_eq]
supersedes: []
follows: 0630
context: the full-range re-pricing of block B7.2 in `lean_stage3/design/table_side.md` needs the Mellin transform of `Li` split into an entire part and the logarithm at the pole; this block builds that split for the tail integral `J`
sealed: false
---

**Question.** Block `B7.2.4` of `table_side.md` (`design` table_side.md#b724). On `re s > 1`, is `J s = ∫_{(2,∞)} y^(−s)/log y` an entire function minus `log(s − 1)`?

**What was proved.** `module_lines` 192 lines, `theorems_proved` 6 theorems, `defs` 4 definitions, `pins` 3 axiom pins each at `axioms` 3 axioms, `sorries` 0 sorries.

The four definitions are `J`, `K`, `Eprim` and `Eent`. `K` is the slope of `z ↦ 1 − 2^(1−z)` at `1`, as Mathlib's `dslope`. `Eprim` is a primitive of `K` on all of `ℂ`, chosen from Morera's theorem `Differentiable.isExactOn_univ`. `Eent` is `Eprim` shifted so that it agrees with `J` at `2`.

`K_differentiable` says `K` is entire, by `differentiableOn_dslope`. `hasDerivAt_Eprim` says `Eprim` has derivative `K`. `K_of_ne` says `K s = (1 − 2^(1−s))/(s − 1)` off `1`.

`J_integrable` says the integrand of `J s` is integrable on `(2, ∞)` when `re s > 1`. Its norm is `y^(−σ)/log y`, at most `(log 2)⁻¹·y^(−σ)`.

`hasDerivAt_J` says `J` has derivative `2^(1−s)/(1 − s)` at `s` when `re s > 1`. The proof is the one of `LandauTaylor.mellinLog_hasDerivAt`, with the integrand `y^(−x)/log y`, its derivative `−y^(−x)`, and the bound `y^(−(1 + (re s − 1)/2))` on the ball of radius `(re s − 1)/2`. The integral of `−y^(−s)` over `(2, ∞)` is Mathlib's `integral_Ioi_cpow_of_lt`.

`J_eq` says `J s = Eent s − log(s − 1)` when `re s > 1`. The difference `J + log(· − 1) − Eent` has derivative `0` on the half-plane `re z > 1`. That half-plane is open and convex, so the difference is constant there, and at `2` it is `0`.

**What is and is not here.** The sizes are identities, and no factor is lost. Nothing here touches `Li` itself. The link from `J` to `Stage3.Li` is block `B7.2.6`'s.

**Where the block and the module differ.** They do not differ in any statement. `hyps_dropped` 0 hypotheses were dropped, and `extra_theorems` 0 theorems were added. The one ASSUMED line in `PINS.md`, `assumed_pins` 1 pin, is the go for this slice, written before the build. Two proof routes differ from the block's hints. `J_integrable` gets its measurability from `Measurable.pow_const` and `Real.measurable_log`, where the block sketched `ContinuousOn`. `hasDerivAt_J` needs the derivative's integrability at `s`, and takes it from `integrableOn_Ioi_cpow_of_lt`, a name the block's Composes line does not list.

**The build.** `errors_first` 0 error lines on the first build, so `roots` 0 root causes. `builds` 1 compile of the module. The names and casts pass had `scratch_examples` 20 examples in a file in the session scratchpad. Of those, `scratch_fail` 1 example failed: `slope_def_field` written as a term against a lambda did not unify, and `rw` with it in the module did. `traps_added` 0 rows. Module at `jobs_module` 8655 jobs, package at `jobs_package` 9043. `steps_skipped` 0 steps of the loop. Loop version `loop_version` 25.

**The retrospective.** The first build had no error, so no class needs a row. The lake gate of `LOOP.md` § 2 refuses to run while another builder's `lean` runs, and the call is spent. This unit waited in one background call instead, and no build needed a retry. That line of `LOOP.md` now gives the wait, and the version is `loop_after` 26.

What the next slice needs: block `B7.2.6`, the Mellin form of `Li` by parts, takes `J`. Block `B7.2.7`, the Mellin form of `H`, takes `J_eq`.
