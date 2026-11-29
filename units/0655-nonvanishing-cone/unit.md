---
id: 0655
date: 2026-11-29
type: run
title: "What depends on Mathlib's nonvanishing on the line inside the chain of RH from the twisted table: its users and its cone"
refs: [none]
supersedes: []
follows: 0654
context: after B11 (unit 0654), the trace still reached Mathlib's `DirichletCharacter.LFunction_ne_zero_of_one_le_re`; this counts its direct users and the constants that depend on it inside the chain of `TableClose.rh_of_table_region`, from `analysis/2026-11-28/lean_rh/ConeCheck.lean`; no prereg, no verdict
sealed: false
---

**Question.** Inside the chain of `TableClose.rh_of_table_region`, which constants use Mathlib's nonvanishing of the L-functions on `re s ≥ 1` directly, and how many constants depend on it?

**What ran.** `run/run.sh`, through `lab run`, runs `run/cone.py`. It runs `lake env lean ConeCheck.lean` in the combined kernel `analysis/2026-11-28/lean_rh`. The file's hash is `meta.cone.sha256`. `ConeCheck.lean` walks every constant the closing theorem reaches. For six Mathlib lemmas it lists the reached constants whose proof or type names the lemma. For `DirichletCharacter.LFunction_ne_zero_of_one_le_re` it also walks the used-by edges back up to the closing theorem, and groups that cone by package root. Lean exited `cone.lean_exit` 0 with `cone.errors` 0 errors.

**Direct users.** `DirichletCharacter.LFunction_ne_zero_of_one_le_re` has `cone.direct_users.DirichletCharacter.LFunction_ne_zero_of_one_le_re.count` 10 direct users in the chain. One of them is ours, `TableCriterion.nonvanishing_of_rows'` (`cone.direct_users.DirichletCharacter.LFunction_ne_zero_of_one_le_re.users[1]`). Four are the RH proof's `New` lemmas, three are the residue-class lemmas of `ArithmeticFunction.vonMangoldt`, and two are Mathlib's own corollaries for the completed L-function and for zeta. `riemannZeta_ne_zero_of_one_le_re` has `cone.direct_users.riemannZeta_ne_zero_of_one_le_re.count` 5 direct users. Four are PNT+'s zeta bounds, and the fifth is ours, `TableZeta.principal_bound` (`cone.direct_users.riemannZeta_ne_zero_of_one_le_re.users[4]`). Mathlib's product inequality `DirichletCharacter.norm_LSeries_product_ge_one` has `cone.direct_users.DirichletCharacter.norm_LSeries_product_ge_one.count` 2 direct users, both inside Mathlib's own nonvanishing proof. `DirichletCharacter.LFunction_apply_one_ne_zero` has `cone.direct_users.DirichletCharacter.LFunction_apply_one_ne_zero.count` 0.

**The cone.** `cone.cone.size` 181 constants in the chain depend on `DirichletCharacter.LFunction_ne_zero_of_one_le_re`. By package root: the RH proof's `New` holds `cone.cone.by_root.New` 80 and its `Lib` holds `cone.cone.by_root.Lib` 42. Mathlib holds `cone.cone.by_root.Mathlib` 19, Tau Ceti `cone.cone.by_root.TauCeti` 16, and PNT+ `cone.cone.by_root.PrimeNumberTheoremAnd` 8. Our files hold the rest: `TableNear` `cone.cone.by_root.TableNear` 8, `TableClose` `cone.cone.by_root.TableClose` 4, `TableCriterion` `cone.cone.by_root.TableCriterion` 2, `TableZeta` `cone.cone.by_root.TableZeta` 1 and `TableRegion` `cone.cone.by_root.TableRegion` 1.

**What it shows.** Mathlib's nonvanishing on the line enters the chain through our criterion and our principal bound, and through the RH proof's transform and residue-class lemmas. Rerouting it would mean copying every constant of the cone. It is Mathlib's, the base library, as Chebyshev's bound is. Exploratory; no outcome marked.
