---
id: 0649
date: 2026-11-29
type: run
title: "The far rows' principal character from the plain table's zeta by PNT+, and RH with that input (B10)"
refs: [none]
supersedes: []
follows: 0648
context: block B10 of `lean_stage3/design/table_side.md`, designed and broken before the build; built in `analysis/2026-11-28/lean_rh/TablePrincipal.lean` and `TableZeta.lean`; no prereg, no verdict
sealed: false
---

**Question.** Can the far rows' bound for the principal character, the one input of the RH proof's far-row theorem that belongs to the plain π table, be proved from PNT+'s results on `ζ`, so that RH follows with that input taken from the plain table, in Lean in the combined kernel?

**What ran.** `run/axioms.py`, the script of unit 0648 with eleven more counters, through `run/run.sh` and `lab run`. It runs `lake build Twisted` in `analysis/2026-11-28/lean_rh`, then `lake env lean` on `TablePrincipal.lean` and `TableZeta.lean`, reads each `#print axioms` line, and counts calls in the source with comments stripped.

**The build.** `lake build` exits `b10.build_exit` 0 after `b10.build_jobs` 23268 jobs. `TablePrincipal.lean` checks with `b10.files.TablePrincipal.lean.errors` 0 errors and `b10.files.TablePrincipal.lean.sorry_in_source` 0 `sorry`; `TableZeta.lean` with `b10.files.TableZeta.lean.errors` 0 errors and `b10.files.TableZeta.lean.sorry_in_source` 0 `sorry`. `rh_of_principal`, `principal_bound` and `rh_of_plain_table_zeta` each depend on `b10.theorems.TableZeta.rh_of_plain_table_zeta.count` 3 axioms, the standard three, with `b10.theorems.TableZeta.rh_of_plain_table_zeta.sorryAx` 0 `sorryAx`.

**The statement.** `PrincipalBound N`: for all large `l`, the principal character's `L` mod `N`, times `s − 1`, is nonzero with logarithmic derivative at most `2 l^25` on `re s ≥ 1 − l^(−25)`, `|s| ≤ e^l`. `rh_of_principal` takes it for every `N` and ends at `RiemannHypothesis`. `principal_bound N` proves it. `rh_of_plain_table_zeta` is RH with nothing assumed.

**The chain.** `TablePrincipal.lean` copies the RH proof's two far-row steps with the principal character's bound as a hypothesis. The RH proof's bound for each `L` is called `b10.files.TablePrincipal.lean.calls_rh_proof_entireL_bound` 2 times there, for the nonprincipal characters and for the twists. The file closes through B9's `rh_of_far_rows`, called `b10.files.TablePrincipal.lean.calls_rh_of_far_rows` 1 time. `TableZeta.lean` writes the principal `L` as `(s − 1)·E(s)·ζ(s)`, with `E` the Euler factors at the primes dividing `N`, by Mathlib's `LFunctionTrivChar_eq_mul_riemannZeta`, called `b10.files.TableZeta.lean.calls_LFunctionTrivChar_eq_mul_riemannZeta` 1 time. Its logarithmic derivative is `1/(s − 1) + E'/E + ζ'/ζ`. The three regions of Break 2 use four PNT+ results, each called once: `ZetaZeroFree` (`b10.files.TableZeta.lean.calls_pnt_ZetaZeroFree` 1), `LogDerivZetaBoundedAndHolo` (`b10.files.TableZeta.lean.calls_pnt_LogDerivZetaBoundedAndHolo` 1), `ZetaNoZerosInBox` (`b10.files.TableZeta.lean.calls_pnt_ZetaNoZerosInBox` 1) and the vertical-line bound (`b10.files.TableZeta.lean.calls_pnt_vertical_lines` 1). `MediumPNT` itself is called `b10.files.TableZeta.lean.calls_MediumPNT` 0 times. `rh_of_plain_table_zeta` closes through `rh_of_principal`, called `b10.files.TableZeta.lean.calls_rh_of_principal` 1 time.

**What it shows.** The principal character's input to the far rows now comes from `ζ`, whose `−ζ'/ζ` is the Dirichlet series of the plain π table's weights `Λ`, through PNT+'s zero-free region and bound. The near rows come from the far rows by the main inequality (unit 0648), and the criterion closes on the table's Landau lemma (unit 0647). What stays the RH proof's: the nonprincipal characters' and the twists' bounds, the Tauberian theorem, the transform identity, and the main inequality. Chebyshev's bound enters at the far rows' Tauberian step, through the RH proof's `abs_countError_le` (the trace of unit 0654).
