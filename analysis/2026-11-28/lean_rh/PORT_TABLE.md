# PORT_TABLE — Stage3.TableLandauClose into lean_rh

Port of `Stage3.TableLandauClose`'s closure from `lean_stage3` (Lean v4.32.2) to
this kernel (Lean v4.37.0-rc1). The closure has 138 modules; 53 were already here
from the `Stage3.RouteTight` port, 85 were copied unchanged from `lean_stage3`.
For the 35 modules already here that differ from `lean_stage3`, the lean_rh
version was kept (every difference is an earlier port fix to a proof).

Each row below is a copied module whose proof had to change, with the exact change.
No statement changed. No `sorry`, `axiom`, `native_decide`, or checking-weakening
option was added.

| module | line(s) | change | reason |
|---|---|---|---|
| SieveExact | 98 | inserted `rw [survivors, Finset.mem_filter]` before the `simp only [survivors, smallPrimes, …]` in `survivors_eq` | the `simp only` unfolds `smallPrimes` inside the filter predicate first, after which `Finset.mem_filter` no longer matches; the membership fell to `List.Mem` and the `rintro` patterns failed |
| ZetaEM | 395 | `Finset.prod_le_prod` → `Finset.prod_le_prod₀` in `prod_norm_le` | on this Mathlib `Finset.prod_le_prod` is the ordered-monoid lemma (needs `MulLeftMono ℝ`); the semiring lemma is `prod_le_prod₀`, same arguments |
| WeilDetect | 84 | `def OffLineBox` → `noncomputable def OffLineBox` | `riemannZeta.zeroes_rect` is `noncomputable` on this PNT+, so the def no longer compiles |
| ExplicitLeft | 106, 108 | `congr 1` → `refine congrArg₂ (· * ·) rfl ?_` (twice, in `hPV`) | `congr 1` times out at `isDefEq`; the same fix as the earlier port's `Glue.lean` 1035/1037, whose proof this one copies |
| ExplicitLeft | 542, 549, 554, 579 | `apply ContinuousOn.div continuousOn_const` → `refine ContinuousOn.div₀ (f := …) (g := …) continuousOn_const ?_ ?_` (functions as in `Glue.lean` 818–859) | line 541 timed out in tactic execution; this block copies `Glue.lean` 818–859, and the earlier port's fix there was applied as is (I did not test the old line alone) |
| PiToPsi | 56 | `(by norm_num)` → `(by norm_num : (1 : ℝ) < 2)` in `uIcc_two_subset` | `norm_num` now runs before the middle term is unified and leaves `?m < 2` unsolved |
| LeftKernel | 155 | `(by fun_prop)` → `(by fun_prop : Continuous fun t : ℝ => a ^ 2 + t ^ 2)` | without the ascription the goal reaches `fun_prop` with `ℝ` unfolded to its Cauchy structure, and `fun_prop` fails |
| ZeroSquares | 377 | `congr 1` → `refine congrArg₂ (· * ·) rfl ?_` in `step4` of `card_zeros_le` | `congr 1` times out at `whnf` (4000000 heartbeats); the same fix as the earlier port's `Glue.lean` |
| LeftSmooth | 47, 475, 476, 489, 491 | `(by fun_prop)` → `(by fun_prop : Continuous fun t : ℝ => <denominator>)` with the denominator of each line (`a ^ 2 + t ^ 2`, `kc ^ 2 + t ^ 2`, `(1/4:ℝ) ^ 2 + t ^ 2`) | the LeftKernel failure, five times |
| LeftSmooth | 475, 476 | `(fun t => by positivity)` → `(fun t => (by positivity : <denominator> ≠ 0))` | after the ascription the `positivity` goal is a beta-redex `(fun t => …) t ≠ 0`, which `positivity` refuses |
| TablePiR | 111 | `(Filter.EventuallyEq.refl _ _).inter Ioi_ae_eq_Ici.symm` → `(Filter.EventuallyEqSet.refl _ _).inter Ioi_ae_eq_Ici.symm` in `piK_integral` | on this Mathlib a set equality a.e. is `EventuallyEqSet`, and `EventuallyEq.inter` is a deprecated alias of `EventuallyEqSet.inter`; field notation on `EventuallyEq.refl` no longer finds it. Needed for B11 (`TableRegion` imports `Stage3.TableLogZeta`) |
| FiniteOffLinePi | 305–307 | `exact ((h3.const_mul_left _).add (Asymptotics.IsLittleO.sum hoff)).add (Asymptotics.IsLittleO.sum hS)` → `refine Asymptotics.IsLittleO.congr_left (((h3.const_mul_left (C * Real.log 2 + Arem + 8 + 12 * (Mlow * 39000))).add (Asymptotics.IsLittleO.sum hoff)).add (Asymptotics.IsLittleO.sum hS)) (fun r => ?_)` then `simp only [Finset.sum_apply]`, in `rowBound_isLittleO` | on this Mathlib `IsLittleO.sum` states the sum of functions applied at a point, `(∑ i ∈ s, f i) x`, and the goal has the sum inside the function; the constant no longer unifies, so it is named (2026-12-01; `lake build Stage3.FiniteOffLinePi` 18550 jobs, exit 0) |

## Census25 into lean_rh (2026-11-30, queue item A1)

Port of `lean/Census25`'s closure from `lean/` (Lean v4.28.0) to this kernel. The closure has 1862 modules, all copied
unchanged into `census25/` (lib `Census` in `lakefile.toml`), then built one at a time in import order by
`census25_build_seq.sh`. Each row is a module whose proof or `#guard_msgs` pin had to change. No statement changed. No
`sorry`, `axiom`, `native_decide`, or checking-weakening option was added. A pin row only widens the printed axiom
list to the three standard axioms; the patched pins are listed in `census25_guard_patches.json`.

| module | line(s) | change | reason |
|---|---|---|---|
| Zeros | 250 | `#guard_msgs` axiom list `[propext, Quot.sound]` → `[propext, Classical.choice, Quot.sound]` | on this Mathlib the proof reaches `Classical.choice`; still the three standard axioms |
| DepthSix | 140 | `#guard_msgs` axiom list `[propext]` → `[propext, Classical.choice, Quot.sound]` | the Zeros reason |
| MainTerm | `deriv_bdiffR` | `have := ((hg (x - 1)).hasDerivAt).comp x ((hasDerivAt_id x).sub_const 1); simpa using this` → `exact ((hg (x - 1)).hasDerivAt).comp_sub_const x 1` | the `comp` term no longer unifies with the shifted function; `HasDerivAt.comp_sub_const` states it directly |
| Expansion | 135–136 | `convert h2 using 1` then `exact mul_comm _ _` → `convert h2 using 1 <;> first \| rfl \| ring` in `hasDerivAt_F` | `convert` now leaves two goals (the function, closed by `rfl`, and the product order); `mul_comm _ _` was stuck on a `CommMagma ?m` instance |
