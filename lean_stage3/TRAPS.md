# Traps

Error pattern, cause, fix. One row per class. Appended after any build
that shows a class with no row (LOOP.md § 7). Rows 1–12 were paid for on
2026-09-06, units 0329–0335; rows 13–17 come from CLAUDE.md § Stage-3;
rows 18–20 were paid for by unit 0341; row 21 and B10–B11 by unit 0346, rows 22–23 by unit 0347, the
orchestrator's own runs of the loop; row 24 by unit 0349; rows 25-28 by
unit 0352, the first module built under the relay (LOOP.md 4b); row 29 by
unit 0354; row 30 by unit 0357; row 31 by unit 0362; row 32 by unit 0363; row 37 by unit 0365; row 38 by unit 0370; rows 33-36 by the ReZetaCount
build, 2026-09-08.

| # | pattern in the build output | cause | fix |
|---|---|---|---|
| 1 | `No goals to be solved` at a `ring` after `field_simp` or `simp`, or after `congr 1` on a real power | the previous tactic closed the goal; `congr 1` closes `y ^ (1 + -σ) = y ^ (1 - σ)` by `rfl`, since `a - b` unfolds to `a + -b`, while the sibling `y ^ (1 + (-σ - 1)) = y ^ (-σ)` still needs the `ring` (unit 0636) | delete the tactic, or `try ring`; a scratch pass that checks one exponent shape does not certify the other |
| 2 | `Unknown identifier X` where `X` lives in another `Stage3` namespace | namespace not opened | add it to `open` |
| 3 | `mod_cast has type ¬↑m.succ = 0 but is expected ¬False` | `exact_mod_cast` on a cast nonzero fact | `Nat.cast_add_one_ne_zero m` directly, no cast tactic |
| 4 | goals `instAddCommGroup = ...` after `convert h using 1` on a `HasDerivAt.mul` | `convert` diffed into the instances | `funext` the function equality, `rw` it, then `refine h.congr_deriv ?_` |
| 5 | `linear_combination` leaves a residual with the same monomials, opposite sign | `congr_deriv` states `h's derivative = target`; the hand computation used the other order | negate the coefficient |
| 6 | `ring failed` inside `linear_combination`, residual printed | wrong coefficient | the residual equals (coefficient error)×(hypothesis difference); solve for the coefficient from the printed terms |
| 7 | `rw [Nat.factorial_succ]` rewrites the wrong factorial | first match taken | give the argument: `Nat.factorial_succ (2 * m + 1)` |
| 8 | `fun_prop` says `No theorems found for X` on a new definition | `fun_prop` has no continuity lemma for the def | `attribute [fun_prop] continuous_X` after the lemma |
| 9 | `simp only [..., zero_pow (Nat.succ_ne_zero _)]` leaves `c ^ 2 * c ^ k` | `k + 2` did not unify with `succ _` | state `c_pow_one {n} (hn : n ≠ 0)` and pass `hk : k + 2 ≠ 0` |
| 10 | type mismatch `↑(Real.sinh s)` vs `Complex.sinh ↑s` | `← ofReal_sinh` rewritten by hand while `push_cast` normalizes the other way | drop the hand rewrite; let `push_cast` normalize both sides |
| 11 | `norm_num` turns an equation into `True ∨ x = 0` | it cancelled a common factor | prove the scalar identity as its own `have`, then `rw` |
| 12 | info `Try this: ring_nf` and the goal closed | `ring` fell back to `ring_nf` | write `ring_nf` |
| 13 | `set` bodies with `Nat.floor`, `Nat.log`, tsum defs explode defeq | `set` unfolds in the kernel check | prove the facts, then `clear_value`, or parameterize the def as an equation hypothesis |
| 14 | `linarith` drowns after a large hypothesis enters | default preprocessor | `linarith only [...]` or hint-fed `nlinarith [...]` |
| 15 | `rw [hdef]` fails on a `set` definition | beta | `simp only [hdef]` |
| 16 | dotted `comp` continuity lemma mis-unifies | implicit `g`, `f` | pin `(g := ...) (f := ...)` |
| 17 | `pow_le_pow_left` does not resolve | renamed | `pow_le_pow_left₀`; also `inv_anti₀`, `abs_add_le`, `Summable.tsum_le_tsum`, `norm_pos_iff`, `one_div_le_one_div_of_le` |
| 18 | `nlinarith` reports `linarith failed to find a contradiction` on a short context whose goal is a positive constant times a bracket | the whole proof is the product of two hypotheses and that product is not in the hint list | name the bracket's positivity as its own `have hb`, then `nlinarith [mul_pos h1 hb]` |
| 19 | `#guard_msgs` refuses a `#print axioms` pin, the diff adding `sorryAx` | a proof earlier in the same module failed, so the theorem is a sorry | fix the earlier errors; these pins are a cascade, they inflate `errors_first` and are not a class to chase |
| 20 | warning `Variable name X is not explicitly referenced` | a hypothesis in the statement the proof never uses | drop it from the statement and prove it follows from the rest (a positive error term can force the sign the dropped hypothesis asserted) |
| 21 | `field_simp` leaves `(1 - (m+2) * 0)`-type residue and the goal is not closed | a literal `- 0` or `* 0` inside the expression (here from a `Tendsto` limit at `0`) | `rw [sub_zero]` / `simp only [mul_zero, sub_zero]` before `field_simp` |
| 22 | `Unknown identifier pow_le_pow_left` (or another order lemma without a subscript) | the lemma was renamed with a `₀` suffix on this Mathlib (`pow_le_pow_left₀`, `div_le_div_iff₀`, `inv_le_comm₀`) | add `₀`; grep the name first (LOOP § 2) |
| 23 | `dsimp made no progress` after `filter_upwards … with n`, or `` `simp` made no progress `` at a bare `simp only` in the `EqOn` goal of `IntegrableOn.congr_fun h (fun y hy => ?_)` | the goal is already beta-reduced; `filter_upwards` did it, and the `fun y hy => ?_` binder of an `EqOn` argument does too (unit 0639) | drop the `dsimp only` or the bare `simp only`, and `rw` at once |
| 24 | `Unknown identifier le_or_lt`, then `Tactic rcases failed: x is not an inductive datatype` on the next line | the case-split lemma is `le_or_gt` on this Mathlib (`lt_or_ge` for the other order); one root shows as two error lines, the unknown name and the `rcases` left with a metavariable | `rcases le_or_gt 0 x with h | h`; grep the name first (LOOP § 2) |
| 25 | `simp [<def>]` on a conjugation identity leaves `2 = (starRingEnd ℂ) 2 ∨ <rest> = 0` | `simp` cancelled the leading numeral factor and split the goal into a disjunction (row 11's family, `simp` rather than `norm_num`) | `simp only [<def>, Complex.ofReal_neg, map_mul, map_sub, map_pow, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I]`, then `ring` |
| 26 | `Complex.re_sum f` reports a type mismatch whose actual type is `∀ (f : α → ℂ), …` | the `Finset` is a section `variable` and is the first explicit argument, though it appears only in the conclusion | write `Complex.re_sum s f`, or use it as a rewrite: `rw [Complex.re_sum]` |
| 27 | `neg_le_of_abs_le h` rejects `h : |z.re| ≤ ‖z‖` "but is expected to have type `|‖z‖| ≤ z.re`" | the goal `-z.re ≤ ‖z‖` unified with the conclusion `-b ≤ a` the other way round (row 16's family, at a non-dotted lemma) | name the intermediate: `have h1 : -‖z‖ ≤ z.re := neg_le_of_abs_le (Complex.abs_re_le_norm z)`, then `linarith`/`nlinarith` |
| 28 | `nlinarith` fails on `x * y * L ≤ X * Y * L` with `x ≤ X`, `y ≤ Y`, `0 ≤ L`, `0 ≤ x`, `0 < y` all in the hint list | the conclusion is a product of three bounded factors and `nlinarith` multiplies hypothesis pairs, not triples | chain it factorwise, `mul_le_mul` for `x*y ≤ X*Y` and then `mul_le_mul_of_nonneg_right … hlog` (unit 0352's one `sorry`, closed by the foreman with exactly this chain) |
| 29 | `nlinarith [h1, h2]` reports `linarith failed to find a contradiction` on a goal whose certificate is the plain sum `h1 + h2 + h3` of hypotheses already in the context | row 14's family at the hint-fed form: the context also carries derived facts mixing `Real.pi` and `Real.pi⁻¹` monomials (here `hmul`, `hexp`, `hstep`, `hθpi` beside the three that matter), and the products `nlinarith` adds over them bury the linear certificate | `linarith [h1, h2, h3]` alone fails too, because linarith takes each product as one atom; name the rearrangement as its own identity, `have key : (e'^2 - D^2) * (1 - 2*θ/Real.pi) - 2*e'*D*θ = (e'^2 - D^2) - θ * (2*e'*D + 2*(e'^2 - D^2)/Real.pi) := by ring`, then `linarith [h1, h2, h3, key]` (unit 0354's one `sorry`, `WeilPowerNear.bracket_nonneg`, closed by the foreman with exactly this) |
| 30 | warning `` `push_neg` has been deprecated. Prefer using `push Not` instead. `` with a macro suggestion in the message | Mathlib at the pin deprecated `push_neg` | it is a warning, so it does not count in `errors_first` and the build is clean; write `push Not at h`, or drop the tactic where the next step is `omega`, which reads a negated linear hypothesis `¬ x ≤ y` directly (unit 0357's `blocked_card_le`) |
| 31 | `Unknown identifier D` at a statement copied verbatim from a design block, where every module the block's `open` line names is opened | the block's `open` line lists the modules whose theorems it composes; a constant that appears only inside a composed theorem's statement can live in a further namespace, reached in the source module through that module's own `open` and not through the import (`WeilPowerGauss.D` inside `WeilPowerPhase.re_S_sq_ge`), and `open` is not transitive | add the namespace to the module's `open` line and record the addition as an ASSUMED pin; catch it in the § 2 scratch pass by writing every constant of the copied statements as its own one-line `example`, which is where unit 0362 caught this one |
| 32 | `Unknown identifier ArgIdentity.zetaArgContour` at a statement copied verbatim from a design block, where the block's Composes line quotes the declaration under that namespace | the block named the namespace after the file it read (`Stage3/ArgIdentity.lean`), and the file declares `namespace Stage3`; a Stage-3 module's namespace is not its file name, and the older modules put their theorems in `Stage3` | `grep -n '^namespace\|^end ' <file>` for the enclosing namespace of the declaring line and qualify from that (`Stage3.zetaArgContour`), then record the change as an ASSUMED pin; the § 2 scratch pass catches it as a `#check` of every composed name before the module is written, which is where unit 0363 caught this one |
| 33 | `linarith [h0]` fails on a goal `∑' n, 1 / f n = c` whose hypothesis `h0` says exactly that, after a `norm_num at h0` | `norm_num` rewrote `1 / x` to `x⁻¹` inside `h0`'s `tsum` body and left the goal's `1 / x` alone, so the two sums are different atoms and `linarith` sees no relation between them | do not run `norm_num at h0` on a hypothesis carrying a `tsum`; peel the numeral term with a `show`-typed `tsum_congr` rewrite and clear the `n = 0` term with a targeted `simp only`, keeping `1 / x` on both sides |
| 34 | `simp [Complex.ext_iff]` on a conjugation identity closes the real part and leaves `a - T = a + -T` | `Complex.sub_im` normalises the left side to a subtraction and the right side, coming through `starRingEnd`, to an addition of a negation | `simp [Complex.ext_iff, sub_eq_add_neg]` |
| 35 | `rw [h]` reports `Did not find an occurrence of the pattern` and the goal prints as `‖(fun x => e x) x‖ ≤ c` | the function was passed explicitly to a lemma (`Finset.card_le_card_of_injOn (fun x => …)`), so `intro x hx` left the application unreduced; row 15's family at an explicit functional argument rather than a `set` | `beta_reduce` or `show` the reduced goal before the `rw`, or `simp only []` first |
| 36 | `simp only [<def>, ENat.toNat_eq_zero]` reports the second lemma unused and leaves `(<expr>).toNat ≠ 0` | `Ne` is notation for `¬ (_ = _)` and `simp only` does not unfold it, so the `toNat _ = 0` pattern never appears | add `ne_eq` to the simp set |
| 37 | `Application type mismatch` on a lemma the § 2 scratch pass `#check`ed clean, the two instance paths printed as `Real.pseudoMetricSpace` against `SeminormedGroup.toPseudoMetricSpace` | the name is the multiplicative member of a `to_additive` pair and the codomain is `ℝ`; a bare `#check` elaborates it against fresh metavariables and cannot see the mismatch | use the additive partner named in the `@[to_additive …]` attribute (`IsCompact.exists_bound_of_continuousOn'` → `IsCompact.exists_bound_of_continuousOn`); in § 2 write the name as an `example` at the module's own types, never a bare `#check` (unit 0365) |
| 38 | `rcases lt_trichotomy x a with hxa | rfl | hxa` fails downstream with `Unknown identifier 'a'` at every later reference to the endpoint `a` | the middle `rfl` runs `subst` on `x = a` and eliminates the LOCAL variable `a`, not `x`; the body that keeps naming `a` sees it as an unknown | name the equation (`hxa_eq : x = a`) and `rw [hxa_eq]` where the body needs it, so `a` survives as a hypothesis (unit 0370) |
| 39 | `rw [← integral_ofReal]` reports `Did not find an occurrence of the pattern ↑(∫ x, ?f x ∂?μ)` on a goal that prints exactly that with a real integral cast to `ℂ` | `integral_ofReal` is stated for `RCLike` and its cast is `RCLike.ofReal`; the goal's cast is `Complex.ofReal`, which prints the same | `integral_complex_ofReal`, the `ℂ` form (unit 0385) |
| 40 | `h.mono hmeas ?_` on `h : IntegrableOn f s` reports `Application type mismatch`, expected `?t ⊆ s` | dot notation on an `IntegrableOn` resolves to `IntegrableOn.mono` (a subset), never to `Integrable.mono` (a norm bound) | write `Integrable.mono h hmeas ?_` in full (unit 0386) |
| 41 | `convert h using 1` on a `HasDerivAt` built with `.mul`, `.sub` leaves a goal `addCommGroup = …toAddCommGroup` and the next `rw` finds no pattern | the built function is a `Pi` product and difference, and `convert` descends into instances before the derivative | restate: `have h2 : HasDerivAt <named fn> <the derivative as built> y := h`, then `h2.congr_deriv` and the algebra (unit 0386) |
| 42 | `rw [integral_add (hA.sub hB) hC]` reports the pattern `∫ (f - g) a + …` not found | `Integrable.sub` is stated for the `Pi` difference `f - g`; the goal has `fun y => f y - g y` | pass the function: `integral_add (f := fun y => f y - g y) (hA.sub hB) hC` (unit 0386) |
| 43 | after `HasDerivAt.pow` the algebra goal keeps `(Real.log ^ (1 + k)) y` beside `Real.log y ^ k` and `ring` does not close it | `.pow` builds the function as a `Pi` power `Real.log ^ n`; `ring` treats its application as an atom | `simp only [Pi.pow_apply]` before the algebra (unit 0389) |
| 44 | a `have` whose statement is `∫ y in s, f y + c * ∫ y in s, g y` leaves `unsolved goals` with the right side printed as one integral | the integral binder extends to the end of the line: the statement parsed as `∫ y in s, (f y + c * ∫ …)` | parenthesize each integral: `(∫ y in s, f y) + c * (∫ y in s, g y)` (unit 0396) |
| 45 | `(deterministic) timeout at …Linarith…`, and a second timeout at `whnf` reported at the declaration, in a proof with many hypotheses | `nlinarith` was called on a goal that is linear once one product is expanded; it multiplies pairs of the whole context | state the expansion as a `have e : (a - b) * U = a * U - b * U := by ring` and close with `linarith` (unit 0399) |
| 46 | `(h.const_mul c).congr_fun …` on `h : IntegrableOn f s` reports `Invalid field congr_fun … And.congr_fun` | `Integrable.const_mul` returns an `Integrable`, which dot notation reads as its unfolded conjunction, so the `IntegrableOn` namespace is not searched | write `IntegrableOn.congr_fun (h.const_mul c) …` in full (units 0396, 0401) |
| 47 | `rw [Real.log_pow] at h` then `linarith` fails; `h` reads `(↑K + 1) * log 2 ≤ log (x ^ 2)` | `h : log T ≤ log (x ^ 2)` came from a hypothesis stated before `set T := 2 ^ (K + 1)`, so its left side is still a power and `rw` took the first match | state the side you want as its own `have h2 : Real.log (x ^ 2) = 2 * L` and let `linarith` combine (unit 0407) |
| 48 | `Ambiguous term Li`, possible interpretations `_root_.Li` and `Stage3.Li`, at every use, in a module that opens `Stage3` from another namespace | upstream declares a root `Li`; inside `namespace Stage3` the local one wins, under `open Stage3` neither does | write `Stage3.Li` in full (unit 0427) |
| 49 | `(deterministic) timeout at whnf` or `isDefEq` reported at a long declaration whose every step checks alone | the heartbeat budget is per declaration, so a long proof runs out even when no step is slow | split the proof into lemmas, one per part (`ApproxBounds.resY_T1`…`resY_T4`, `resY_den`), or raise `maxHeartbeats` above the docstring (unit 0532) |
| 50 | `gcongr` makes no progress, or leaves side goals it should see, on a term built from a `set` name | `gcongr` matches the syntactic shape and does not unfold a `set` local | `unfold`, `rw [hdef]` or `simp only [name]` the `set` name before `gcongr` (unit 0532) |
| 51 | `hasDerivAt_tsum` stalls on `NormedSpace ℝ ?m` | the summand and its derivative are left for unification, and the target space is not determined | pass `g` and `g'` to `hasDerivAt_tsum` explicitly (unit 0533) |
| 52 | `linarith` fails after `norm_num at h` though the two hypotheses look alike | `norm_num at h` rewrote `‖s/2‖` to `‖s‖/2` in `h` only, so the companion hypothesis keeps the other form | normalize both: `norm_num at h h'`, or state the bound in one form from the start (unit 0533) |
| 53 | `rw` finds no pattern in `(fun t => f t) t` after rewriting with a `funext` equality | the application is not beta-reduced, so the pattern sits under a lambda | `beta_reduce` (or `simp only []`) before the `rw` (unit 0533) |
| 54 | about ten cascading type errors after writing `(deriv f t : ℂ)` for `f : ℝ → ℝ` | the ascription sits inside `deriv`, so Lean elaborates `deriv` at `ℝ → ℂ` | cast outside: `((deriv f t : ℝ) : ℂ)` (unit 0534) |
| 55 | a helper with implicit interval endpoints applies to the wrong `Icc` and the goal no longer matches | the endpoints were unified from the first `Icc` in scope | pass them by name, `(a := T/4) (b := 2*T)` (unit 0534) |
| 56 | a hypothesis `W : Weight T (Real.log T)` is shown as an inaccessible `W✝` after `set L := Real.log T`, and lemmas about `W` stop applying | `set` rewrites `Real.log T` to `L` in the types of hypotheses too, so `W` gets a new type and the old name is shadowed | use `have hL : L = Real.log T := rfl` with a plain `let`/abbreviation, or `set ... with hL` and then `rw [← hL] at *` only where needed, or skip `set` and write `Real.log T` (unit 0538) |
| 57 | `omega` fails with a counterexample listing `N / Y` as `d ≤ -1` after `set a := N / Y` | `set` leaves `a` as a local definition `omega` does not unfold, and the division facts are not in context | state the needed facts first (`Nat.div_lt_self`, `Nat.lt_mul_div_succ`), then `generalize N / Y = a at … ⊢` (unit 0540) |
| 58 | `rw [abs_mul, abs_of_nonneg (by linarith)]` leaves a failing `by linarith` side goal | the rewrite lands on the first `|·|` in the goal, so the side goal is about the wrong term (the first-match family of row 7) | name the term: `abs_of_nonneg (show 0 ≤ f t - f (t+1) by linarith)` (unit 0540) |
| 59 | `unexpected token 'set_option'; expected 'lemma'` | `set_option … in` sits between a `/-- … -/` docstring and its `theorem` | put `set_option … in` before the docstring (units 0541, 0542) |
| 60 | `linarith` or `unfold` cannot see a field of a structure built in a `def … : WeightAll T L :=` with `have`s, e.g. `Wu.C1` for `twC W.Cj 1` | the field is behind the structure instance and is not unfolded | restate the goal in the definitional form with `show (1 + twC W.Cj 1 + twC W.Cj 2) * _ ≤ _` (unit 0541) |
| 61 | a `calc` whose left side matched no longer matches after `push_cast` | `push_cast` rewrote `((k + 1 : ℕ) : ℂ)` to `↑k + 1` in the goal while a `have` keeps `↑(k + 1)` | rewrite with `Nat.cast_mul` and `rw`, and no `push_cast` before the `calc` (unit 0541) |
| 62 | iterated derivatives of `t ↦ t ^ s` (`cpow`) on `ℝ → ℂ` stall | `cpow` at a real variable carries the branch and its smoothness is awkward | write `G_k(t) = cexp ((s − k) * Real.log t)`: `G_k′ = (s − k) G_{k+1}` exactly on `Ioi 0`, induct with `Set.EqOn.iteratedDeriv_of_isOpen`; global smoothness of a weight vanishing near 0 by `contDiff_iff_contDiffAt` and `congr_of_eventuallyEq` (unit 0541) |
| 63 | `motive is not type correct` from `rw` inside `if _ then _ else _` | the iff rewrites the condition, and the `Decidable` instance depends on it | `simp only [the iff]` (unit 0542) |
| 64 | `add_le_add_left h _` gives `a + c ≤ b + c` where `c + a ≤ c + b` was wanted | the side the constant is added on differs from the name's reading in this Mathlib | write `add_le_add h1 h2` explicitly (unit 0542) |
| 65 | `Complex.norm_exp_sub_one_le` needs `‖x‖ ≤ 1` | that lemma is the local form | `Complex.norm_exp_sub_sum_le_norm_mul_exp x 1` gives `‖eˣ − 1‖ ≤ ‖x‖ e^‖x‖` with no condition (unit 0542) |
| 66 | hand proofs that a step function `t ↦ Σ_{n ≤ t} a n` is integrable grow long | Abel summation was done by hand | Mathlib's `AbelSummation`: `sum_mul_eq_sub_integral_mul₀'` and `integrableOn_mul_sum_Icc` (unit 0542) |
| 67 | a copied proof that ran inside its original hits a heartbeat timeout (whnf, isDefEq) | a `set x := c * Real.exp (10 * κ) with h` added to it is unfolded again and again | make the constant opaque: `obtain ⟨x, hx⟩ : ∃ c, c = … := ⟨_, rfl⟩` (unit 0543; near rows 13 and 49) |
| 68 | `rw [norm_div]` on `‖1/4 + ↑t/2 * I‖` makes the next `rw` find no pattern | the rewrite lands on the `1/4` first (the first-match family of row 7) | recast the terms as real casts, `↑(1/4:ℝ) + ↑(t/2:ℝ) * I`, before taking norms (unit 0543) |
| 69 | `Complex.ext <;> simp` on `wm t = conj (wp t)` leaves `(↑t / conj 2).im = 0` | `simp` does not push `conj` through the numeral division | `simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_one, map_ofNat]` then `ring` (unit 0543) |
| 70 | `field_simp` leaves `(n : ℂ)⁻¹` for `n : ℕ` with `hn0 : (0:ℝ) < n` in context | `field_simp` needs the nonvanishing in the field it clears | put `hnC : (n : ℂ) ≠ 0` in context, or use `mul_div_cancel₀ _ hnC` (unit 0543) |
| 71 | `typeclass instance problem is stuck SummationFilter.LeAtTop ?m` from `hasSum_sum_of_ne_finset_zero` or `hasSum_ite_eq` | this Mathlib has summation filters, and with no expected type the filter is left open | state the `HasSum` type in a `have` first (unit 0544) |
| 72 | a `∏`/`∑` body takes in a division meant to sit outside it: `∏ p ∈ s, (1 + q p) / d` | the binder body runs to the end of the term (the `Finset` form of row 44) | parenthesize the product: `(∏ p ∈ s, (1 + q p)) / d` (unit 0544) |
| 73 | after `rintro ⟨k, m⟩` on a `Σ _ : ℕ, ℕ`, a later `rw` finds no `k` | hypotheses keep `⟨k, m⟩.fst`, and lemmas applied with implicit arguments carry that form on | pass `(k := k) (m := m)` explicitly (unit 0544) |
| 74 | `failed to synthesize MulLeftMono ℝ` from `Finset.one_le_prod'` | that lemma is for ordered monoids that ℝ is not | `prod_le_prod (fun _ _ => zero_le_one) h` after rewriting `1 = ∏ _, 1` (unit 0544) |
| 75 | bare `sum_range_succ` rewrites the wrong pattern, `∑ i ∈ range ?n, ?a (i + 1)` | under `open Finset SdiagLead` the name resolves to another lemma | write `Finset.sum_range_succ` (unit 0544) |
| 76 | `unexpected token 'Σ'; expected '_' or identifier` at a name like `Σs` or `hΣ0` | `Σ` is the sigma-type binder token and cannot start or sit in an identifier | use ASCII or another letter, `Sψ` (unit 0545) |
| 77 | `fun_prop` on `AnalyticAt ℂ (fun q : ℂ × ℂ => …) q` fails with `No theorems found for Prod.fst` | the projections are not registered for analyticity | add `theorem afst {q : ℂ × ℂ} : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) q := analyticAt_fst` and its `snd` twin, `attribute [local fun_prop] afst asnd`, and `fun_prop (disch := assumption)` for nonzero denominators (unit 0545) |
| 78 | `Unknown constant one_div_pow.symm` from `rw [one_div_pow.symm]` | `.symm` on a lemma with implicit arguments is not resolved as a constant | `rw [← one_div_pow]` (unit 0545) |
| 79 | `rw [integral_add (j1.add …) …]` finds no pattern | `Integrable.add` states the Pi sum `(f + g) a` while the goal has a lambda (the family of row 42) | rewrite with bare `integral_add` and close the side goals after: `all_goals first \| exact j1 \| exact j2.const_mul _` (unit 0545) |
| 80 | `typeclass instance problem is stuck IsLocallyFiniteMeasure ?m` from `Continuous.intervalIntegrable` | with no measure named, the measure is left for unification | pass `(μ := volume)` (unit 0547) |
| 81 | `rw [Real.smoothTransition.zero_of_nonpos (… (by linarith))]` on a product of two `smoothTransition`s leaves a failing side goal | the rewrite unifies with the first factor, so the inline proof is about the other factor's sign (the family of row 58) | state the argument as a named `have h3 : … ≤ 0` and `rw [… h3]` (unit 0547) |
| 82 | `field_simp; ring` leaves unsolved goals on a derivative built with `HasDerivAt.inv` and `.mul` | the derivative carries `(fun y => x + y)⁻¹ y` unreduced, a Pi inverse (the family of row 43) | `simp only [Pi.inv_apply]` before `field_simp; ring` (unit 0548) |
| 83 | a numeric bound from `Real.exp_bound'` fails at `le_of_eq` | the stated Taylor remainder `x^n (n+1)/(n! n)` was typed wrong | compute the rational in Python first and paste it (unit 0548) |
| 84 | `continuous_finset_sum` warns deprecated; `continuous_iff_continuousOn_univ` is an unknown name | renamed on this Mathlib | `continuous_finsetSum`; `continuousOn_univ.mp` (unit 0549) |
| 85 | `whnf` timeout at `exact continuousOn_univ.mp (h.comp hmap.continuousOn _)` | Lean unifies the composition `(fun p => F p.1 p.2) ∘ (fun t => (σ, t))` with the applied definition `F σ` by unfolding | state the `∘` form as a `have`, prove the equality by `rfl`, and `rw` it (unit 0549) |
| 86 | `apply mul_le_mul_of_nonneg_left` fails on `π * x ≤ π * C * L^3` | the right side associates as `(π * C) * L^3` | `rw [mul_assoc]` first (unit 0549) |
| 87 | `don't know how to synthesize implicit argument` from `eventually_ge_atTop _` inside a long `Eventually.and` chain | the bound is left for unification across the chain and its `.mono` | pass each bound explicitly (unit 0549) |
| 88 | a defect `riemannZeta.N T − lineCount T` comes out negative, and `N T = lineCount T` fails at some heights even under RH | `riemannZeta.N` counts the zeros with height below T (open), while `lineCount` and `allCount` count height at most T (closed) | define the defect from `allCount`, and move to just above T with `Defect.exists_right` and `N_eq_allCount_right` (unit 0552) |
| 89 | the order symmetry under ρ ↦ 1 − conj ρ seems missing for `riemannZeta.order` | it is stated for `analyticOrderNatAt` as `ContourShift.zeta_order_reflect` | convert with `ContourShift.order_bridge` and `exact_mod_cast` (unit 0552) |
| 90 | `grep one_sub` finds no mirror map on the zeros | it is named `SpiralLink.mirrorZ` | grep `mirror` (unit 0552) |
| 91 | `Real.log_pow n T` is a type mismatch, `T` expected `ℕ` | the explicit arguments are `(x : ℝ) (n : ℕ)` | `Real.log_pow T n` (unit 0553) |
| 92 | `rw [Metric.mem_ball] at hd` finds no pattern after `obtain` from `h.eventually (Metric.ball_mem_nhds _ one_pos)` | the membership is already unfolded to `dist … < 1` | `rw [Real.dist_eq] at hd` alone (unit 0553) |
| 93 | `rw [h1, h2] at hX3 hX4` fails with did not find pattern | one of the hypotheses lacks one pattern, and the rewrite at several locations fails as a whole | split the `rw` per hypothesis (unit 0553) |
| 94 | a type mismatch and a sorry cascade at `(Q.eval (1/2) : ℂ)` for `Q : ℝ[X]` | the ascription makes Lean elaborate `eval` at `ℂ[X]` (the family of row 54) | cast outside: `((Q.eval (1/2 : ℝ) : ℝ) : ℂ)` (unit 0556) |
| 95 | a rewrite stated with `fun z => ((f z)⁻¹)⁻¹` misses after `AnalyticAt.inv` | `.inv` builds the Pi inverse `(fun z => f z)⁻¹` (the family of rows 43 and 82) | state the equality in the Pi form (unit 0556) |
| 96 | a line lemma passed to `simp` goes unused and the goal stays open | `simp` turns `1/2` into `2⁻¹` inside the argument of `completedRiemannZeta` | `rw [Complex.ofReal_im]; exact HardyZ.xi_line_real t` (unit 0556) |
| 97 | `unterminated comment` at the end of a file built from a copied theorem | a `sed -n A,B` copy took in the opening `/--` of the next docstring | end the range before the next docstring, and check the copy's last lines (unit 0556) |
| 98 | `linarith` fails with the bound in context as `abs_le.mp h` | `linarith` does not split a conjunction hypothesis | `obtain ⟨h1, h2⟩ := abs_le.mp h` first (unit 0557) |
| 99 | `simp only [coeff_C_mul, coeff_C_mul_X_pow]` leaves `(X ^ k).coeff i` | `coeff_C_mul` fires first, so `coeff_C_mul_X_pow` no longer matches | `simp [coeff_X_pow, hi]` (unit 0557) |
| 100 | `field_simp` leaves `\|q\| * (1/L)^j * M * L^j = \|q\| * M` | `field_simp` does not cancel `(1 / L) ^ j` against `L ^ j` | `rw [one_div_pow]` before `field_simp` (unit 0557) |
| 101 | deprecation warnings at `Polynomial.eval_finset_sum`, `Polynomial.finset_sum_coeff` | renamed on this Mathlib | `Polynomial.eval_finsetSum`, `Polynomial.finsetSum_coeff` (unit 0557) |
| 102 | `AnalyticAt.comp` or `ContinuousAt.comp` with an inner lambda `fun x => (x, y)` or `fun t => σ + t*I` fails to unify | the inner function is unified with a curried constructor, `Prod.mk α₀` or `HAdd.hAdd ↑σ₀` | `AnalyticAt.comp_of_eq (g := F) (f := fun x => (x, y)) hF hp rfl`, or `ContinuousAt.comp_of_eq … rfl` (unit 0558) |
| 103 | `iteratedDeriv_fun_sub` misses on `fun z => A z - B z * c` | the smoothness hypothesis from `AnalyticAt.mul` is in Pi form (the family of rows 42 and 79) | pass `(f := A) (g := fun z => B z * c)` with a typed `have hB' : ContDiffAt ℂ k (fun z => B z * c) x` (unit 0558) |
| 104 | `simp_rw [← lemma hL0]` with `hL0 : 0 < L` makes no progress after `set L := Real.log T` | `set` rewrote only the hypotheses present when it ran; facts specialized later from `∀ T` hypotheses still carry `Real.log T` (row 56's family) | no `set` for `L` (unit 0558) |
| 105 | `field_simp` leaves `(r / L) ^ k` unexpanded | `field_simp` does not distribute a power over a quotient | `rw [div_pow]` first (unit 0558) |
| 106 | deprecation warnings at `integral_finset_sum`, `integrable_finset_sum` | renamed on this Mathlib (row 84's family) | `integral_finsetSum`, `integrable_finsetSum` (unit 0558) |
| 107 | `simp` on `(1 - X : ℝ[X]).coeff 1 = -1` leaves `coeff 1 1 = 0` | `simp` does not close the constant polynomial's coefficient | `rw [coeff_sub, coeff_one, coeff_X_one]; norm_num` (unit 0558) |
| 108 | `Function expected at AnalyticAt.div_const hGa` from `hGa.div_const (Gammaℝ w)` | `AnalyticAt.div_const` takes its constant implicitly on this Mathlib | `hGa.div_const (c := Gammaℝ w)` (unit 0559) |
| 109 | `rw [iteratedDeriv_fun_mul …]` misses on `fun z => z * ψ z` | the lemma states the factor as `id` | pass `(f := fun z : ℂ => z) (g := ψ)` with `contDiffAt_id` (unit 0560) |
| 110 | `iteratedDeriv_comp_const_mul` asks for a global `ContDiff` | Mathlib's statement is global | prove the local version by induction from `deriv_comp_mul_left` and `deriv_const_mul_field'` (unit 0560) |
| 111 | `rw [eq_div_iff]` finds no pattern on `↑(a / b)`, and `field_simp` leaves `(↑R)⁻¹` | the cast wraps the quotient; and `field_simp` needs `(R : ℂ) ≠ 0` in context | `push_cast` first; put the cast's nonvanishing in context (unit 0560) |
| 112 | `simp only [f]` on a structurally recursive `def` unfolds `f R 1`, `f R 2` but leaves `f R 0` | the equation lemmas fire on the successor cases at numerals | `show f R 0 = … from rfl` (unit 0560) |
| 113 | `rw [lemma]` with pattern `fun x => ?f (?c * x)` misses a beta-redex `(fun a => g a b) (c * x)` (the family of rows 35 and 53) | the redex is not reduced | `exact congrFun (lemma …) x`, or `beta_reduce at h` before the `rw` (unit 0560) |
| 114 | a two-variable neighbourhood with `y` outermost, `∀ᶠ y, ∀ᶠ x`, is hard to state | the product filter's order | `(isOpen_ne_fun (continuous_snd.add continuous_fst) continuous_const).mem_nhds`, then `rw [nhds_prod_eq]` and `.curry` (unit 0560) |
| 115 | parse errors far from the cause in a module with `open Polynomial` | `X` is the polynomial notation there and cannot be a binder or local name | rename the variable (unit 0561) |
| 116 | `unexpected token 'at'; expected ':='` two lines after a nested `have … := by` that ends in a one-step `calc` | the `calc` swallowed the following tactic lines | close with `exact` (unit 0561) |
| 117 | `simp only [Set.mem_Iic] at h` makes no progress after `eventually_atTop.mp` of a `Tendsto … .eventually (Iic_mem_nhds …)` | the membership is already unfolded to `x ≤ c` | drop the `simp` (unit 0561) |
| 118 | `LevinsonMollEdge.edge_le_gen` and `arg_term_le_of_pos` do not apply to Conrey's `V` | they ask analyticity on all of `ℂ ∖ {1}`, and `V` has the poles of the completed zeta at 0 and 1 | use the copies in `FloorQEdge` that ask `Im > 0` or `t ∈ [a, b]` (unit 0561) |
| 119 | `Application type mismatch … expected ℝ` at `t + h`, and `linarith` fails on `t + ?m < t` | a `have h := …` shadowed the window length `h : ℝ` | name the hypothesis differently (unit 0563) |
| 120 | `#check riemannZeta_order_pos_nontrivialZero` reports an unknown name | the upstream lemma is in namespace `Kadiri` (row 2's family) | `open Kadiri` or write `Kadiri.riemannZeta_order_pos_nontrivialZero` (unit 0563) |
| 121 | ``Unknown identifier `intervalIntegrable_log'` `` | the lemma is in namespace `intervalIntegral` (row 2's family) | `intervalIntegral.intervalIntegrable_log'` (unit 0566) |
| 122 | `convert h using 1` on `IntervalIntegrable.sum`'s output leaves an instance goal `NormedAddGroup.toENormedAddMonoid = …` | the lemma is stated over `ENormedAddCommMonoid ε`, and ℝ's instance path differs | a short `Finset.induction_on` helper with `IntervalIntegrable.add` (unit 0566) |
| 123 | `Unknown constant Real.log_two_pos`, and `positivity` fails on terms with `Real.log 2` or `Real.log (84 * t)` | the name does not exist on this Mathlib, and `positivity` does not know the logarithm's sign there | `Real.log_pos (by norm_num : (1:ℝ) < 2)`, and pass the sign by `linarith [Real.log_pos …]` (unit 0566) |
| 124 | `.re` sticks after `simp` on `((Real.log n : ℝ) : ℂ)` | the simp lemma `Complex.natCast_log` rewrites it to `Complex.log ↑n` | `simp [-Complex.natCast_log]` (unit 0566) |
| 125 | an index type mismatch from `hasDerivAt_tsum (u := fun n => … Real.log n …)` | the binder elaborates as `ℝ` | annotate `fun n : ℕ` (unit 0566) |
| 126 | `simpa` on a `ContinuousLinearMap.comp_hasDerivAt` result leaves `⇑reCLM ∘ Ψ` | simp does not match it to `fun t => (Ψ t).re` | `exact h`, which closes by defeq (unit 0566) |
| 127 | `intervalIntegral.integral_eq_sub_of_hasDerivAt … ?_ ?_` inside a `have` cannot infer the endpoints | the holes leave `a`, `b` undetermined | pass `(a := …) (b := …)` (unit 0566) |
| 128 | `field_simp` on `π * (1/π * X) = X` reorders `↑t * I` inside an integrand on one side only | `field_simp` normalizes under binders asymmetrically | `rw [← mul_assoc, mul_one_div_cancel Real.pi_ne_zero, one_mul]` (unit 0566) |
| 129 | `Littlewood.order_ne_top` does not apply when ζ may vanish at the rectangle's corner | it assumes `f z ≠ 0` at the corner `z` | `TuringLWSplit.order_ne_top_of` with any nonvanishing point of the rectangle (unit 0566) |
| 130 | `tsum_sub` is an unknown name | it is now only `Summable.tsum_sub` | `Summable.tsum_sub` (unit 0566) |
| 131 | `positivity` fails on `(1 / Real.log 2) * (1/n^2 - 0)` | it does not know `0 < Real.log 2` and leaves the `- 0` | `sub_zero`, then `mul_nonneg (div_nonneg zero_le_one hl2.le) …` (unit 0566) |
| 132 | downstream `#print axioms` lists a theorem's caller by name as an axiom, `[propext, Classical.choice, J_add, Quot.sound]`, with no `sorryAx` | a lemma failed at the kernel (`(kernel) unknown constant …`), and its name enters the axiom list (row 19's cascade in another form) | fix the failing lemma upstream (unit 0567) |
| 133 | a generated ball lemma fails as `big ≤ ?m` at a later `norm_num` | its conclusion centre is `cx (-e) (-f)`, and a normalized literal does not unify with `-(-x)` | emit the centre in the lemma's own syntactic shape (unit 0568) |
| 134 | `rw … at h` inside a `by` argument closes the main goal by `rfl` and then reports `No goals` | the expected type still has metavariables, and the rewrite assigns them | pass the implicit arguments explicitly (unit 0568) |
| 135 | `rw [hreal]` with `hreal : Λ = ↑Λ.re` leaves `(↑Λ.re).re` | it also rewrites inside `Λ.re` on the other side | `try simp` after, or rewrite only at the occurrence wanted (unit 0568) |
| 136 | `push_cast` unfolds `set`-bound locals inside casts (`↑φ`, `φ := (t/2)*L`), and real logs become `Complex.log` | `push_cast` sees through the `set`, then `Complex.natCast_log` fires | `simp only [Complex.ofReal_mul]` (unit 0568) |
| 137 | `Complex.norm_exp_I_mul_ofReal_sub_one_le` is an unknown name | it is in namespace `Real`, though about complex numbers (row 2's family) | `Real.norm_exp_I_mul_ofReal_sub_one_le` (unit 0568) |
| 138 | generated sums with literal offsets, `Finset.Icc 1 (7 + 1)`, `((2 + 1 : ℕ) : ℂ)`, look as if they need normalizing | they unify by defeq with `Icc 1 8` and `((3:ℕ):ℂ)` under `exact` | chain `Finset.sum_Icc_succ_top` and `Finset.prod_range_succ` with the offsets as they are (unit 0568) |
| 139 | `field_simp; ring` fails on `(2−x)/(x−7/16) = 25/16·(x−7/16)⁻¹ − 1` with `hpos : x − 7/16 ≠ 0` in context | `field_simp` renormalizes the denominator to `-7 + x*16`, and the hypothesis no longer matches | `rw [eq_sub_iff_add_eq, div_add_one hpos, ← div_eq_mul_inv]; congr 1; ring` (unit 0569) |
| 140 | the fourth of four `rw [← Real.exp_add]` fails with did not find pattern | one `rw` rewrites every instance of the instantiated pattern, so two identical factors merged in one step | count the distinct instances; three rewrites here (unit 0569) |
| 141 | `failed to synthesize HMul (ℝ → Prop) ℂ`, then `unexpected token ')'` at `HasDerivAt F (a) * (b) x` | `(a)` parses as the derivative | parenthesize the whole derivative: `HasDerivAt F ((a) * (b)) x` (unit 0570) |
| 142 | `(deterministic) timeout at whnf` at a declaration using `HasSum.of_nat_of_neg_add_one h1 h2` | the summand `f` is left for unification | pass `(f := fun n : ℤ => …)` (unit 0570) |
| 143 | `Finset.Ico_succ_singleton` is an unknown name | not a lemma on this Mathlib | `Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty` (unit 0570) |
| 144 | rewriting `(w^3)⁻¹` to `(w⁻¹)^3` with `inv_pow` fails | `inv_pow` states `a⁻¹ ^ n = (a ^ n)⁻¹` | `← inv_pow` (unit 0570) |
| 145 | `norm_num at h` pushes `↑(a/2)` to `↑a/2`, and `h.trans` stops matching (the family of row 52) | the cast is normalized in `h` only | normalize both sides, or state the bound with the cast already pushed (unit 0570) |
| 146 | `rw [intervalIntegral.integral_comp_div]` finds no pattern | the integrand is the beta-redex `(fun y => …) (x / c)` under the binder (near rows 53 and 113) | `have hcv := integral_comp_div (f := …) hc; beta_reduce at hcv`, then `rw [hcv]` (unit 0571) |
| 147 | `positivity` fails on `u/2 ≠ 0` or `0 < u/(2π)` with `u > 0` only as a hypothesis | `positivity` does not use hypotheses, even ones in context | `div_pos (by linarith [hu.1]) (by positivity)`, `ne_of_gt (by linarith)` (unit 0571) |
| 148 | `unfold S` is ambiguous under `open Turing` | a root-level `S` from the imports clashes with `Turing.S` (row 48's family) | `unfold Turing.S` (unit 0571) |
| 149 | a hypothesis `hx` is silently lost after `filter_upwards … with x hx hxI` | the binder `hx` shadows an outer `hx : x₁ ≤ x₂` (row 119's family, at a `filter_upwards` binder) | name the binder fresh, `with y hy hyI` (unit 0573) |
| 150 | `rw [le_sub_iff_add_le]` finds no pattern in `g a ≤ F/h - X + c` | the top operation of the right side is `+`, `(F/h - X) + c` | state `g a + X - c ≤ F/h` as a `have` and close with `linarith` (unit 0573) |
| 151 | `Unknown constant integrableOn_Ici_iff_integrableOn_Ioi.mpr` on a name the § 2 grep found as a `theorem` | the theorem takes an explicit auto-param argument, `(hb : ‖f b‖ₑ ≠ ∞ := by finiteness)`, so the bare name is a function and not an `Iff`; dot notation on it is read as a constant name (row 78's family, at an auto-param) | apply it first: `(integrableOn_Ici_iff_integrableOn_Ioi (f := fun t : ℝ => …)).mpr h` (unit 0632) |
| 152 | `failed to synthesize instance Inter (ℝ → Prop)` at `Ici a ∩ Ioi b =ᵐ[volume] Ioi a`, and the proof that uses it reports `unsolved goals` with the fact as `sorry` | `=ᵐ[μ]` is `EventuallyEq` on functions, so the left side is elaborated at `ℝ → Prop` and `∩` has no instance there | ascribe the set: `(Ioi 1 ∩ Ici a : Set ℝ) =ᵐ[volume] Ioi a`, then `(Filter.EventuallyEq.refl _ _).inter Ioi_ae_eq_Ici.symm` (unit 0632) |
| 153 | `unsolved goals` at the `ring` after `congr_deriv` on a `const_cpow` derivative, one side printing `↑y ^ (-id) x` and the other `↑y ^ (-x)` | `(hasDerivAt_id x).neg` builds the Pi negation `-id`, and `.const_cpow` carries `(-id) x` unreduced, so `ring` reads it as an atom apart from `-x` (the family of rows 43, 82, 95) | state the inner derivative as a typed `have h1 : HasDerivAt (fun z : ℂ => -z) (-1) x := (hasDerivAt_id x).neg`, then `h1.const_cpow`, as `LandauTaylor.mellinLog_hasDerivAt` does (unit 0634) |
| 154 | `unexpected token 'L'; expected identifier` at `generalize … = L`, then `unsolved goals` at the enclosing `by` | under `open scoped LSeries.notation` the letter `L` is the L-series notation token (`L f s`), so it cannot be a local name; the parse error leaves the rest of the proof unread (row 76's family, at a scoped notation) | name the local `Ls` or another word; in a module that opens a scoped notation, read the notation's tokens before naming locals (unit 0635) |
| 155 | `rw [h] at hL` reports `Did not find an occurrence of the pattern (fun n => ↑(f n)) 1` while `hL` prints `↑(f 1)` | the hypothesis was stated as the beta-redex the lemma's statement shows (`f 1` with `f := fun n => …`), and the lemma's output in context is already beta-reduced; rows 35, 53, 113 are the converse, a redex in the target | state the rewrite in reduced form, `have h : (f 1 : ℂ) = 0` (unit 0635) |
| 156 | `don't know how to synthesize implicit argument s`, then `failed to infer have declaration type` and `unsolved goals` at the enclosing `by`, at `have hE := TablePhi.exp_Phi_of_integrable hX hθ hσc.le hint` | the lemma's next binders are an implicit `{s : ℂ}` and then an explicit hypothesis on it; a `have` with no type instantiates the implicit at once with a metavariable, and nothing assigns it; one root shows as three error lines | state the `have` with its binder, `have hE : ∀ {s : ℂ}, σc < s.re → Complex.exp (Phi C θ X s) = Z s := fun hs => exp_Phi_of_integrable hX hθ hσc.le hint hs`; the § 2 scratch pass checks names and misses this, so write a `have` the block hints as `:= lemma args` with its full type (unit 0642) |
| 157 | `unexpected token 'open'; expected 'lemma'` at the `open Classical in` line of a declaration | a doc comment sat before `open Classical in`; the doc comment must be followed by the declaration itself | write `open Classical in` first, then the doc comment, then `def` or `theorem`; a scratch pass without doc comments does not see this (unit 0683) |

## Bench and gate traps

| # | pattern | cause | fix |
|---|---|---|---|
| B1 | orient gate refuses a Bash command | working directory drifted into `.lake/packages/mathlib` | re-run `python3 ~/.claude/hooks/orient_gate.py --orient` bare |
| B2 | pre-commit: `results/ and analysis/**/results/ are frozen` | outputs written under a results tree | write to the unit's `run/`; the script's `--out` points there |
| B3 | `lab check`: `UNMATCHED 0324` in prose | a unit id away from the word `unit` | a values row `unit_x 0324`, or put `unit` beside it |
| B4 | `lab check`: `module_lines` mismatch | counted before the last edit | `wc -l` after the final edit |
| B5 | `REFS  X does not match lean/...::name` | a ref that is not `lean_stage3/File.lean::name`, or a primed name | refs are Lean statements only; primed names cannot be refs |
| B6 | quote gate refuses a blockquote | not verbatim | copy from the file or the transcript; never from memory |
| B7 | pre-commit refuses a unit that `python3 -m lab check` passed, with `DIGITS ... three files -> write 3 files` | the installed `lab` console script (`.venv/bin/lab`, what the pre-commit calls) refuses counts spelled in words; the module form only warns | write the digit beside a key: `` `files` 3 files ``; check with `lab check`, the installed one, before committing |
| B8 | pre-commit step 9 refuses a decision unit with `DEFS ... BUILD run/build.log missing` | the unit has a `loop_version` row, which marks it a Lean unit | in a non-Lean unit key the number `loop_ver`; `loop_version` is the Lean-unit marker |
| B9 | `check_lean_unit.py`: `DEFS values defs=N but grep -c ^def=0`, and `PIN <name> has no '#print axioms <name>' line` for every pinned theorem | a def written as `noncomputable def foo` rather than plain `def` inside a `noncomputable section`; the `#print axioms` line placed after `end <Namespace>` so it needs the qualified name `Namespace.foo`, which does not match the checker's `^#print axioms <bare name>$` regex | wrap defs in `noncomputable section … end` (bare `def`, matching `grep -c ^def`); put every `#guard_msgs`/`#print axioms <bare name>` pin before `end <Namespace>`, inside the namespace |
| B10 | zsh: `===== not found` and a `set -e` script dies at an `echo` | a word beginning with `=` is zsh equals-expansion (`=cmd` → path of `cmd`) | never start a word with `=` in a Bash tool command; use `---` as a separator |
| B11 | orient gate refuses a command as one that "may write into `.lake/packages`" | the command text mentions the library path (a `cd` into it, or even a doc edit quoting it) beside writes elsewhere; the gate reads the whole text | grep by full path from the repo root with no `cd`; when a doc edit must quote the path, build the string in a script file and run the file (LOOP.md v9 § 2) |
| B12 | `check_lean_unit.py`: `HEADER the header before the first import does not name the block 'b61'` on a header that writes `Block B6.1` | the `design` value is a heading slug, and the slug drops punctuation, so a dotted block id `B6.1` becomes `b61`; the header check looks for the slug, never for the id as the design writes it | write the slug in the header beside the id (`design slug target_transfer.md#b61`); for a dotted block, check the slug against the header before the first checker run (unit 0627) |
| B13 | the orient gate refuses a write mid-loop ("may write into <repo> before the tree was listed in this session") though `--orient` ran at the start and nothing moved into `.lake/packages` | the gate's crumb is keyed by the session id, and the orchestrator and every builder it spawns share one; the gate deletes the session's crumbs on every `SessionStart` (`forget()` in `orient_gate.py` is called there and nowhere else), so a compaction or resume of the orchestrator un-orients every builder at once | run `python3 ~/.claude/hooks/orient_gate.py --orient` bare, then resend the refused command unchanged; nothing ran, so nothing is half-done (unit 0637) |

## Names

Verified on v4.32.2 with Mathlib at the pin, 2026-09-06:
`HasDerivAt.pow`, `HasDerivAt.comp_ofReal`, `HasDerivAt.ofReal_comp`,
`integral_exp_mul_complex`, `Real.cos_pi_div_two`, `Real.sin_two_mul`,
`Nat.cast_add_one_ne_zero`, `Finset.prod_le_prod`, `Finset.prod_const`,
`Finset.card_range`, `norm_prod`, `Complex.ofReal_sinh`, `Real.sinh_eq`,
`Complex.tendsto_euler_sin_prod`, `Real.prod_one_add_le_exp_sum`,
`Complex.norm_log_one_add_sub_self_le`, `Complex.sin_mul_I`,
`Complex.norm_exp`, `Complex.ofReal_log`, `le_of_tendsto`, `ge_of_tendsto`,
`Filter.Tendsto.norm`, `Finset.prod_range_mul_prod_Ico`,
`Finset.prod_range_add_one_eq_factorial`, `Finset.sum_Ico_succ_top`,
`le_of_tendsto_of_tendsto`, `tendsto_one_div_add_atTop_nhds_zero_nat`,
`Filter.Tendsto.const_sub`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.sub_const`,
`Real.continuous_exp`, `Nat.le_induction`, `Finset.sum_le_sum`, `Finset.Ico_self`,
`Real.summable_one_div_nat_pow`, `summable_nat_add_iff`, `Summable.mul_left`,
`Summable.congr`, `Summable.tendsto_sum_tsum_nat`, `tendsto_sub_atTop_nat`,
`Finset.sum_Ico_eq_sum_range`, `Complex.exp_sum`, `Complex.exp_log`, `Complex.exp_re`,
`Complex.exp_im`, `Complex.norm_exp_sub_one_le`, `Filter.Tendsto.cexp`,
`Complex.continuous_ofReal`, `Complex.abs_re_le_norm`, `neg_le_of_abs_le`,
`pow_le_pow_left₀`, `norm_sum_le`, `Complex.mul_re`, `Complex.mul_im`,
`Nat.centralBinom_le_four_pow`, `Nat.four_pow_le_two_mul_add_one_mul_central_binom`,
`Nat.centralBinom_eq_two_mul_choose`, `Nat.choose_mul_factorial_mul_factorial`,
`Nat.factorial_le_pow`, `Real.pi_lt_d2`, `Real.pi_gt_three`,
`inv_le_comm₀`, `div_le_div_iff₀`, `div_le_iff₀`, `le_div_iff₀`,
`intervalIntegral.integral_mul_deriv_eq_deriv_mul`.

Added by unit 0349, same toolchain and pin: `geom_sum_Ico` (a `lemma`, so a
`theorem`-only grep misses it), `Complex.div_ofReal_re`,
`Complex.div_ofReal_im`, `Complex.ofReal_pow`, `Complex.abs_im_le_norm`,
`Complex.exp_nat_mul`, `Real.exp_nat_mul`, `Real.mul_le_sin`,
`Real.log_le_sub_one_of_pos`, `Real.log_div`, `Real.norm_eq_abs`,
`le_or_gt`, `lt_or_ge`, `Finset.sum_add_distrib`, `mul_div_assoc'`,
`div_mul_div_comm`, `norm_sub_le`, `norm_sub_rev`, `norm_pow`,
`norm_add_le`, `Complex.exp_im`, `Complex.sub_im`.

Added by unit 0341, same toolchain and pin: `Complex.sq_norm` (protected,
`‖z‖ ^ 2 = normSq z`), `Complex.normSq_apply`, `Complex.mul_re`,
`Complex.norm_mul` (protected), `Complex.norm_real`, `max_eq_left`,
`max_eq_right`, `mul_nonpos_of_nonpos_of_nonneg`, `Real.exp_le_exp`,
`Real.exp_add`, `Real.exp_pos`, `mul_le_mul_of_nonneg_left`,
`mul_le_mul_of_nonneg_right`, `pow_pos`, `Nat.cast_nonneg`.

Added by unit 0352, same toolchain and pin: `Complex.re_sum` (the `Finset` is
its first explicit argument), `Complex.exp_conj`, `Complex.conj_re`,
`Complex.conj_ofReal`, `Complex.conj_I`, `Complex.norm_div` (protected),
`Complex.norm_pow` (protected), `Complex.ofReal_neg`, `Real.log_le_log` (a
`lemma`, hypotheses `0 < x` then `x ≤ y`), `one_le_pow₀` (a `lemma`), `sq_abs`
(a `lemma`), `max_le`, `abs_pos`, `abs_of_neg`, `abs_of_nonneg`,
`div_nonpos_of_nonpos_of_nonneg`, `Nat.one_le_iff_ne_zero`, `map_ofNat`,
`map_add`, `map_pow`, `map_sub`, `map_mul`, `Nat.lt_of_lt_of_le`.

Added by unit 0362, same toolchain and pin: `Complex.re_le_norm`,
`Complex.re_ofReal_mul` (the real is the *first* factor: `(↑r * z).re = r * z.re`),
`Complex.add_re`, `Complex.add_im`, `norm_mul`, `norm_pow`, `norm_nonneg`,
`sq_nonneg`, `neg_le_neg`, `mul_pow`.

Added by unit 0357, same toolchain and pin: `Finset.card_le_card`,
`Finset.card_range`, `Finset.mem_range`, `Finset.not_subset`,
`Finset.card_biUnion_le`, `Finset.mem_biUnion` (a `lemma`, `@[simp]`),
`Finset.min'_mem`, `Finset.max'_mem`, `Finset.min'_le` (explicit `x` then
`x ∈ s`, the nonemptiness proof supplied as `⟨x, H2⟩` and matched to any
other by proof irrelevance), `Finset.le_max'`, `Finset.mem_Icc`,
`Nat.card_Icc` (a `lemma`, `@[simp]`), `Finset.card_pos` (a `lemma`),
`Finset.eq_empty_or_nonempty`, `pow_le_pow_right₀` (a `lemma`),
`Finset.sum_const`, `smul_eq_mul` (a `lemma`, `Algebra/Group/Action/Defs`),
`pow_add`, `Nat.sub_add_cancel`, `Nat.mul_le_mul_right` (the multiplier `k`
explicit and first: `Nat.mul_le_mul_right k h`), `pow_nonneg`, `mul_le_mul`.
`Real.rpow_le_rpow_of_nonpos` (a `lemma`: `0 < x → x ≤ y → z ≤ 0 → y ^ z ≤ x ^ z`;
there is no `rpow_le_rpow_of_exponent_nonpos`, unit 0409).
`HasDerivAt.const_rpow` wants the base named, `(a := (2 : ℝ))`, with
`hasDerivAt_id'`; its derivative reads `Real.log a * f' * a ^ f x`, the
factor `f'` in the middle (unit 0413).
