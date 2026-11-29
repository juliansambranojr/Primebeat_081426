# target_transfer.md — proving `Stage3.Target` on our path

Written 2026-11-28 in the loop Julian started ("run the loop until we are done"). The
goal: a Lean proof that ends at RH, from Chebyshev's bound and our table, using parts
of the RH proof (`riemann-hypothesis-src` at 7c4ccbd) where they fit our path. Every
name below was opened this session. Each line is PROVED (a Lean theorem, standard
axioms), READING (what the source says, nothing proved here), or OPEN.

## Piece A — the criterion. PROVED, before this loop.

- `LandauCriterion.stmtLandauWindow` (`Stage3/LandauCriterion.lean:202`, unit 0399,
  2026-11-22): if `G y ≤ C·y^θ` on windows `[Y, Y^(1+δ)]` for arbitrarily large `Y`,
  then `ζ` has no zero with real part above `θ`. Upper side only.
- `Stage3.rh_of_target` (`Stage3/Target.lean:27`): `Target → RiemannHypothesis`,
  `Target` being that window bound at every `θ ∈ (1/2, 1)`. Axioms
  `propext, Classical.choice, Quot.sound`.
- `G y = rampSum y − y log y + (1 + γ) y`, `rampSum y = Σ_{n ≤ y} Λ(n)(y/n − 1)`
  (`Stage3/LandauWindow.lean`).

Nothing is left to build for A. The open piece is `Target`.

## Piece B — `Target` itself. OPEN.

**B1. The RH proof's bound has `Target`'s shape.** READING.
`primeRemainder d q y = Σ_{n ≤ y} λ(n)(1/n − 1/y) − log y / φ(q) − c_q`
(`src/New/Reduction/Zeros/PrimeError.lean:74`). Times `y`, the sum is a ramp sum:
`y · Σ λ(n)(1/n − 1/y) = Σ λ(n)(y/n − 1)`. So `y · primeRemainder` is `G` with the
weights `λ` in place of `Λ`, up to the constant term. Its criterion
(`LFunction_ne_zero_of_primeRemainder_le`, `Zeros/Criterion.lean:41`) takes
`primeRemainder ≤ A·x^(β−1)`, which times `x` is `A·x^β`: `Target`'s form. Both
criteria are one-sided and rest on Landau's lemma, because the weights are `≥ 0`.

**B2. The weights differ.** READING. The RH proof's weights are
`λ(n) = Λ(n)(1 − (n/d))` on `n ≡ 1 mod q₀`, zero elsewhere, with `d` a prime,
`d ≡ q₀/2 − 1 mod q₀`, `18480 ∣ q₀` (`OneSidedBound.lean:213`). Our table's weights
are `Λ` itself on every `n`. The factor `1 − (n/d)` keeps the primes that do not split
in `K = ℚ(√−d)`; the main inequality is built from that field's places
(`MainInequality.lean`, "a set of places of the CM field `D.E`").

**B3. Where the power saving comes from: a transfer between scales.** READING.
`Data.primeRemainder_le` (`OneSidedBound.lean:45`):

    R_{q₀}(x) ≤ φ(q₀) log⁶ b / m + |R_{q₀}(x₁)| + log b · |R₁(x₁)|

with `(log b)^100 ≤ x`, `x^(10⁶) ≤ x₁`, `x₁^(10⁶) ≤ b`, `m ∈ [√x, 2√x]`. The
remainder at the small scale `x` is bounded by the remainder at a far larger scale
`x₁`, plus a term of size `x^(−1/2)` from `m ≈ √x`. At the large scale only the prime
number theorem with a log saving is needed: `|R_q(y)| ≤ (log y)^(−B)` for every `B`
(`eventually_abs_primeRemainder_le`, `Zeros/PrimeNumberTheorem.lean:211`). Since
`log x₁ ≥ 10⁶ log x`, a log saving at `x₁` is a power saving at `x`.

**B4. Where Chebyshev sits.** READING, with the lemma PROVED there.
`abs_countError_le` (`Zeros/PrimeNumberTheorem.lean:58`): the count error is at most
`13 t`, "by Chebyshev's bound", through `sum_Icc_vonMangoldt_le_six_mul` (`:44`). That
crude bound feeds the prime number theorem at the large scale, and the step from whole
`x` to real `x` (`primeRemainder_sub_primeRemainder_floor_le`, `OneSidedBound.lean:173`,
the `26 / y` in `:213`'s proof).

**B5. In the table's own terms.** READING. With `x = 2^r`: the transfer bounds the
residual on row `r` from above by the residual on a row at least `10⁶ r` (`x₁`), plus
a term of size `2^(−r/2)` (`m ≈ 2^(r/2)`, the square-root size of `CellsSqrt`'s
`cellSize`). Upper side only. Chebyshev's ceiling on every regime is the crude input
at the high row.

**B6. The open step.** OPEN. A transfer of B3's shape for the weights `Λ` on the
dyadic rows: row `r`'s one-sided residual bounded by a residual at a much higher row
plus `O(2^(−r/2+ε r))`. With it, B3–B5 give `Target` at every `θ > 1/2`, and A gives
RH. The routes the tree holds:

| route | what it needs | status |
|---|---|---|
| the RH proof's transfer as is | weights `λ`, not `Λ` | does not apply to `Λ` |
| `Λ = Λ(1 − (n/d)) + Λ·(n/d)` | a bound on the `(n/d)`-twisted sum, i.e. `L(s, (·/d))` | the same problem for another `L` |
| `grh` gives `ζ`, then `WindowsOfRH.windows_of_rh` | the RH proof's RH | runs from RH; Julian ruled it out |
| a transfer native to the table | Julian's how | OPEN, nothing in the tree |

The last row is the build: what in the table carries a row's residual from a far
higher row.

Outcome of B6.1 (unit 0627): `StmtTransfer` with `StmtGLogSaving` gives RH. The leaf is
stated on `G` at every real `x`, not on the table's rows; it is progress only if it is
proved without RH, as the RH proof proves its own for its weights. The table-side route
is `table_side.md` (B7), because a one-sided bound on the table's π does not carry to `G`.

Outcome of B6.2 (units 0628, 0631, 0641): `StmtGLogSaving` is PROVED from PNT+'s `MediumPNT`
(`GLogSaving.gLogSaving`), and `GLogSaving.rh_of_transfer_only : StmtTransfer → RiemannHypothesis`.
`StmtTransfer` is the one open statement of this route.

## Blocks

The statement, copied from `Stage3/Target.lean` and restated nowhere else:

    def Target : Prop :=
      ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → ∃ δ C : ℝ, 0 < δ ∧ LandauWindow.WindowBound θ δ C

### B6.1 The transfer and a log saving give the target — PROVED (unit 0627: `TargetTransfer.windowBound_of_transfer`, `target_of_transfer`, `rh_of_transfer`; `θ < 1` is not used by the proof)

    Objects.   `LandauWindow.G` (the tree's own, `Stage3/LandauWindow.lean`); the
               leaf `StmtTransfer` is B3's inequality with `G(x)/x` for `R(x)`;
               the leaf `StmtGLogSaving` is B3's large-scale input for `G`.
               `Stage3.rh_of_target` connects `Target` to `RiemannHypothesis`.
    Sizes.     At `x`, with `ε = θ − 1/2` and `B = 1/c`: the transfer's second term
               is `x^(1+ε) · |G x₁|/x₁ ≤ x^(1+ε) · (log x₁)^(−B) ≤ x^(1+ε) · (x^c)^(−1/c)
               = x^ε ≤ x^θ`. Lost-factor check: the factor `x^(1+ε)` is beaten by
               `(log x₁)^(−B)` with `B` free; none lost.
               By hand, θ = 3/4, c = 1/10, B = 10, x = 10⁴: x^c = 10^0.4 = 2.512,
               2.512^(−10) = 10^(−4) = 1/x; x^(5/4) · 10^(−4) = 10 ≤ 1000 = x^θ.
    Regime.    T1: 1/2 < θ.  T2: θ < 1.  T3: 0 < c.  T4: x₀ ≤ x.  T5: x^c ≤ log x₁.
               T6: 1 ≤ x₁.  L1: y₀ ≤ y.
    Defs.      StmtTransfer : Prop :=
                 ∀ ε : ℝ, 0 < ε → ∃ K c x₀ : ℝ, 0 < c ∧ ∀ x : ℝ, x₀ ≤ x →
                   ∃ x₁ : ℝ, 1 ≤ x₁ ∧ x ^ c ≤ Real.log x₁ ∧
                     LandauWindow.G x ≤ K * x ^ ((1 : ℝ) / 2 + ε)
                       + x ^ (1 + ε) * (|LandauWindow.G x₁| / x₁)
               StmtGLogSaving : Prop :=
                 ∀ B : ℝ, 0 < B → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
                   |LandauWindow.G y| ≤ y / Real.log y ^ B
    Theorems.  windowBound_of_transfer — T1, T2, StmtTransfer, StmtGLogSaving —
                 ∃ C : ℝ, LandauWindow.WindowBound θ 1 C
               target_of_transfer — StmtTransfer, StmtGLogSaving — Stage3.Target
               rh_of_transfer — StmtTransfer, StmtGLogSaving — RiemannHypothesis
    Proof.     windowBound: ε := θ − 1/2 (T1 gives 0 < ε); take K c x₀ from the
               transfer, B := 1/c (T3), y₀ from the log saving at B. Threshold
               X := max (max x₀ 1) ((max (log (max y₀ 2)) 1) ^ (1/c)). For x ≥ X:
               x^c ≥ max (log (max y₀ 2)) 1 (Real.rpow_le_rpow, Real.rpow_inv_rpow
               with 1/c = c⁻¹), so log x₁ ≥ log (max y₀ 2) and x₁ ≥ y₀
               (Real.le_log_iff_exp_le, Real.exp_log), and log x₁ ≥ 1 > 0. Then
               |G x₁|/x₁ ≤ (log x₁)^(−B) (div by x₁ > 0, Real.rpow_neg) ≤ (x^c)^(−B)
               (Real.rpow_le_rpow on the inverse, base 1 ≤ x^c) = x^(−1)
               (Real.rpow_mul, c·(1/c) = 1). So the second term ≤ x^(1+ε)·x^(−1)
               = x^ε (Real.rpow_add, x > 0) ≤ x^θ (Real.rpow_le_rpow_of_exponent_le,
               1 ≤ x, ε ≤ θ). First term: K·x^θ ≤ |K|·x^θ. So G x ≤ (|K|+1)·x^θ.
               WindowBound θ 1 (|K|+1): for Y₀, Y := max Y₀ X; every y ∈ [Y, Y^2]
               has y ≥ X. target: δ := 1, `zero_lt_one`. rh: Stage3.rh_of_target.
    Composes.  def LandauWindow.WindowBound (θ δ C : ℝ) : Prop :=
                 ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧ ∀ y ∈ Set.Icc Y (Y ^ (1 + δ)),
                   G y ≤ C * y ^ θ
               theorem Stage3.rh_of_target (h : Target) : RiemannHypothesis
               Real.rpow_le_rpow (h : 0 ≤ x) (h₁ : x ≤ y) (h₂ : 0 ≤ z) : x ^ z ≤ y ^ z
               Real.rpow_le_rpow_of_exponent_le (hx : 1 ≤ x) (hyz : y ≤ z) : x ^ y ≤ x ^ z
               Real.rpow_neg {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : x ^ (-y) = (x ^ y)⁻¹
               Real.rpow_mul {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) : x ^ (y * z) = (x ^ y) ^ z
               Real.rpow_add (hx : 0 < x) (y z : ℝ) : x ^ (y + z) = x ^ y * x ^ z
               Real.rpow_inv_rpow (hx : 0 ≤ x) (hy : y ≠ 0) : (x ^ y⁻¹) ^ y = x
               Real.le_log_iff_exp_le (hy : 0 < y) : x ≤ log y ↔ exp x ≤ y
               Real.exp_log (hx : 0 < x) : exp (log x) = x
    Module.    `Stage3/TargetTransfer.lean`, namespace `TargetTransfer`; import
               `Stage3.Target`. Pinned: windowBound_of_transfer, target_of_transfer,
               rh_of_transfer.
    Open.      none. Next block: B6.2, `StmtGLogSaving` from PNT+ `MediumPNT`.
