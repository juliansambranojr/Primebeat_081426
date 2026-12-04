# rs_correction.md — the Riemann–Siegel correction term, proved

Written 2026-12-04 on Julian's word ("Build the correction term proved in lean").
Read first after any compaction. Never re-derive what this file holds.

## 0. The target, frozen

`BandAssembly.StmtRSBound E` (BandAssembly.lean) with a new `E`:

    E t = ‖Γℝ(1/2 + it)‖ · K · (t/2π)^(−3/4)      for t ≥ T0
    E t = RSFinal.E t                                for t < T0  (the bound already proved, unit 0714)

so that `|Z(t) − zTrunc M t| ≤ K·(t/2π)^(−3/4)` in Hardy units, with the rounding term
`BandTrunc.roundTerm` kept inside `zTrunc`. The tree's `M = Mof t = ⌈a⌉ − 1`, `a = √(t/2π)`,
`p = a − M ∈ (0, 1]` (p = 1 at the top of a band; the route below holds there).

**The two points per band where `c0` is cut.** `BandTrunc.c0` divides by `cos(2πp)`; Lean makes it
`0` at `p = 1/4` and `p = 3/4`. The true limit there is `1/2` at both (l'Hôpital: numerator slope
`∓π`, denominator slope `∓2π`). So at those two heights per band `|Z − zTrunc| ≈ a^(−1/2)/2` and no
`K·t^(−3/4)` bound holds. The tree is not changed: `E` adds `‖Γℝ‖·a^(−1/2)·(1/2 + K·a^(−1))` exactly
where `cos(2π·roundP) = 0`. The run's points avoid those two heights.

**How small K must be (MEASURED, exploratory).** `rsc_checks/bandsK34.py` (copy under
`analysis/2026-12-03/scratchpad/rsc_checks/`): per band, the largest K for which the run of
`zTrunc` at points with `|zTrunc| > K·t^(−3/4)` still shows as many sign changes as zeta has
zeros. Bands 1–40: smallest 1.78 (band 1), then 2.48 (band 33), 2.67 (band 28), 4.6 (band 26);
most bands 10–60. Bands 10 and 11 miss one sign change even with no error at all on this grid
(an edge or grid effect, also seen with the true remainder; to be resolved with the band ends
as points). The true remainder after the rounding term is about 0.13·t^(−3/4) at most
(Gabcke's constant 0.127). So: the first-order bound (stage S4a) is built first; the K it gives is
measured against this table; the next-order stage (S4b) is built if that K misses bands.

## 1. The route (CHECKED numerically, `rsc_checks/check2.py`, `check3.py`)

Notation: `s = 1/2 + it`, `t > 0`, `N = M ≥ 1`, `a = √(t/2π)`, `p = a − N`, `e4 = e^{iπ/4}`.
`k(x) = x^{s−1} e^{−Nx} (1/(eˣ − 1) − 1/x)` (principal power).

**S2. The Mellin form, on the ray at angle π/4.** PROVED 2026-12-04, `RSCZeta.lean` (scratch), no sorry,
standard axioms: `mellin_identity` (for `0 < Re s`, `0 < Im s`; `fN N y = h(e4·y)`), from
`mellin_identity_gt1` (`Re s > 1`) by the identity theorem. For `Re s > 0`, `s ≠ 1`:

    Γ(s)·(ζ(s) − Σ_{n≤N} n^{−s} − N^{1−s}/(s−1)) = e^{iπs/4} ∫₀^∞ y^{s−1} h(e4·y) dy,
    h(x) = e^{−Nx}(1/(eˣ−1) − 1/x).

Proof: for `Re s > 1`, `h(x) = Σ_{n>N} e^{−nx} − e^{−Nx}/x` on `Re x > 0`; termwise Mathlib's
`∫₀^∞ y^{s−1} e^{−r y} dy = Γ(s) r^{−s}` for complex `r`, `Re r > 0`, at `r = n·e4` and the `y^{s−2}`
piece at `r = N·e4`; then the identity theorem on `{Re s > 0} \ {1}` (the right side is a Mellin
transform, holomorphic by `mellin_differentiableAt_of_isBigO_rpow`). No real-axis rotation needed.

**S3. The rectangle.** In `y` (with `x = e4·y`) the region between the ray, the segment from 0 to
`x_A = π(N+q)(−1+i)` and the line `L = {2πi(N+q) + r·e4 : r ≥ −√2·π(N+q)}` is the half-strip
`[0,∞) × [0, H]`, `H = √2·π(N+q)`, `q = 1/2`. Its poles: `x = 2πim`, `m = 1..N`, i.e. `y = √2·πm(1+i)`.
Residue of `k` at `2πim`: `(2πim)^{s−1}`. Result:

    ∫_ray k = ∫_[0,x_A] k + ∫_L k + 2πi Σ_{m≤N} (2πim)^{s−1},
    (1/Γ(s))·2πi·(2πim)^{s−1} = χ(s)(1 + e^{iπs})·m^{s−1}.

PROVED 2026-12-04, `RSCRect.lean` (scratch), no sorry, standard axioms: `ray_split` (for `N ≥ 1`,
`0 < Re s ≤ 1`, `Im s ≥ 0`): `mellin (fN N) s = ∫_{x>0} g(x + i·cH N) + i·∫_0^{cH N} g(iy) + 2πi·Σ_{m≤N} (wp m)^{s−1}/e4`,
`g = phi/psi` the integrand in `w`, `cH N = H`, `wp m = √2·πm(1+i)`. Built from `rect_stack` (rectangles
stacked, one pole each by `RSCLine.rect_one_pole`), `rect_eps0` (left side to `Re w = 0`, dominated
convergence), then the right side to infinity.

**So, exactly:**

    ζ(s) = Σ_{n≤N} n^{−s} + χ(s) Σ_{m≤N} m^{s−1}
           + N^{1−s}/(s−1) + χ(s)e^{iπs} Σ m^{s−1} + (1/Γ(s))(∫_[0,x_A] k + ∫_L k).

CHECKED at t = 100, 1000: residual 4e−13, 9e−11 (quadrature).

**S3b. The `−1/x` part cancels `N^{1−s}/(s−1)` exactly.** (Found 2026-12-04, by the S4a measurement
below.) PROVED 2026-12-04, `RSCCancel.lean` (scratch), no sorry, standard axioms: `zeta_split`
(`N ≥ 1`, `0 < Re s ≤ 1`, `0 < Im s`), from `top_ibp`, `top_q0`, `g_split`. On the top line `g = q0/psi − q0/(e4·w)` with `q0 w = w^{s−1}·e^{−N·e4·w}`. Since
`q0' = (s−1)·q0/w − N·e4·q0`, integration by parts along the top line gives
`∫ q0/(e4 w) = (−q0(iH) + N·e4·∫_top q0)/(e4(s−1))`, and Cauchy for `q0` (no poles; `|w|^{σ−1}` integrable
at 0) on the same half-strip gives `∫_top q0 = lap(s, N·e4) − i∫_0^H q0(iy) dy`, with
`lap(s, N·e4) = N^{−s}e^{−iπs/4}Γ(s)` (`RSCZeta.lap_n`). After the factor `e^{iπs/4}` the `lap` term is
`N^{1−s}Γ(s)/(s−1)`, which cancels S2's `N^{1−s}/(s−1)` exactly. What is left of the `−1/x` part is
`q0(iH)` and `∫_0^H q0(iy) dy`, both on the imaginary axis, of size `e^{−πt/4 + NH/√2}` after `1/Γ`.
CHECKED (`rsc_checks/cancel.py`): `|N^{1−s}/(s−1) − (1/Γ)∫_L x^{s−2}e^{−Nx}dx|` is 6e−9 at band 1,
p = 0.95 and below 1e−15 from band 5 on. So S4 bounds only the Bose part `q0/psi` against the lead.

**S4a measured (exploratory, `rsc_checks/s4a_best.py`).** The best a first-order bound by absolute
values can give, in Hardy units times `a^{3/2}`: `∫|exact − lead|` along the top line is at most 0.374
(p = 0.05 and 0.95; 0.04 at p = 1/2), the lead's tail below `r = −H` at most 0.035 (band 1),
bands 1–33 alike. Without S3b the `−1/x` part alone costs 3.4 at p = 0.95. `N^{1−s}/(s−1)` is
`≈ 0.16·a^{−3/2}`, not 0.63 as written in §1 S4a below. So a proved S4a constant has room up to the
measured margin 1.78.

**S1. The Mordell closed form.** PROVED 2026-12-04, `RSCMordell.lean` (scratch), no sorry, standard
axioms: `G_closed` (`G p p h · cos(2πp) = 2π·cos(2π(p²−p−1/16))·e^{−iπ(p²+5/8)}`) and `G_eq_c0`
(`G p p h = 2π·c0(p)·e^{−iπ(p²+5/8)}` where `cos(2πp) ≠ 0`), for every height `h` with
`0 < √2h + 2πp < 2π`; `G p α h = ∫ Fm p α (x + h·i) dx`, `Fm p α w = e4·num α (e4 w)/den p (e4 w)`.
Built from `gauss_line`, `G_rel_i`, `G_shift`, `G_strip` (rectangle with one pole via
`RSCLine.rect_one_pole`, sides to infinity).
For `0 < p ≤ 1` and any line `ℓ` at angle π/4 crossing the
imaginary axis strictly between the poles `−2πip` and `2πi(1−p)`:

    G(p) = ∫_ℓ e^{pu + iu²/(4π)} / (e^{2πip}eᵘ − 1) du = 2π · c0(p) · e^{−iπ(p² + 5/8)},
    c0(p) = cos(2π(p² − p − 1/16)) / cos(2πp)      (the tree's BandTrunc.c0).

CHECKED: |G/c0| = 2π and arg(G/c0)/π = −(p² + 5/8) to 10 digits at p = 0.1, 0.3, 0.45, 0.6, 0.9.
Proof (algebraic, two relations):
(i) `e^{2πip}·G(p, α+1) − G(p, α) = F(α)`, `G(p,α)` the same integral with `e^{αu}`; `F(α)` the
Gaussian `∫_ℓ e^{αu + iu²/(4π)} du` (Mathlib `integral_cexp_quadratic` after `u = u₀ + r·e4`).
(ii) shift `ℓ → ℓ + 2πi` across the pole `u₀ = 2πi(1−p)`: `integrand(u + 2πi) = −e^{2πip} e^{−u}·integrand(u)`,
so `G(p,p) + e^{2πip}G(p,p−1) = 2πi·e^{p u₀ + i u₀²/(4π)}` (sign to be fixed in Lean).
Eliminating `G(p,p−1)`: `G(p,p)(1 + e^{4πip}) = 2πi·Res + e^{2πip}F(p−1)`, and
`1 + e^{4πip} = 2e^{2πip}cos(2πp)` gives the `cos(2πp)` denominator.
Lean: the shift is a rectangle in the rotated coordinate `u = e4·w` with one pole; the ends vanish
by the Gaussian.

**S4. The line integral against the saddle.** On `L`, `x = 2πia + u`. Exactly:

    x^{s−1}e^{−Nx} = (2πia)^{s−1} e^{−2πiaN} · e^{pu + iu²/(4π)} · e^{g(u)},
    g(u) = (i/(4πa))u − u²/(16π²a²) + (s−1)·ρ₃(u/(2πia)),   ρ₃(z) = log(1+z) − z + z²/2,
    1/(eˣ − 1) = 1/(e^{2πip}eᵘ − 1).

Branch: on `L` (from `x_A` on), `Im x ≥ π(N+q) > 0`, so `Log x = Log(2πia) + Log(x/(2πia))`.
The lead is `(2πia)^{s−1}e^{−2πiaN}·G(p)/Γ(s)`; CHECKED: its real part after the phase equals
`roundTerm` to 3e−7·t^(−3/4) at t = 100 (S5's error).

S4a, first order. Error pieces, each bounded by `const · a^(−3/2)` in Hardy units:
- `|e^g − 1| ≤ |g|·max(1, e^{Re g})`, `|g| ≤ P(|u|)/a`;
- the envelope: with `v = r/√2`, `A = 2π(N+q)`, the real exponent along `L` is
  `t·arctan(v/(A+v)) − N v − (1/4)·log(((A+v)² + v²)/(2πa)²)`; `tv/(A+v) = tv/A − tv²/(A(A+v))`;
  for `v < 0` the arctan excess is at most `t|v|³/(3(A+v)³) ≤ (2/3)·tv²/(A(A+v))`; so the exponent is
  at most `v(t/A − N) − (1/3)·t v²/(A(A+v)) + (1/2)log 2`, with `t/A − N = (N(2p−q) + p²)/(N+q)`;
- `|1/(eˣ − 1)| ≤ 1/0.649` on `L` with `q = 1/2` (`|1 + e^w| ≥ 0.649` on the 45° line through 0);
- the `−x^{s−2}e^{−Nx}` part: one more factor `1/|x| ≤ 1/(π(N+q))`;
- `N^{1−s}/(s−1)`: `≤ √N/t`, about `0.63·(t/2π)^(−3/4)` — alone a quarter of the smallest
  measured margin; it cancels against the first Taylor term (seen: each ~0.6, sum ~0.1);
- `χ e^{iπs} Σ`: `≤ e^{−πt}·N^{1/2}·N`;
- the segment `[0, x_A]`: `≤ e^{−πt/4 + πa(a+1)}·poly`, with `|Γ(1/2+it)|² = π/cosh(πt)` exact.

S4b, next order (if S4a's K misses bands): keep `(i/(4πa))u − u²/(16π²a²) + (s−1)(u/(2πia))³/3`
exactly; `uᵏe^{pu}` is `∂ₚᵏ e^{pu}`, so these integrals are derivatives of the Mordell
integral in `p` (closed forms from S1 differentiated); the `N^{1−s}/(s−1)` term joins them.

**S4, frozen 2026-12-04 (supersedes the S4a bullets above where they differ).** Write `r = x − H` on the
top line (`r ≥ −H`), `u = e4·r + iπ(1−2p)`, `z = u/(2πia)`, `P = (2πia)^{s−1}e^{−2πiaN}`, `h = π(1−2p)/√2`.
1. Exact (S4.1): `q0 w/psi w = e4^{−(s−1)}·P·e^{Φ(u)}·num p u/den p u`, `Φ(u) = (s−1)log(1+z) − a·u − iu²/(4π)`.
   Branches: `log w = log X − iπ/4` (`X = e4·w`, arg w ∈ (0, π/2]) and `log X = log(2πia) + log(1+z)`
   (`Re(1+z) = Im X/(2πa) > 0`). `psi w = den p u` since `e^{2πiN} = 1`. The full line in `u` is
   `RSCMordell.G p p h` (`√2h + 2πp = π`), so the lead is `Λ = P·G p p h = P·2π·c0(p)·e^{−iπ(p²+5/8)}`.
2. Taylor (S4.2), for `‖z‖ < 1`: `Φ = −½log(1+z) + it(log(1+z) − z + z²/2)` (uses `t = 2πa²`), so by
   `Complex.norm_log_sub_logTaylor_le`, `‖Φ‖ ≤ ‖z‖/(2(1−‖z‖)) + t‖z‖³/(3(1−‖z‖)) =: γ`;
   `‖e^Φ − 1‖ ≤ γe^γ` (`Complex.norm_exp_sub_sum_le_norm_mul_exp`, n = 1). Use the exact `‖u‖`:
   with `|r| + π|1−2p|` in its place the constant is 3.5–7.5 (`rsc_checks/s4a_recipe.py`).
3. Envelope (S4.3), exact: `‖num p u‖ = e^{r(4p−1)/(2√2) − r²/(4π)}`, `den p u = −(1 + e^{e4·r})`.
4. Far side (S4.4), `|r| > R0 = πa/2`: exact and lead bounded apart. `‖q0/psi‖/‖e4^{−(s−1)}P‖ =
   e^{t·arctan(r/(2H+r)) − Nr/√2}·(2πa/‖X‖)^{1/2}/‖den‖` (needs `‖w^{s−1}‖ = ‖w‖^{σ−1}e^{−t·arg w}` exactly;
   `RSCRect.norm_cpow_le_im` drops the arg factor and is too weak here); `arctan y ≤ y` (y ≥ 0),
   `arctan y ≤ y − y³/3` (y ≤ 0). Below `r = −H`: the lead only.
5. Measured constant of this recipe (`rsc_checks/s4a_variants.py`, mode `uexact`), Hardy units times
   `a^{3/2}`: bands 1–2 up to 2.65; band 5 0.89; band 13 0.67; band 28 0.62; band 80 0.60 (max over p,
   at p → 0 or 1; 0.1 at p = 1/2). So `T0` at band 5 with `K = 1` (or a K(p) by p) clears the measured
   margins from band 5 on (smallest there 2.48, band 33). Bands below 5 keep `RSFinal.E`.
6. What the Lean statement of S4 is: `‖e^{iπs/4}·∫_top q0/psi − Λ‖ ≤ ‖P‖·B(a,p)` with `B` explicit;
   S6 turns `B` into the number `K` (Gaussian moments `∫|r|^k e^{br − r²/4π}`, bounded in closed form).

**S4, revised 2026-12-04 (supersedes point 5 above).**
- Units. Point 5's constants are in units of `a^{−3/2} = (t/2π)^{−3/4}`. The band margins
  (`run2/bandsK34.py`) are in units of `t^{−3/4}`. One unit of the first is 3.96 units of the second
  (`rsc_checks/units.py`: true error band 33 = 0.119 in `t^{−3/4}`, 0.030 in `a^{−3/2}`). So point 5's
  "K = 1 clears from band 5" was wrong: band 33 allows 0.625 and band 28 allows 0.675 in `a^{−3/2}` units.
- Measured, `a^{−3/2}` units, band 33, max over p (at p → 0 or 1): absolute value inside the integral,
  exact integrand 0.46; with the Taylor bound on `Φ` 0.66 (`rsc_checks/loss.py`); with the elementary
  closed chain 1.19 (`rsc_checks/closed4.py`). One constant fails at bands 28 and 33.
- E by position in the band (`E = K(M, p)·a^{−3/2}`, `rsc_checks/kc.py`, `bandcheck.py`): bands 5–40 pass
  with the closed chain except band 10. Band 10's first zero is 0.0074 above `bandLo 10`; there
  `|Z| ≤ 0.016` and the chain gives `E ≈ 0.057` (p ≈ 0). Band 11 passes with midpoints between zeros.
- Wall: the absolute value inside the integral loses a factor near 10 at p → 0 (0.50 against a true 0.03),
  because the leading part of `e^Φ − 1` cancels across the saddle.
- Route around it, second order: `e^Φ − 1 = Φ1 + R2`, `Φ1 = −z/2 + itz³/3`. `∫Φ1·nd` is exact:
  `= κ(p)/a` with `κ` from the moments `M_k = ∫ e4·u^k·nd dx`, `M_0 = G = 2πc0(p)e^{−iπ(p²+5/8)}` and
  `M_k' = 2M_{k+1} − 2πip·M_k − 2πik·M_{k−1}` (∂ₚ under the integral, then parts on `(den+1)/den²`;
  checked to 8 digits, `rsc_checks/moments.py`). `R2` keeps the absolute value inside.
  Measured (`second.py`, `second2.py`): band 10 at p ≈ 0, `|κ|/a + R2` = 0.058 exact, 0.116 with the
  pointwise Taylor bounds; needed below 0.47. Band 5 max 0.42; band 33 max 0.05.
- Proved so far in `RSCSaddle.lean`: `top_lead`, `norm_Phi_le`, `norm_exp_sub_one_le_of`, `norm_nd`
  (exact `‖nd‖`), `norm_one_add_exp_e4'` (`‖den‖ ≥ (1 − e^{−π/2})e^{max(0,r)/√2}`), `fF_tangent`
  (far exponent concave on `r ≥ −H`).

**S5. The phase.** `e^{iθ}/Γ(s) = 2cos(πs/2)(2π)^{−s}e^{−iθ}` (from `e^{−2iθ} = χ(s)`, the tree's
`ratio_line`, and `Γ(s)χ(s) = (2π)^s/(2cos(πs/2))`). With `θ(t) = (t/2)log(t/2π) − t/2 − π/8 + ε`,
`|ε| ≤ c/t` (the tree's Stirling: `BandTop.cos_phaseTheta_sub`, `im_stirMain3`, `abs_sig3_le`),
the total phase of the lead is `−π(N² + 1) + ε'`, i.e. `(−1)^{N+1}`, and its modulus is
`a^{−1/2}(1 + e^{−2πt})^{1/2}`. So `Re(e^{iθ}·lead) = roundTerm·(1 + O(1/t))`. Needs `|c0| ≤ 2`
(elementary: `|cos(2πp)| ≥ 4|p − 1/4|` near 1/4, numerator vanishes there; same at 3/4).

**S6. Assembly.** `E` piecewise as in §0; `StmtRSBound E` by cases on `t ≥ T0`.

## 2. Build order and files

Scratch files under `analysis/2026-12-03/scratchpad/`, one per stage, each built green before
the next: `RSCMordell.lean` (S1), `RSCZeta.lean` (S2), `RSCRect.lean` (S3, PROVED), `RSCSaddle.lean`
(S4a), `RSCPhase.lean` (S5), `RSCFinal.lean` (S6). Shared line-integral helpers in `RSCLine.lean`.

## 3. What this does not do

It bounds the error of the band truncation. `StmtBandRun E M` for every `M` stays open: for all
`M` it is as strong as RH with simple zeros (`BandConverse.bandMargin_iff`). This bound makes
the per-band check possible at heights where the measured margin exceeds `K`.

## 4. Built, 2026-12-04

All green in `analysis/2026-12-03/scratchpad/`, standard axioms, no sorry. Uncommitted.

- `RSCSecond.lean`: `C1_eq` gives the second-order term exactly,
  `∫Φ1·e4·nd = −V₁/(2·2πia) + it·V₃/(3·(2πia)³)`. `top_second_le` bounds the top line past
  second order by `‖P‖·(∫_{x>0}‖e^Φ − 1 − Φ1‖‖nd‖ + ∫_{x≤0}‖1 + Φ1‖‖nd‖)`.
- `RSCFinal2.lean`: `residue_line` turns the residues into `e^{−iθ}(1 + e^{iπs})·Σ_{m≤N} m^{s−1}`.
  `band_le` bounds `|Re(e^{iθ}W) − roundTerm N t|` by `Bnew N t` for `N ≥ 1`, `t ≥ 1`,
  `cos 2πp ≠ 0`. `E t` is `min(RSFinal.E t, ‖Γℝ‖·Bnew)` where those hold, else `RSFinal.E t`.
  `rsBound : BandAssembly.StmtRSBound E`.
- `Bnew` = `|roundTerm|(1/t + e^{−πt})` + `(‖P‖(‖C1‖ + I2) + e^{−πt/4}(left side + boundary))/‖Γ(s)‖`
  + `e^{−πt}‖Σ_{k≤N} k^{s−1}‖`. Its integrals are explicit; their closed forms are not built.
- The left side and the boundary grow like `e^{πN(N+1/2)}` against `e^{π²(N+p)²/2}` from `Γ(s)`,
  so they are small for large `N` and large at `N = 1`. The `min` keeps the old bound there.
- Not done: the value of this `E` at the chosen points of each band. That is `StmtBandRun E M`.
