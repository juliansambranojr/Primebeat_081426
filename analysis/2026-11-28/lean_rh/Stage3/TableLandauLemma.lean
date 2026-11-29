/-
TableLandauLemma — Landau's lemma for a nonnegative H.
Block B7.2.9 of `lean_stage3/design/table_side.md`, design slug
`table_side.md#b729`. 2026-11-28.

If `H ≥ 0`, its Mellin integral converges right of `σc`, and the transform continues
holomorphically to a disc around `σc`, then the integral converges somewhat left of `σc`.
Generic in `H`; it uses B7.2.8 (`TableMellinHolo`) only.

  moment_integrable     P1 hX : 1 ≤ X,
                        P2 hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Ioi X)),
                        P3 hH : ∀ y ∈ Ioi X, 0 ≤ H y,
                        hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Ioi X), (n), hσ : σ₀ < σ
                          ⊢ IntegrableOn (fun y => H y * Real.log y ^ n * y ^ (-σ - 1)) (Ioi X)
  iteratedDeriv_eq_Mk   P1, P2, P4 hint : ∀ σ, σc < σ → IntegrableOn (fun y => H y * y ^ (-σ - 1)) (Ioi X),
                        P7 hFM : ∀ s ∈ ball σc r, σc < s.re → F s = Mk H X 0 s,
                        (n), hs : s ∈ ball σc r, hre : σc < s.re
                          ⊢ iteratedDeriv n F s = Mk H X n s
                          (the block lists P6 here too; the proof never uses it, so it is
                          dropped, TRAPS row 20: the eventual equality with `Mk H X n` is all
                          the induction needs)
  exp_series_pointwise  (H), hy : 0 < y, (t σ)
                          ⊢ HasSum (fun n => H y · y^(−σ−1) · (t log y)^n / n!) (H y · y^(−(σ−t)−1))
  landau_extend         P1 … P7 (P5 hr : 0 < r)
                          ⊢ ∃ σ < σc, IntegrableOn (fun y => H y * y ^ (-σ - 1)) (Ioi X)

The regime is P1–P7 as on the block's Regime line. Sizes: σ₁ := σc + r/4 is the Taylor
centre, t := r/2, z := σ₁ − t = σc − r/4. `ball σ₁ (3r/4) ⊆ ball σc r` since
`3r/4 + r/4 ≤ r`, and `|z − σ₁| = r/2 < 3r/4`. The Taylor terms at z are
`(n!)⁻¹ (−t)^n Mk n σ₁ = t^n/n! · I n ≥ 0` with `I n` the real n-th log moment at σ₁, so the
Taylor sum is a sum of nonnegative reals; it equals, term by term, the integral of
`H y · y^(−σ₁−1) · (t log y)^n / n!`, whose sum over n is `H y · y^(−z−1)`. No bound on
`I n` is used, so no factor is lost.

What the next slice needs: B7.2.11 reads `landau_extend` with `H = TableHMellin.H C θ`
and `F` the continuation of B7.2.7's `M` across `σc` (B7.2.10's Φ and a logarithm of Z).

Pinned: moment_integrable, iteratedDeriv_eq_Mk, landau_extend.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.TableMellinHolo

namespace TableLandauLemma

open MeasureTheory Set Filter Topology

noncomputable section

/-- For `σ₀ < σ` and `H ≥ 0` on `(X, ∞)`, `X ≥ 1`, the real `n`-th log moment
`H y · (log y)^n · y^(−σ−1)` is integrable on `(X, ∞)`. -/
theorem moment_integrable {H : ℝ → ℝ} {X σ₀ : ℝ} (hX : 1 ≤ X)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
    (hH : ∀ y ∈ Set.Ioi X, 0 ≤ H y)
    (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Set.Ioi X))
    (n : ℕ) {σ : ℝ} (hσ : σ₀ < σ) :
    IntegrableOn (fun y : ℝ => H y * Real.log y ^ n * y ^ (-σ - 1)) (Set.Ioi X) := by
  have h := (TableMellinHolo.Mk_integrable hX hm hint n (s := (σ : ℂ))
    (by simpa using hσ)).norm
  refine IntegrableOn.congr_fun h (fun y hy => ?_) measurableSet_Ioi
  have hy0 : (0 : ℝ) < y := by linarith [mem_Ioi.mp hy]
  have hy1 : (1 : ℝ) ≤ y := by linarith [mem_Ioi.mp hy]
  have hre : (-(σ : ℂ) - 1).re = -σ - 1 := by simp
  rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hH y hy),
    abs_of_nonneg (Real.log_nonneg hy1), Complex.norm_cpow_eq_rpow_re_of_pos hy0, hre]

/-- On `ball σc r ∩ {re > σc}`, where `F` agrees with `Mk H X 0`, the `n`-th derivative of `F`
is `Mk H X n`. -/
theorem iteratedDeriv_eq_Mk {H : ℝ → ℝ} {X σc r : ℝ} {F : ℂ → ℂ} (hX : 1 ≤ X)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
    (hint : ∀ σ : ℝ, σc < σ → IntegrableOn (fun y => H y * y ^ (-σ - 1)) (Set.Ioi X))
    (hFM : ∀ s ∈ Metric.ball (σc : ℂ) r, σc < s.re → F s = TableMellinHolo.Mk H X 0 s)
    (n : ℕ) {s : ℂ} (hs : s ∈ Metric.ball (σc : ℂ) r) (hre : σc < s.re) :
    iteratedDeriv n F s = TableMellinHolo.Mk H X n s := by
  have hU : IsOpen (Metric.ball (σc : ℂ) r ∩ {s : ℂ | σc < s.re}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  induction n generalizing s with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hFM s hs hre
  | succ n ih =>
    have heq : iteratedDeriv n F =ᶠ[𝓝 s] TableMellinHolo.Mk H X n := by
      filter_upwards [hU.mem_nhds ⟨hs, hre⟩] with z hz
      exact ih hz.1 hz.2
    rw [iteratedDeriv_succ, heq.deriv_eq]
    exact (TableMellinHolo.Mk_hasDerivAt hX hm (hint ((σc + s.re) / 2) (by linarith)) n
      (s := s) (by linarith)).deriv

/-- Pointwise, `H y · y^(−σ−1) · e^(t log y) = H y · y^(−(σ−t)−1)` as the exponential series. -/
theorem exp_series_pointwise (H : ℝ → ℝ) {y : ℝ} (hy : 0 < y) (t σ : ℝ) :
    HasSum (fun n : ℕ => H y * y ^ (-σ - 1) * (t * Real.log y) ^ n / n.factorial)
      (H y * y ^ (-(σ - t) - 1)) := by
  have h1 : HasSum (fun n : ℕ => (t * Real.log y) ^ n / (n.factorial : ℝ))
      (Real.exp (t * Real.log y)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h2 := h1.mul_left (H y * y ^ (-σ - 1))
  have hv : H y * y ^ (-σ - 1) * Real.exp (t * Real.log y) = H y * y ^ (-(σ - t) - 1) := by
    rw [mul_comm t, ← Real.rpow_def_of_pos hy, mul_assoc, ← Real.rpow_add hy,
      show -σ - 1 + t = -(σ - t) - 1 by ring]
  have h3 : (fun n : ℕ => H y * y ^ (-σ - 1) * (t * Real.log y) ^ n / n.factorial) =
      fun n : ℕ => H y * y ^ (-σ - 1) * ((t * Real.log y) ^ n / n.factorial) := by
    funext n
    rw [mul_div_assoc]
  rw [h3, ← hv]
  exact h2

/-- Landau's lemma: for `H ≥ 0` whose Mellin integral converges right of `σc` and whose
transform continues holomorphically to `ball σc r`, the integral converges at some `σ < σc`. -/
theorem landau_extend {H : ℝ → ℝ} {X σc r : ℝ} {F : ℂ → ℂ} (hX : 1 ≤ X)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
    (hH : ∀ y ∈ Set.Ioi X, 0 ≤ H y)
    (hint : ∀ σ : ℝ, σc < σ → IntegrableOn (fun y => H y * y ^ (-σ - 1)) (Set.Ioi X))
    (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.ball (σc : ℂ) r))
    (hFM : ∀ s ∈ Metric.ball (σc : ℂ) r, σc < s.re → F s = TableMellinHolo.Mk H X 0 s) :
    ∃ σ : ℝ, σ < σc ∧ IntegrableOn (fun y : ℝ => H y * y ^ (-σ - 1)) (Set.Ioi X) := by
  obtain ⟨σ₁, hσ₁⟩ : ∃ x : ℝ, x = σc + r / 4 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x : ℝ, x = r / 2 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; linarith
  have hint' := hint (σc + r / 8) (by linarith)
  -- (1) the disc around the Taylor centre
  have hdist : dist (σ₁ : ℂ) (σc : ℂ) = r / 4 := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hσ₁,
      show σc + r / 4 - σc = r / 4 by ring, abs_of_pos (by linarith)]
  have hF' : DifferentiableOn ℂ F (Metric.ball (σ₁ : ℂ) (3 * r / 4)) :=
    hF.mono (Metric.ball_subset_ball' (by rw [hdist]; linarith))
  have hz : ((σ₁ - t : ℝ) : ℂ) ∈ Metric.ball (σ₁ : ℂ) (3 * r / 4) := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show σ₁ - t - σ₁ = -t by ring, abs_neg, abs_of_pos ht0]
    linarith
  -- (2) the Taylor series at the point left of σc
  have hT := Complex.hasSum_taylorSeries_on_ball hF' hz
  -- (3) each Taylor term is the nonnegative real a n
  have hσ₁ball : (σ₁ : ℂ) ∈ Metric.ball (σc : ℂ) r := by
    rw [Metric.mem_ball, hdist]; linarith
  have hσ₁re : σc < (σ₁ : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hterm : ∀ n : ℕ, ((n.factorial : ℂ))⁻¹ • (((σ₁ - t : ℝ) : ℂ) - σ₁) ^ n •
      iteratedDeriv n F σ₁ = ((t ^ n / n.factorial *
        ∫ y in Set.Ioi X, H y * Real.log y ^ n * y ^ (-σ₁ - 1) : ℝ) : ℂ) := by
    intro n
    rw [iteratedDeriv_eq_Mk hX hm hint hFM n hσ₁ball hσ₁re,
      TableMellinHolo.Mk_real H X (by linarith) σ₁ n,
      show ((σ₁ - t : ℝ) : ℂ) - σ₁ = ((-t : ℝ) : ℂ) by push_cast; ring]
    generalize (∫ y in Set.Ioi X, H y * Real.log y ^ n * y ^ (-σ₁ - 1)) = J
    simp only [smul_eq_mul]
    push_cast
    have e : (-(t : ℂ)) ^ n * (-1) ^ n = (t : ℂ) ^ n := by
      rw [← mul_pow, neg_mul_neg, mul_one]
    rw [div_eq_mul_inv, ← e]
    ring
  have hsum : Summable (fun n : ℕ => t ^ n / n.factorial *
      ∫ y in Set.Ioi X, H y * Real.log y ^ n * y ^ (-σ₁ - 1)) :=
    Complex.summable_ofReal.mp (hT.summable.congr hterm)
  -- (4) the terms Fn n: nonnegative, integrable, with integral a n
  have hFn_nn : ∀ n : ℕ, ∀ y ∈ Set.Ioi X,
      0 ≤ H y * y ^ (-σ₁ - 1) * (t * Real.log y) ^ n / n.factorial := by
    intro n y hy
    have hy1 : (1 : ℝ) ≤ y := by linarith [mem_Ioi.mp hy]
    exact div_nonneg (mul_nonneg (mul_nonneg (hH y hy) (Real.rpow_nonneg (by linarith) _))
      (pow_nonneg (mul_nonneg ht0.le (Real.log_nonneg hy1)) _)) (Nat.cast_nonneg _)
  have hFn_int : ∀ n : ℕ, IntegrableOn
      (fun y => H y * y ^ (-σ₁ - 1) * (t * Real.log y) ^ n / n.factorial) (Set.Ioi X) := by
    intro n
    have h := (moment_integrable hX hm hH hint' n (σ := σ₁) (by linarith)).const_mul
      (t ^ n / n.factorial)
    refine IntegrableOn.congr_fun h (fun y _ => ?_) measurableSet_Ioi
    simp only [mul_pow]
    ring
  have hFn_eq : ∀ n : ℕ,
      ∫ y in Set.Ioi X, H y * y ^ (-σ₁ - 1) * (t * Real.log y) ^ n / n.factorial =
        t ^ n / n.factorial * ∫ y in Set.Ioi X, H y * Real.log y ^ n * y ^ (-σ₁ - 1) := by
    intro n
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
    simp only [mul_pow]
    ring
  have ha_nn : ∀ n : ℕ,
      0 ≤ t ^ n / n.factorial * ∫ y in Set.Ioi X, H y * Real.log y ^ n * y ^ (-σ₁ - 1) := by
    intro n
    rw [← hFn_eq n]
    exact setIntegral_nonneg measurableSet_Ioi (hFn_nn n)
  -- (5) the sum of the Fn n is H y · y^(−z−1), and its lower integral is finite
  have hpt : ∀ y ∈ Set.Ioi X,
      HasSum (fun n : ℕ => H y * y ^ (-σ₁ - 1) * (t * Real.log y) ^ n / n.factorial)
        (H y * y ^ (-(σ₁ - t) - 1)) :=
    fun y hy => exp_series_pointwise H (by linarith [mem_Ioi.mp hy]) t σ₁
  refine ⟨σ₁ - t, by linarith, ?_⟩
  have hm' : AEStronglyMeasurable H (volume.restrict (Set.Ioi X)) := by
    simpa using Complex.continuous_re.comp_aestronglyMeasurable hm
  have hmeas : AEStronglyMeasurable (fun y : ℝ => H y * y ^ (-(σ₁ - t) - 1))
      (volume.restrict (Set.Ioi X)) :=
    hm'.mul (measurable_id.pow_const _).aestronglyMeasurable
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi X)]
      (fun y : ℝ => H y * y ^ (-(σ₁ - t) - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (hH y hy) (Real.rpow_nonneg (by linarith [mem_Ioi.mp hy]) _)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hg_nn]
  have hl : ∫⁻ y in Set.Ioi X, ENNReal.ofReal (H y * y ^ (-(σ₁ - t) - 1)) =
      ∫⁻ y in Set.Ioi X, ∑' n : ℕ,
        ENNReal.ofReal (H y * y ^ (-σ₁ - 1) * (t * Real.log y) ^ n / n.factorial) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    rw [← (hpt y hy).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => hFn_nn n y hy) (hpt y hy).summable]
  have h4 : ∀ n : ℕ, ∫⁻ y in Set.Ioi X,
      ENNReal.ofReal (H y * y ^ (-σ₁ - 1) * (t * Real.log y) ^ n / n.factorial) =
        ENNReal.ofReal (t ^ n / n.factorial *
          ∫ y in Set.Ioi X, H y * Real.log y ^ n * y ^ (-σ₁ - 1)) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hFn_int n)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; exact hFn_nn n y hy),
      hFn_eq n]
  rw [hl, lintegral_tsum (fun n => (hFn_int n).aemeasurable.ennreal_ofReal), tsum_congr h4,
    ← ENNReal.ofReal_tsum_of_nonneg ha_nn hsum]
  exact ENNReal.ofReal_lt_top

/-- info: 'TableLandauLemma.moment_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms moment_integrable

/-- info: 'TableLandauLemma.iteratedDeriv_eq_Mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iteratedDeriv_eq_Mk

/-- info: 'TableLandauLemma.landau_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms landau_extend

end

end TableLandauLemma
