import Stage3.TableMellinHolo

open MeasureTheory Set Filter Topology

noncomputable section

-- exp series, real
example (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

-- Taylor on a ball
example (F : ℂ → ℂ) (c z : ℂ) (r : ℝ) (hF : DifferentiableOn ℂ F (Metric.ball c r))
    (hz : z ∈ Metric.ball c r) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (z - c) ^ n • iteratedDeriv n F c) (F z) :=
  Complex.hasSum_taylorSeries_on_ball hF hz

example (a : ℕ → ℝ) (h : Summable (fun n => (a n : ℂ))) : Summable a :=
  Complex.summable_ofReal.mp h

example (σc r : ℝ) : Metric.ball ((σc + r / 4 : ℝ) : ℂ) (3 * r / 4) ⊆ Metric.ball (σc : ℂ) r :=
  Metric.ball_subset_ball' (by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show σc + r / 4 - σc = r / 4 by ring]
    sorry)

example (H : ℝ → ℝ) (X σ : ℝ) (hX : 0 ≤ X) (n : ℕ) :
    TableMellinHolo.Mk H X n (σ : ℂ) = (-1) ^ n *
      ((∫ y in Set.Ioi X, H y * Real.log y ^ n * y ^ (-σ - 1) : ℝ) : ℂ) :=
  TableMellinHolo.Mk_real H X hX σ n

example (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n) (hs : Summable f) :
    ENNReal.ofReal (∑' n, f n) = ∑' n, ENNReal.ofReal (f n) :=
  ENNReal.ofReal_tsum_of_nonneg h0 hs

example (X : ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ n, Integrable (f n) (volume.restrict (Ioi X))) :
    ∫⁻ y in Ioi X, ∑' n, ENNReal.ofReal (f n y) = ∑' n, ∫⁻ y in Ioi X, ENNReal.ofReal (f n y) :=
  lintegral_tsum (fun n => (hf n).aemeasurable.ennreal_ofReal)

example (X : ℝ) (f : ℝ → ℝ) (hf : Integrable f (volume.restrict (Ioi X)))
    (h0 : 0 ≤ᵐ[volume.restrict (Ioi X)] f) :
    ENNReal.ofReal (∫ y in Ioi X, f y) = ∫⁻ y in Ioi X, ENNReal.ofReal (f y) :=
  ofReal_integral_eq_lintegral_ofReal hf h0

example (X : ℝ) (f : ℝ → ℝ) (h0 : 0 ≤ᵐ[volume.restrict (Ioi X)] f) :
    HasFiniteIntegral f (volume.restrict (Ioi X)) ↔
      (∫⁻ y in Ioi X, ENNReal.ofReal (f y)) < ⊤ :=
  hasFiniteIntegral_iff_ofReal h0

example (H : ℝ → ℝ) (X : ℝ)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X))) :
    AEStronglyMeasurable H (volume.restrict (Set.Ioi X)) := by
  simpa using Complex.continuous_re.comp_aestronglyMeasurable hm

example (c : ℝ) : AEStronglyMeasurable (fun y : ℝ => y ^ c) (volume.restrict (Set.Ioi (1:ℝ))) :=
  (measurable_id.pow_const _).aestronglyMeasurable

example {y : ℝ} (hy : 0 < y) (σ : ℝ) : ‖(y : ℂ) ^ (-(σ : ℂ) - 1)‖ = y ^ (-σ - 1) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]; simp

example {y : ℝ} (hy : 0 < y) (t : ℝ) : Real.exp (t * Real.log y) = y ^ t := by
  rw [Real.rpow_def_of_pos hy, mul_comm]

example (c : ℝ) (f : ℝ → ℝ) (X : ℝ) : ∫ y in Ioi X, c * f y = c * ∫ y in Ioi X, f y :=
  integral_const_mul c f

example (F G : ℂ → ℂ) (s : ℂ) (h : F =ᶠ[𝓝 s] G) : deriv F s = deriv G s := h.deriv_eq

example (σc r : ℝ) : IsOpen (Metric.ball (σc : ℂ) r ∩ {s : ℂ | σc < s.re}) :=
  Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
