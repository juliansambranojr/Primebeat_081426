import Stage3.TablePhi
import Stage3.TableLandauLemma
import Stage3.TableLandauPi

open Complex MeasureTheory Set Filter Topology

example {f g : ℝ → ℝ} {μ : Measure ℝ} (hg : Integrable g μ) (hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ a ∂μ, ‖f a‖ ≤ g a) : Integrable f μ := Integrable.mono' hg hf h
example {x y z : ℝ} (hx : 1 ≤ x) (hyz : y ≤ z) : x ^ y ≤ x ^ z :=
  Real.rpow_le_rpow_of_exponent_le hx hyz
example {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : 0 ≤ x ^ y := Real.rpow_nonneg hx y
example {x : ℝ} (hx : 0 < x) (y : ℂ) : ‖(x : ℂ) ^ y‖ = x ^ y.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx y
example {f g : ℝ → ℝ} {s : Set ℝ} (h : IntegrableOn f s) (hst : EqOn f g s)
    (hs : MeasurableSet s) : IntegrableOn g s := IntegrableOn.congr_fun h hst hs
example {f : ℝ → ℂ} {s : Set ℝ} (h : IntegrableOn f s) : IntegrableOn (fun y => ‖f y‖) s := h.norm
example {f : ℂ → ℂ} {a : ℂ} : ContinuousAt f a ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x : ℂ⦄, dist x a < δ → dist (f x) (f a) < ε := Metric.continuousAt_iff
example (a b : ℂ) : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := norm_sub_norm_le a b
example (z : ℂ) : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
example {f : ℝ → ℝ} (X : ℝ) (hf : ∀ x, x ∈ Set.Ioi X → 0 ≤ f x) :
    0 ≤ ∫ x in Set.Ioi X, f x := setIntegral_nonneg measurableSet_Ioi hf
example (z : ℂ) : ‖Complex.exp z‖ = Real.exp z.re := Complex.norm_exp z
example {f g : ℂ → ℂ} {s : Set ℂ} {x : ℂ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hf : DifferentiableOn ℂ f s) (hg : DifferentiableOn ℂ g s)
    (hf' : s.EqOn (deriv f) (deriv g)) (hx : x ∈ s) (hfgx : f x = g x) : s.EqOn f g :=
  IsOpen.eqOn_of_deriv_eq hs hs' hf hg hf' hx hfgx
example {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball c r)) :
    ∃ g, ∀ z ∈ Metric.ball c r, HasDerivAt g (f z) z := hf.isExactOn_ball
example : Differentiable ℂ (deriv TablePhi.Z) := TablePhi.Z_differentiable.deriv
example (c : ℂ) (r : ℝ) : Convex ℝ (Metric.ball c r) := convex_ball c r
example (r : ℝ) : Convex ℝ { c : ℂ | r < c.re } := convex_halfSpace_re_gt r
example {f : ℂ → ℂ} {f' x : ℂ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun x => Complex.exp (f x)) (Complex.exp (f x) * f') x := hf.cexp
example {f : ℂ → ℂ} {x : ℂ} (c : ℂ) : deriv (fun y ↦ f y + c) x = deriv f x := deriv_add_const c
example {s : Set ℝ} {b : ℝ} (hs : s.Nonempty) (hb : sInf s < b) : ∃ a ∈ s, a < b :=
  exists_lt_of_csInf_lt hs hb
example {s : Set ℝ} {a : ℝ} (h₁ : BddBelow s) (h₂ : a ∈ s) : sInf s ≤ a := csInf_le h₁ h₂
example {s : Set ℝ} {a : ℝ} (h₁ : s.Nonempty) (h₂ : ∀ b ∈ s, a ≤ b) : a ≤ sInf s := le_csInf h₁ h₂
example {a b : ℂ} (ha : a ≠ 0) : a * b / a = b := mul_div_cancel_left₀ b ha
example {a b c : ℂ} (hc : c ≠ 0) : a = b / c ↔ a * c = b := eq_div_iff hc
example {f g : ℂ → ℂ} {x : ℂ} (h : f =ᶠ[𝓝 x] g) : deriv f x = deriv g x := h.deriv_eq
example {p : ℝ → Prop} {X : ℝ} (h : ∀ y ∈ Set.Ioi X, p y) : ∀ᵐ y ∂(volume.restrict (Set.Ioi X)), p y :=
  (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall h)
example (z w : ℂ) : dist z w = ‖z - w‖ := Complex.dist_eq z w
example (σc : ℝ) : IsOpen {s : ℂ | σc < s.re} := isOpen_lt continuous_const Complex.continuous_re
example (C θ X : ℝ) (σ : ℝ) (hX : 0 ≤ X) :
    TableMellinHolo.Mk (TableHMellin.H C θ) X 0 (σ : ℂ) =
      ((∫ y in Set.Ioi X, TableHMellin.H C θ y * y ^ (-σ - 1) : ℝ) : ℂ) := by
  rw [TableMellinHolo.Mk_real _ X hX σ 0]
  simp only [pow_zero, one_mul, mul_one]
example (σ : ℝ) (I : ℝ) : ((σ : ℂ) * (I : ℂ)).re = σ * I := by
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
example : (-(2 : ℂ) - 1).re = -2 - 1 := by norm_num
example (a b : ℝ) (h : 0 < b - a) : dist ((b : ℂ)) (a : ℂ) = b - a := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
example : TableLandauPi.StmtLandauPi = (∀ θ : ℝ, 1 / 2 ≤ θ → θ < 1 → TableLower.StmtPiLower θ →
    ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0) := rfl
example (hL : TableLandauPi.StmtLandauPi)
    (hR : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → TableLower.StmtRowsLower θ) : RiemannHypothesis :=
  TableLandauPi.rh_of_rowsLower hL hR
example {θ : ℝ} (h : TableLower.StmtPiLower θ) :
    ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → -(C * x ^ θ) ≤ TablePiR.PiR x - Stage3.Li x :=
  TablePiR.piRLower_of_piLower h
example (C θ X : ℝ) (s : ℂ) : TablePhi.Phi C θ X s =
    s * TableHMellin.M C θ X s + (-TableHMellin.R C θ X s + TableLiMellin.Eent s) := by
  simp only [TablePhi.Phi]; ring
example (σc : ℝ) (r : ℝ) : IsPreconnected (Metric.ball (σc : ℂ) r ∩ {s : ℂ | σc < s.re}) :=
  ((convex_ball _ _).inter (convex_halfSpace_re_gt σc)).isPreconnected
example {f : ℂ → ℂ} {s : ℂ} (h : DifferentiableAt ℂ f s) : HasDerivAt f (deriv f s) s :=
  h.hasDerivAt
