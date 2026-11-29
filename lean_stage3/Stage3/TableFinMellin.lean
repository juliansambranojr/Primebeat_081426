/-
TableFinMellin — a Mellin integral over a finite range is entire.
Block B7.2.5 of `lean_stage3/design/table_side.md`, design slug
`table_side.md#b725`. 2026-11-28.

  cpow_norm_le               ha : 0 < a, hy : y ∈ Ioc a b, hT : 0 ≤ T, hx : |x.re| ≤ T
                               ⊢ ‖(y : ℂ) ^ (-x)‖ ≤ a ^ (-T) + b ^ T
  log_abs_le                 ha : 0 < a, hy : y ∈ Ioc a b
                               ⊢ |log y| ≤ |log a| + |log b|
  re_abs_le_of_ball          hx : x ∈ ball s 1 ⊢ |x.re| ≤ |s.re| + 1   (a helper, not in
                               the block's Theorems line; the block's Proof line names it)
  finMellin_hasDerivAt      ha : 0 < a,
                             hf : AEStronglyMeasurable f (volume.restrict (Ioc a b)),
                             hB : ∀ y ∈ Ioc a b, ‖f y‖ ≤ B, s : ℂ
                               ⊢ HasDerivAt (fun z => ∫ y in Ioc a b, f y * y^(−z))
                                   (∫ y in Ioc a b, f y * (−log y) * y^(−s)) s
  finMellin_differentiable   ha, hf, hB as above
                               ⊢ Differentiable ℂ (fun z => ∫ y in Ioc a b, f y * y^(−z))

The regime is F1 `0 < a`, F2 `∀ y ∈ Ioc a b, ‖f y‖ ≤ B`, F3 `0 ≤ T`.
Sizes: on `|re x| ≤ T` and `y ∈ (a, b]`, `‖y^(−x)‖ = y^(−re x) ≤ a^(−T) + b^T` (the first
term for `y ≤ 1`, the second for `1 ≤ y`), and `|log y| ≤ |log a| + |log b|`. The bound
on the derivative is the constant `B (|log a| + |log b|)(a^(−T) + b^T)` on a set of
finite measure. No factor is lost.

The derivative is `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on the ball of
radius 1 about `s`, with `T := |s.re| + 1`, as in `LandauTaylor.mellinLog_hasDerivAt`.

What the next slice needs: B7.2.6, `Li`'s Mellin form by parts; B7.2.7 applies
`finMellin_differentiable` to `P₀` (f = PiR) and `J₀` (f = 1/log y on `(2, x₀]`).

Pinned: cpow_norm_le, finMellin_hasDerivAt, finMellin_differentiable.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Mathlib

namespace TableFinMellin

open MeasureTheory Set

noncomputable section

/-- On `|re x| ≤ T` and `y ∈ (a, b]` with `0 < a`, `‖y^(−x)‖ ≤ a^(−T) + b^T`. -/
theorem cpow_norm_le {a b T y : ℝ} (ha : 0 < a) (hy : y ∈ Set.Ioc a b) (hT : 0 ≤ T)
    {x : ℂ} (hx : |x.re| ≤ T) : ‖(y : ℂ) ^ (-x)‖ ≤ a ^ (-T) + b ^ T := by
  have hy0 : 0 < y := lt_trans ha hy.1
  have hb0 : 0 < b := lt_of_lt_of_le hy0 hy.2
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0 (-x), Complex.neg_re]
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  rcases le_total y 1 with h1 | h1
  · have e1 : y ^ (-x.re) ≤ y ^ (-T) :=
      Real.rpow_le_rpow_of_exponent_ge hy0 h1 (by linarith)
    have e2 : y ^ (-T) ≤ a ^ (-T) :=
      Real.rpow_le_rpow_of_nonpos ha hy.1.le (by linarith)
    have e3 : 0 ≤ b ^ T := Real.rpow_nonneg hb0.le T
    linarith
  · have e1 : y ^ (-x.re) ≤ y ^ T := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    have e2 : y ^ T ≤ b ^ T := Real.rpow_le_rpow hy0.le hy.2 hT
    have e3 : 0 ≤ a ^ (-T) := Real.rpow_nonneg ha.le (-T)
    linarith

/-- On `y ∈ (a, b]` with `0 < a`, `|log y| ≤ |log a| + |log b|`. -/
theorem log_abs_le {a b y : ℝ} (ha : 0 < a) (hy : y ∈ Set.Ioc a b) :
    |Real.log y| ≤ |Real.log a| + |Real.log b| := by
  have hy0 : 0 < y := lt_trans ha hy.1
  have h1 : Real.log a ≤ Real.log y := Real.log_le_log ha hy.1.le
  have h2 : Real.log y ≤ Real.log b := Real.log_le_log hy0 hy.2
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)]
  · linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]

/-- The ball of radius 1 about `s` sits in `|re x| ≤ |re s| + 1`. -/
theorem re_abs_le_of_ball {s x : ℂ} (hx : x ∈ Metric.ball s 1) : |x.re| ≤ |s.re| + 1 := by
  have h1 : |(x - s).re| ≤ ‖x - s‖ := Complex.abs_re_le_norm _
  have h2 : ‖x - s‖ < 1 := by simpa [dist_eq_norm] using hx
  have h3 := abs_le.mp (h1.trans h2.le)
  rw [Complex.sub_re] at h3
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, le_abs_self s.re, neg_abs_le s.re]

/-- **A Mellin integral over a finite range has a complex derivative everywhere.** For `f`
bounded and measurable on `(a, b]`, `0 < a`, the derivative of `z ↦ ∫_{(a,b]} f y y^(−z)`
at `s` is `∫_{(a,b]} f y (−log y) y^(−s)`. -/
theorem finMellin_hasDerivAt {f : ℝ → ℂ} {a b B : ℝ} (ha : 0 < a)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hB : ∀ y ∈ Set.Ioc a b, ‖f y‖ ≤ B) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ y in Set.Ioc a b, f y * (y : ℂ) ^ (-z))
      (∫ y in Set.Ioc a b, f y * (-(Real.log y : ℂ)) * (y : ℂ) ^ (-s)) s := by
  set T : ℝ := |s.re| + 1 with hTdef
  have hT : 0 ≤ T := by rw [hTdef]; positivity
  have hsT : |s.re| ≤ T := by rw [hTdef]; linarith
  have hball : Metric.ball s 1 ∈ nhds s := Metric.ball_mem_nhds s one_pos
  have hcp : ∀ x : ℂ, AEStronglyMeasurable (fun y : ℝ => f y * (y : ℂ) ^ (-x))
      (volume.restrict (Set.Ioc a b)) := fun x =>
    hf.mul (Complex.measurable_ofReal.pow_const (-x)).aestronglyMeasurable
  have hint : ∀ x : ℂ, |x.re| ≤ T → Integrable (fun y : ℝ => f y * (y : ℂ) ^ (-x))
      (volume.restrict (Set.Ioc a b)) := by
    intro x hx
    refine Integrable.mono'
      (integrableOn_const (C := B * (a ^ (-T) + b ^ T)) measure_Ioc_lt_top.ne) (hcp x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [norm_mul]
    exact mul_le_mul (hB y hy) (cpow_norm_le ha hy hT hx) (norm_nonneg _)
      ((norm_nonneg _).trans (hB y hy))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioc a b))
    (F := fun (x : ℂ) (y : ℝ) => f y * (y : ℂ) ^ (-x))
    (F' := fun (x : ℂ) (y : ℝ) => f y * (-(Real.log y : ℂ)) * (y : ℂ) ^ (-x))
    (x₀ := s) (s := Metric.ball s 1)
    (bound := fun _ : ℝ =>
      B * (|Real.log a| + |Real.log b|) * (a ^ (-T) + b ^ T))
    hball
    (Filter.Eventually.of_forall fun x => hcp x)
    (hint s hsT)
    ((hf.mul (Complex.measurable_ofReal.comp Real.measurable_log).neg.aestronglyMeasurable).mul
      (Complex.measurable_ofReal.pow_const (-s)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy x hx
      have hxT : |x.re| ≤ T := by rw [hTdef]; exact re_abs_le_of_ball hx
      have hl : ‖(-(Real.log y : ℂ))‖ ≤ |Real.log a| + |Real.log b| := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact log_abs_le ha hy
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y hy)
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hB y hy) hl (norm_nonneg _) hB0)
        (cpow_norm_le ha hy hT hxT) (norm_nonneg _)
        (mul_nonneg hB0 (by positivity)))
    (integrableOn_const measure_Ioc_lt_top.ne)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy x _
      have hy0 : (0 : ℝ) < y := lt_trans ha hy.1
      have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
      have h1 : HasDerivAt (fun z : ℂ => -z) (-1) x := (hasDerivAt_id x).neg
      have h := (h1.const_cpow (c := (y : ℂ)) (Or.inl hyC)).const_mul (f y)
      refine h.congr_deriv ?_
      rw [← Complex.ofReal_log hy0.le]
      ring)
  exact key.2

/-- **A Mellin integral of a bounded function over a finite range is entire.** -/
theorem finMellin_differentiable {f : ℝ → ℂ} {a b B : ℝ} (ha : 0 < a)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hB : ∀ y ∈ Set.Ioc a b, ‖f y‖ ≤ B) :
    Differentiable ℂ (fun z : ℂ => ∫ y in Set.Ioc a b, f y * (y : ℂ) ^ (-z)) :=
  fun s => (finMellin_hasDerivAt ha hf hB s).differentiableAt

/-- info: 'TableFinMellin.cpow_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cpow_norm_le

/-- info: 'TableFinMellin.finMellin_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finMellin_hasDerivAt

/-- info: 'TableFinMellin.finMellin_differentiable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms finMellin_differentiable

end

end TableFinMellin
