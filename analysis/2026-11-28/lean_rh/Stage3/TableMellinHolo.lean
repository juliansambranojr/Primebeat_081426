/-
TableMellinHolo — a Mellin transform is holomorphic right of a point of integrability.
Block B7.2.8 of `lean_stage3/design/table_side.md`, design slug
`table_side.md#b728`. 2026-11-28.

Generic in `H`: it needs nothing of the rung, and B7.2.9 (Landau's lemma) quotes it as is.

  Mk H X k s := ∫_{(X,∞)} H y · (−log y)^k · y^(−s−1)        (the one definition)

  logpow_rpow_le        hδ : 0 < δ, hy : 1 ≤ y
                          ⊢ Real.log y ^ k * y ^ (-δ) ≤ ((k : ℝ) / δ) ^ k + 1
  integrand_norm_le     hδ : 0 < δ, (k), hz : σ₀ + δ ≤ z.re, hy : 1 ≤ y
                          ⊢ ‖H y · (−log y)^k · y^(−z−1)‖ ≤ ((k/δ)^k + 1) · ‖H y · y^(−σ₀−1)‖
                          (a helper, not in the block's Theorems line; the block's Proof
                          line for Mk_integrable names it as "Pointwise on y > X ≥ 1")
  Mk_integrable         hX : 1 ≤ X,
                        hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Ioi X)),
                        hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Ioi X),
                        (k), hs : σ₀ < s.re
                          ⊢ IntegrableOn (fun y => H y · (−log y)^k · y^(−s−1)) (Ioi X)
  Mk_hasDerivAt         hX hm hint as above, (k), hs : σ₀ < s.re
                          ⊢ HasDerivAt (Mk H X k) (Mk H X (k + 1) s) s
  Mk_differentiableOn   hX hm hint as above
                          ⊢ DifferentiableOn ℂ (Mk H X 0) {s | σ₀ < s.re}
  iteratedDeriv_Mk      hX hm hint as above, (k), hs : σ₀ < s.re
                          ⊢ iteratedDeriv k (Mk H X 0) s = Mk H X k s
  Mk_real               (H) (X) (hX : 0 ≤ X) (σ) (k)
                          ⊢ Mk H X k σ = (−1)^k · ∫_{(X,∞)} H y · (log y)^k · y^(−σ−1)

The regime is K1 `1 ≤ X`, K2 the measurability `hm`, K3 the integrability `hint` at σ₀,
K4 `σ₀ < s.re`, K5 `0 < δ`. Sizes: at `re z ≥ σ₀ + δ`,
`‖H y (−log y)^k y^(−z−1)‖ = |H y| y^(−σ₀−1) · (log y)^k y^(−(re z − σ₀))
 ≤ ((k/δ)^k + 1) · |H y| y^(−σ₀−1)`, since `(log y)^k ≤ (k/δ)^k y^δ` on `y ≥ 1`
(`Real.log_le_rpow_div` at ε = δ/k). The factor `(k/δ)^k` grows with k, but k is fixed
in each lemma and nothing here sums over k. No factor is lost.

The pattern is `Stage3/LandauTaylor.lean` (`mellinLog` for `G`), with its crude bound on
`G` replaced by the integrability at σ₀; its proofs are copied, the module is not imported.

What the next slice needs: B7.2.9, Landau's lemma for a nonnegative `H`, reads
`Mk_differentiableOn` and `iteratedDeriv_Mk` for the Taylor coefficients of `Mk H X 0` at a
real point, and `Mk_real` for their sign. B7.2.10 reads `Mk H X 0` as B7.2.7's `M` when
`H = TableHMellin.H C θ` (`pow_zero`, `mul_one`).

Pinned: Mk_integrable, Mk_hasDerivAt, iteratedDeriv_Mk, Mk_real.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Mathlib

namespace TableMellinHolo

open MeasureTheory Set Filter Topology

noncomputable section

/-- The `k`-th log moment of the Mellin transform of `H` over `(X, ∞)`:
`∫_{(X,∞)} H y · (−log y)^k · y^(−s−1)`. -/
def Mk (H : ℝ → ℝ) (X : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  ∫ y in Set.Ioi X, (H y : ℂ) * (-(Real.log y : ℂ)) ^ k * (y : ℂ) ^ (-s - 1)

/-- On `y ≥ 1`, `(log y)^k · y^(−δ) ≤ (k/δ)^k + 1`. -/
theorem logpow_rpow_le {k : ℕ} {δ y : ℝ} (hδ : 0 < δ) (hy : 1 ≤ y) :
    Real.log y ^ k * y ^ (-δ) ≤ ((k : ℝ) / δ) ^ k + 1 := by
  have hy0 : 0 < y := by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]
    have h1 : y ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)
    linarith
  · have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hε : 0 < δ / k := div_pos hδ hkR
    have h1 : Real.log y ≤ y ^ (δ / k) / (δ / k) := Real.log_le_rpow_div hy0.le hε
    have h1' : Real.log y ≤ ((k : ℝ) / δ) * y ^ (δ / k) := by
      rw [show ((k : ℝ) / δ) * y ^ (δ / k) = y ^ (δ / k) / (δ / k) by field_simp]
      exact h1
    have h2 : Real.log y ^ k ≤ (((k : ℝ) / δ) * y ^ (δ / k)) ^ k :=
      pow_le_pow_left₀ (Real.log_nonneg hy) h1' k
    have h4 : (y ^ (δ / k)) ^ k = y ^ δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le, div_mul_cancel₀ δ hkR.ne']
    have h5 : y ^ δ * y ^ (-δ) = 1 := by
      rw [← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero]
    rw [mul_pow, h4] at h2
    have h6 : Real.log y ^ k * y ^ (-δ) ≤ ((k : ℝ) / δ) ^ k * y ^ δ * y ^ (-δ) :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hy0.le _)
    rw [mul_assoc, h5, mul_one] at h6
    linarith

/-- Pointwise domination of the integrand at `re z ≥ σ₀ + δ`, `y ≥ 1`. -/
theorem integrand_norm_le {H : ℝ → ℝ} {σ₀ δ : ℝ} (hδ : 0 < δ) (k : ℕ) {z : ℂ}
    (hz : σ₀ + δ ≤ z.re) {y : ℝ} (hy : 1 ≤ y) :
    ‖(H y : ℂ) * (-(Real.log y : ℂ)) ^ k * (y : ℂ) ^ (-z - 1)‖ ≤
      (((k : ℝ) / δ) ^ k + 1) * ‖H y * y ^ (-σ₀ - 1)‖ := by
  have hy0 : 0 < y := by linarith
  have e1 : ‖(H y : ℂ)‖ = |H y| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have e2 : ‖(-(Real.log y : ℂ)) ^ k‖ = Real.log y ^ k := by
    rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hy)]
  have e3 : ‖(y : ℂ) ^ (-z - 1)‖ = y ^ (-z.re - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]; simp
  have e4 : ‖H y * y ^ (-σ₀ - 1)‖ = |H y| * y ^ (-σ₀ - 1) := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
  have e5 : y ^ (-z.re - 1) = y ^ (-σ₀ - 1) * y ^ (-(z.re - σ₀)) := by
    rw [← Real.rpow_add hy0]; ring_nf
  have h6 : y ^ (-(z.re - σ₀)) ≤ y ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hy (by linarith)
  have h7 := logpow_rpow_le (k := k) hδ hy
  have h8 : Real.log y ^ k * y ^ (-(z.re - σ₀)) ≤ ((k : ℝ) / δ) ^ k + 1 :=
    le_trans (mul_le_mul_of_nonneg_left h6 (pow_nonneg (Real.log_nonneg hy) k)) h7
  have hA : 0 ≤ |H y| * y ^ (-σ₀ - 1) :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hy0.le _)
  rw [norm_mul, norm_mul, e1, e2, e3, e4, e5]
  calc |H y| * Real.log y ^ k * (y ^ (-σ₀ - 1) * y ^ (-(z.re - σ₀)))
      = (Real.log y ^ k * y ^ (-(z.re - σ₀))) * (|H y| * y ^ (-σ₀ - 1)) := by ring
    _ ≤ (((k : ℝ) / δ) ^ k + 1) * (|H y| * y ^ (-σ₀ - 1)) :=
      mul_le_mul_of_nonneg_right h8 hA

/-- For `σ₀ < re s`, the integrand of `Mk H X k s` is integrable on `(X, ∞)`. -/
theorem Mk_integrable {H : ℝ → ℝ} {X σ₀ : ℝ} (hX : 1 ≤ X)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
    (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Set.Ioi X))
    (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
    IntegrableOn (fun y : ℝ => (H y : ℂ) * (-(Real.log y : ℂ)) ^ k * (y : ℂ) ^ (-s - 1))
      (Set.Ioi X) := by
  have hδ : 0 < s.re - σ₀ := by linarith
  refine Integrable.mono' (hint.norm.const_mul ((((k : ℝ) / (s.re - σ₀)) ^ k + 1))) ?_ ?_
  · exact (hm.mul ((Complex.measurable_ofReal.comp Real.measurable_log).neg.pow_const
      k).aestronglyMeasurable).mul (Complex.measurable_ofReal.pow_const (-s - 1)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact integrand_norm_le hδ k (by linarith) (by linarith [mem_Ioi.mp hy])

/-- For `σ₀ < re s` and every `k`, `Mk H X k` has complex derivative `Mk H X (k+1) s` at `s`. -/
theorem Mk_hasDerivAt {H : ℝ → ℝ} {X σ₀ : ℝ} (hX : 1 ≤ X)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
    (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Set.Ioi X))
    (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
    HasDerivAt (Mk H X k) (Mk H X (k + 1) s) s := by
  have ha : 0 < (s.re - σ₀) / 2 := by linarith
  have hball : ∀ x ∈ Metric.ball s ((s.re - σ₀) / 2), σ₀ + (s.re - σ₀) / 2 ≤ x.re := by
    intro x hx
    have h1 : |(x - s).re| ≤ ‖x - s‖ := Complex.abs_re_le_norm _
    have h2 : ‖x - s‖ < (s.re - σ₀) / 2 := by simpa [dist_eq_norm] using hx
    have h3 := abs_le.mp (h1.trans h2.le)
    rw [Complex.sub_re] at h3
    linarith [h3.1]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi X))
    (F := fun (x : ℂ) (y : ℝ) =>
      (H y : ℂ) * (-(Real.log y : ℂ)) ^ k * (y : ℂ) ^ (-x - 1))
    (F' := fun (x : ℂ) (y : ℝ) =>
      (H y : ℂ) * (-(Real.log y : ℂ)) ^ (k + 1) * (y : ℂ) ^ (-x - 1))
    (x₀ := s) (s := Metric.ball s ((s.re - σ₀) / 2))
    (bound := fun y : ℝ =>
      ((((k + 1 : ℕ) : ℝ) / ((s.re - σ₀) / 2)) ^ (k + 1) + 1) * ‖H y * y ^ (-σ₀ - 1)‖)
    (Metric.ball_mem_nhds s ha)
    (by
      filter_upwards [Metric.ball_mem_nhds s ha] with x hx
      exact (Mk_integrable hX hm hint k (by linarith [hball x hx])).aestronglyMeasurable)
    (Mk_integrable hX hm hint k hs)
    (Mk_integrable hX hm hint (k + 1) hs).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy x hx
      exact integrand_norm_le ha (k + 1) (hball x hx) (by linarith [mem_Ioi.mp hy]))
    (hint.norm.const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy x _
      have hy0 : (0 : ℝ) < y := by linarith [mem_Ioi.mp hy]
      have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
      have h1 : HasDerivAt (fun z : ℂ => -z - 1) (-1) x :=
        ((hasDerivAt_id x).neg).sub_const 1
      have h2 := (h1.const_cpow (c := (y : ℂ)) (Or.inl hyC)).const_mul
        ((H y : ℂ) * (-(Real.log y : ℂ)) ^ k)
      refine h2.congr_deriv ?_
      rw [← Complex.ofReal_log hy0.le]
      ring)
  exact key.2

/-- `Mk H X 0` is holomorphic on `re s > σ₀`. -/
theorem Mk_differentiableOn {H : ℝ → ℝ} {X σ₀ : ℝ} (hX : 1 ≤ X)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
    (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Set.Ioi X)) :
    DifferentiableOn ℂ (Mk H X 0) {s : ℂ | σ₀ < s.re} :=
  fun _ hs => (Mk_hasDerivAt hX hm hint 0 hs).differentiableAt.differentiableWithinAt

/-- For `σ₀ < re s`, the `k`-th derivative of `Mk H X 0` at `s` is `Mk H X k s`. -/
theorem iteratedDeriv_Mk {H : ℝ → ℝ} {X σ₀ : ℝ} (hX : 1 ≤ X)
    (hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Set.Ioi X)))
    (hint : IntegrableOn (fun y => H y * y ^ (-σ₀ - 1)) (Set.Ioi X))
    (k : ℕ) {s : ℂ} (hs : σ₀ < s.re) :
    iteratedDeriv k (Mk H X 0) s = Mk H X k s := by
  induction k generalizing s with
  | zero =>
    rw [iteratedDeriv_zero]
  | succ k ih =>
    have hopen : {z : ℂ | σ₀ < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    have heq : iteratedDeriv k (Mk H X 0) =ᶠ[𝓝 s] Mk H X k := by
      filter_upwards [hopen] with z hz
      exact ih hz
    rw [iteratedDeriv_succ, heq.deriv_eq]
    exact (Mk_hasDerivAt hX hm hint k hs).deriv

/-- At a real point `σ`, `Mk H X k σ` is `(−1)^k` times the real integral
`∫_{(X,∞)} H y · (log y)^k · y^(−σ−1)`. -/
theorem Mk_real (H : ℝ → ℝ) (X : ℝ) (hX : 0 ≤ X) (σ : ℝ) (k : ℕ) :
    Mk H X k (σ : ℂ) = (-1) ^ k *
      ((∫ y in Set.Ioi X, H y * Real.log y ^ k * y ^ (-σ - 1) : ℝ) : ℂ) := by
  rw [Mk, ← integral_complex_ofReal, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  have hy0 : (0 : ℝ) ≤ y := by linarith [mem_Ioi.mp hy]
  have e : ((y ^ (-σ - 1) : ℝ) : ℂ) = (y : ℂ) ^ (-(σ : ℂ) - 1) := by
    rw [Complex.ofReal_cpow hy0]; push_cast; rfl
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, e]
  rw [neg_pow]
  ring

/-- info: 'TableMellinHolo.Mk_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mk_integrable

/-- info: 'TableMellinHolo.Mk_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mk_hasDerivAt

/-- info: 'TableMellinHolo.iteratedDeriv_Mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iteratedDeriv_Mk

/-- info: 'TableMellinHolo.Mk_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Mk_real

end

end TableMellinHolo
