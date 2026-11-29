/-
# Zeta growth on the strip `re > −1` (S3a — the load-bearing unknown of S3)

Second-order Euler–Maclaurin: one integration by parts past PNT+'s
`riemannZeta0`. The antiderivative `emA x = ({x} − {x}²)/2` of
`⌊x⌋ + 1/2 − x` vanishes at every integer, so the per-interval boundary
terms die and the new tail converges absolutely on `re s > −1`.

Target: `‖ζ(σ+it)‖ ≤ C·|t|^3` (crude) on `σ ∈ [−1/2, 2]`, `|t| ≥ 2` —
the growth input for the rescaled Landau ball of S3.

SCRATCH until the growth bound lands; do not count in sorry-free claims.
-/
import PrimeNumberTheoremAnd.ZetaBounds
import Stage3.ContourShift

namespace ZetaGrowth

open Complex MeasureTheory Set intervalIntegral

/-- The Euler–Maclaurin antiderivative: `({x} − {x}²)/2`. -/
noncomputable def emA (x : ℝ) : ℝ := (Int.fract x - Int.fract x ^ 2) / 2

/-- The Euler–Maclaurin antiderivative `emA` is nonnegative at every real `x`. -/
theorem emA_nonneg (x : ℝ) : 0 ≤ emA x := by
  rw [emA]
  have h1 := Int.fract_nonneg x
  have h2 := (Int.fract_lt_one x).le
  nlinarith

/-- The Euler–Maclaurin antiderivative `emA` is at most `1/8` at every real `x`. -/
theorem emA_le (x : ℝ) : emA x ≤ 1/8 := by
  rw [emA]
  nlinarith [sq_nonneg (Int.fract x - 1/2)]

/-- The Euler–Maclaurin antiderivative `emA` vanishes at every natural number. -/
theorem emA_natCast (n : ℕ) : emA n = 0 := by
  rw [emA]
  simp

/-- On `[n, n+1]`, `emA` agrees with the polynomial `((x−n) − (x−n)²)/2`
— including at the right endpoint, where both vanish. -/
theorem emA_eq_poly {n : ℕ} {x : ℝ} (h1 : (n:ℝ) ≤ x) (h2 : x ≤ n+1) :
    emA x = ((x - n) - (x - n)^2)/2 := by
  rcases eq_or_lt_of_le h2 with h3 | h3
  · rw [h3, show ((n:ℝ)+1) = ((n+1 : ℕ):ℝ) by push_cast; ring, emA_natCast]
    push_cast
    ring
  · have h5 : ⌊x⌋ = (n:ℤ) := by
      rw [Int.floor_eq_iff]
      constructor
      · exact_mod_cast h1
      · push_cast
        linarith
    rw [emA, Int.fract, h5]
    push_cast
    ring

/-- The second-order tail integrand is integrable on `Ioi N` whenever
`re s > −1`. -/
theorem integrable_emA_tail {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (emA x : ℂ) * (x : ℂ) ^ (-(s+2))) (Ioi (N:ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (emA x : ℂ) * (x : ℂ) ^ (-(s+2)))
      (volume.restrict (Ioi (N:ℝ))) := by
    apply AEStronglyMeasurable.mul
    · apply Measurable.aestronglyMeasurable
      apply Measurable.comp Complex.measurable_ofReal
      apply Measurable.div_const
      apply Measurable.fun_sub measurable_fract
      exact measurable_fract.pow_const 2
    · apply ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
      rw [Set.mem_Ioi] at hx
      rw [Complex.ofReal_mem_slitPlane]
      have hN : (0:ℝ) < (N:ℝ) := by exact_mod_cast Npos
      linarith
  apply Integrable.mono' (g := fun x : ℝ ↦ (1/8) * x ^ (-s.re - 2)) ?_ hmeas
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Set.mem_Ioi] at hx
    have hN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
    have hx0 : 0 < x := by linarith
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have h1 : |emA x| = emA x := abs_of_nonneg (emA_nonneg x)
    rw [Real.norm_eq_abs, h1]
    have h2 : (-(s+2)).re = -s.re - 2 := by
      simp
      ring
    rw [h2]
    have h3 : (0:ℝ) ≤ x ^ (-s.re - 2) := Real.rpow_nonneg hx0.le _
    nlinarith [emA_le x]
  · apply Integrable.const_mul
    apply integrableOn_Ioi_rpow_of_lt (by linarith)
    exact_mod_cast Npos

/-- **The per-interval integration by parts.** On `[n, n+1]` with
`n ≥ 1`, the first-order tail integrand integrates to `(s+1)` times the
second-order one — the boundary terms vanish at the integers. -/
theorem interval_ibp {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs1 : s ≠ -1) :
    ∫ x in (n:ℝ)..((n:ℝ)+1), ((⌊x⌋ : ℂ) + 1/2 - (x:ℂ)) * (x:ℂ) ^ (-(s+1))
      = (s+1) * ∫ x in (n:ℝ)..((n:ℝ)+1), (emA x : ℂ) * (x:ℂ) ^ (-(s+2)) := by
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hposI : ∀ x ∈ Set.uIcc (n:ℝ) ((n:ℝ)+1), (0:ℝ) < x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    linarith [hx.1]
  have hne : -(s+1) ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  have hcpow_cont : ∀ r : ℂ, ContinuousOn (fun x : ℝ ↦ (x:ℂ) ^ r)
      (Set.uIcc (n:ℝ) ((n:ℝ)+1)) := by
    intro r x hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
    rw [Complex.ofReal_mem_slitPlane]
    exact hposI x hx
  have hF : ∀ x ∈ Set.uIcc (n:ℝ) ((n:ℝ)+1), HasDerivAt
      (fun x : ℝ ↦ ((((x - n) - (x - n)^2)/2 : ℝ) : ℂ) * (x:ℂ) ^ (-(s+1)))
      ((((1 - 2*(x - n))/2 : ℝ) : ℂ) * (x:ℂ) ^ (-(s+1))
        + ((((x - n) - (x - n)^2)/2 : ℝ) : ℂ) * (-(s+1) * (x:ℂ) ^ (-(s+1) - 1))) x := by
    intro x hx
    have hx0 : (0:ℝ) < x := hposI x hx
    apply HasDerivAt.mul
    · have h1 : HasDerivAt (fun y : ℝ ↦ y - (n:ℝ)) 1 x := (hasDerivAt_id x).sub_const _
      have h2 : HasDerivAt (fun y : ℝ ↦ (y - (n:ℝ))^2) (2*(x - n)) x := by
        have h3 := h1.mul h1
        have h4 : (fun y : ℝ ↦ (y - (n:ℝ))^2) = fun y : ℝ ↦ (y - n)*(y - n) := by
          funext y
          ring
        have h5 : (1:ℝ) * (x - n) + (x - n) * 1 = 2*(x - n) := by ring
        rw [h4, ← h5]
        exact h3
      have h4 : HasDerivAt (fun y : ℝ ↦ ((y - n) - (y - n)^2)/2) ((1 - 2*(x - n))/2) x :=
        (h1.sub h2).div_const 2
      exact h4.ofReal_comp
    · exact hasDerivAt_ofReal_cpow_const hx0.ne' hne
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ ((((1 - 2*(x - n))/2 : ℝ)) : ℂ) * (x:ℂ) ^ (-(s+1)))
      volume (n:ℝ) ((n:ℝ)+1) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul ?_ (hcpow_cont _)
    exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ ((((x - n) - (x - n)^2)/2 : ℝ) : ℂ)
        * (-(s+1) * (x:ℂ) ^ (-(s+1) - 1)))
      volume (n:ℝ) ((n:ℝ)+1) := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul
    · exact (Complex.continuous_ofReal.comp (by fun_prop)).continuousOn
    · exact ContinuousOn.mul continuousOn_const (hcpow_cont _)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hint1.add hint2)
  have hF0 : (fun x : ℝ ↦ ((((x - n) - (x - n)^2)/2 : ℝ) : ℂ) * (x:ℂ) ^ (-(s+1)))
        ((n:ℝ)+1)
      - (fun x : ℝ ↦ ((((x - n) - (x - n)^2)/2 : ℝ) : ℂ) * (x:ℂ) ^ (-(s+1))) (n:ℝ)
      = 0 := by
    simp
  rw [hF0, intervalIntegral.integral_add hint1 hint2] at hFTC
  have hcongr1 : ∫ x in (n:ℝ)..((n:ℝ)+1),
        ((⌊x⌋ : ℂ) + 1/2 - (x:ℂ)) * (x:ℂ) ^ (-(s+1))
      = ∫ x in (n:ℝ)..((n:ℝ)+1),
        ((((1 - 2*(x - n))/2 : ℝ)) : ℂ) * (x:ℂ) ^ (-(s+1)) := by
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ (n:ℝ)+1 := by
      rw [MeasureTheory.ae_iff]
      have h5 : {x : ℝ | ¬x ≠ (n:ℝ)+1} = {(n:ℝ)+1} := by
        ext y
        simp
      rw [h5]
      exact Real.volume_singleton
    filter_upwards [hae] with x hxne hxI
    rw [Set.uIoc_of_le (by linarith : (n:ℝ) ≤ (n:ℝ)+1)] at hxI
    have hlt : x < (n:ℝ)+1 := lt_of_le_of_ne hxI.2 hxne
    have hfl : ⌊x⌋ = (n:ℤ) := by
      rw [Int.floor_eq_iff]
      constructor
      · exact_mod_cast hxI.1.le
      · push_cast
        linarith
    rw [hfl]
    congr 1
    push_cast
    ring
  have hcongr2 : ∫ x in (n:ℝ)..((n:ℝ)+1), (emA x : ℂ) * (x:ℂ) ^ (-(s+2))
      = ∫ x in (n:ℝ)..((n:ℝ)+1),
          ((((x - n) - (x - n)^2)/2 : ℝ) : ℂ) * (x:ℂ) ^ (-(s+2)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    show (emA x : ℂ) * (x:ℂ) ^ (-(s+2))
        = ((((x - n) - (x - n)^2)/2 : ℝ) : ℂ) * (x:ℂ) ^ (-(s+2))
    rw [emA_eq_poly hx.1 hx.2]
  have hpull : ∫ x in (n:ℝ)..((n:ℝ)+1),
      ((((x - n) - (x - n)^2)/2 : ℝ) : ℂ) * (-(s+1) * (x:ℂ) ^ (-(s+1) - 1))
      = -(s+1) * ∫ x in (n:ℝ)..((n:ℝ)+1),
          ((((x - n) - (x - n)^2)/2 : ℝ) : ℂ) * (x:ℂ) ^ (-(s+2)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have hexp : (x:ℂ) ^ (-(s+1) - 1) = (x:ℂ) ^ (-(s+2)) := by
      congr 1
      ring
    show ((((x - n) - (x - n)^2)/2 : ℝ) : ℂ) * (-(s+1) * (x:ℂ) ^ (-(s+1) - 1))
        = -(s+1) * (((((x - n) - (x - n)^2)/2 : ℝ) : ℂ) * (x:ℂ) ^ (-(s+2)))
    rw [hexp]
    ring
  rw [hcongr1, hcongr2]
  rw [hpull] at hFTC
  linear_combination hFTC

/-- **The tail identity on `Ioi N`** for `re s > 0`: the per-interval
IBP summed over adjacent intervals and passed to the limit. -/
theorem tail_ibp {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : 0 < s.re) :
    ∫ x in Ioi (N:ℝ), ((⌊x⌋ : ℂ) + 1/2 - (x:ℂ)) * (x:ℂ) ^ (-(s+1))
      = (s+1) * ∫ x in Ioi (N:ℝ), (emA x : ℂ) * (x:ℂ) ^ (-(s+2)) := by
  have hs1 : s ≠ -1 := by
    intro h
    rw [h] at hs
    simp at hs
    linarith
  have hsm1 : (-1:ℝ) < s.re := by linarith
  have hint1 := integrableOn_of_Zeta0_fun Npos hs
  have hint2 := integrable_emA_tail Npos hsm1
  have hii1 : ∀ a b : ℝ, (N:ℝ) ≤ a → a ≤ b → IntervalIntegrable
      (fun x : ℝ ↦ ((⌊x⌋ : ℂ) + 1/2 - (x:ℂ)) * (x:ℂ) ^ (-(s+1))) volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff]
    apply hint1.mono_set
    rw [Set.uIoc_of_le hab]
    intro x hx
    rw [Set.mem_Ioi]
    exact lt_of_le_of_lt ha hx.1
  have hii2 : ∀ a b : ℝ, (N:ℝ) ≤ a → a ≤ b → IntervalIntegrable
      (fun x : ℝ ↦ (emA x : ℂ) * (x:ℂ) ^ (-(s+2))) volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff]
    apply hint2.mono_set
    rw [Set.uIoc_of_le hab]
    intro x hx
    rw [Set.mem_Ioi]
    exact lt_of_le_of_lt ha hx.1
  have hle : ∀ m : ℕ, (N:ℝ) ≤ (N:ℝ) + m := by
    intro m
    have : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
    linarith
  have hpart : ∀ M : ℕ,
      ∫ x in (N:ℝ)..((N:ℝ)+(M:ℝ)), ((⌊x⌋ : ℂ) + 1/2 - (x:ℂ)) * (x:ℂ) ^ (-(s+1))
        = (s+1) * ∫ x in (N:ℝ)..((N:ℝ)+(M:ℝ)), (emA x : ℂ) * (x:ℂ) ^ (-(s+2)) := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      have hcast : ((m+1 : ℕ):ℝ) = (m:ℝ) + 1 := by push_cast; ring
      rw [hcast, show (N:ℝ) + ((m:ℝ)+1) = ((N:ℝ)+(m:ℝ)) + 1 by ring]
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hii1 (N:ℝ) ((N:ℝ)+m) (le_refl _) (hle m))
        (hii1 ((N:ℝ)+m) (((N:ℝ)+m)+1) (hle m) (by linarith))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hii2 (N:ℝ) ((N:ℝ)+m) (le_refl _) (hle m))
        (hii2 ((N:ℝ)+m) (((N:ℝ)+m)+1) (hle m) (by linarith))
      rw [← hsplit1, ← hsplit2]
      have hnm : ((N + m : ℕ):ℝ) = (N:ℝ) + (m:ℝ) := by push_cast; ring
      have hibp := interval_ibp (n := N + m) (by omega) hs1
      rw [hnm] at hibp
      rw [ih, hibp]
      ring
  have htendb : Filter.Tendsto (fun M : ℕ ↦ (N:ℝ) + (M:ℝ)) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_add_const_left
    exact tendsto_natCast_atTop_atTop
  have htend1 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N:ℝ) hint1 htendb
  have htend2 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N:ℝ) hint2 htendb
  have htend2' := htend2.const_mul (s+1)
  have htend1' : Filter.Tendsto
      (fun M : ℕ ↦ (s+1) * ∫ x in (N:ℝ)..((N:ℝ)+(M:ℝ)), (emA x : ℂ) * (x:ℂ) ^ (-(s+2)))
      Filter.atTop
      (nhds (∫ x in Ioi (N:ℝ), ((⌊x⌋ : ℂ) + 1/2 - (x:ℂ)) * (x:ℂ) ^ (-(s+1)))) := by
    apply htend1.congr
    intro M
    exact hpart M
  exact tendsto_nhds_unique htend1' htend2'


/-- **The continued Euler–Maclaurin form**: every piece converges
absolutely on `re s > −1`. -/
noncomputable def zeta1 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range N, 1 / ((n:ℂ) + 1) ^ s)
    + (- (N:ℂ) ^ (1 - s)) / (1 - s) + (- (N:ℂ) ^ (-s)) / 2
    + s * ((s+1) * ∫ x in Ioi (N:ℝ), (emA x : ℂ) * (x:ℂ) ^ (-(s+2)))

/-- On `re s > 0` the continued form agrees with `ζ`. -/
theorem zeta1_eq_zeta {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zeta1 N s = riemannZeta s := by
  rw [← Zeta0EqZeta Npos hs hs1, zeta1, riemannZeta0]
  have h2 : ∫ x in Ioi (N:ℝ), ((⌊x⌋:ℂ) + 1/2 - (x:ℂ)) / (x:ℂ) ^ (s+1)
      = ∫ x in Ioi (N:ℝ), ((⌊x⌋:ℂ) + 1/2 - (x:ℂ)) * (x:ℂ) ^ (-(s+1)) := by
    congr 1
    funext x
    rw [div_cpow_eq_cpow_neg]
  have hsum : (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s)
      = ∑ n ∈ Finset.range N, 1 / ((n:ℂ) + 1) ^ s := by
    rw [Finset.sum_range_succ']
    have h0 : (1:ℂ) / (0:ℂ) ^ s = 0 := by
      rw [Complex.zero_cpow (by
        intro h
        rw [h] at hs
        simp at hs)]
      simp
    push_cast
    rw [h0, add_zero]
  rw [hsum, h2, tail_ibp Npos hs]

/-- The tail integral is differentiable in `s` on `re s > −1`: it is a
Mellin transform of a bounded function vanishing near `0`. -/
theorem tail_differentiableAt {N : ℕ} (Npos : 0 < N) {z : ℂ} (hz : -1 < z.re) :
    DifferentiableAt ℂ
      (fun w : ℂ ↦ ∫ x in Ioi (N:ℝ), (emA x : ℂ) * (x:ℂ) ^ (-(w+2))) z := by
  classical
  have hN0 : (0:ℝ) < (N:ℝ) := by exact_mod_cast Npos
  set f : ℝ → ℂ := (Ioi (N:ℝ)).indicator (fun t ↦ (emA t : ℂ)) with hfd
  have hfmeas : AEStronglyMeasurable f volume := by
    apply Measurable.aestronglyMeasurable
    rw [hfd]
    apply Measurable.indicator ?_ measurableSet_Ioi
    apply Measurable.comp Complex.measurable_ofReal
    exact ((measurable_fract.fun_sub (measurable_fract.pow_const 2)).div_const 2)
  have hfbound : ∀ t : ℝ, ‖f t‖ ≤ 1/8 := by
    intro t
    rw [hfd]
    by_cases ht : t ∈ Ioi (N:ℝ)
    · rw [Set.indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (emA_nonneg t)]
      exact emA_le t
    · rw [Set.indicator_of_notMem ht]
      norm_num
  have hfun : (fun w : ℂ ↦ ∫ x in Ioi (N:ℝ), (emA x : ℂ) * (x:ℂ) ^ (-(w+2)))
      = fun w ↦ mellin f (-w - 1) := by
    funext w
    rw [mellin]
    have h1 : ∀ t : ℝ, (t:ℂ) ^ ((-w - 1) - 1) • f t
        = (Ioi (N:ℝ)).indicator (fun t ↦ (emA t : ℂ) * (t:ℂ) ^ (-(w+2))) t := by
      intro t
      rw [hfd]
      by_cases ht : t ∈ Ioi (N:ℝ)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul]
        have h3 : ((-w - 1) - 1 : ℂ) = -(w+2) := by ring
        rw [h3]
        ring
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun t ↦ h1 t)),
      MeasureTheory.setIntegral_indicator measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_right hN0.le]
  rw [hfun]
  have hcomp : (fun w : ℂ ↦ mellin f (-w - 1))
      = (mellin f) ∘ (fun w : ℂ ↦ -w - 1) := rfl
  rw [hcomp]
  apply DifferentiableAt.comp
  · apply mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-z - 1).re - 1)
    · apply LocallyIntegrableOn.mono
        ((MeasureTheory.locallyIntegrable_const ((1:ℝ)/8)).locallyIntegrableOn (Ioi 0))
        hfmeas
      apply Filter.Eventually.of_forall
      intro t
      have h4 := hfbound t
      rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/8)]
      exact h4
    · apply Asymptotics.IsBigO.of_bound (1/8)
      apply Filter.Eventually.of_forall
      intro t
      rw [neg_zero, Real.rpow_zero]
      simpa using hfbound t
    · simp
      linarith
    · have hev : ∀ᶠ t in nhdsWithin 0 (Ioi (0:ℝ)), f t = 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hN0)] with t ht
        rw [hfd, Set.indicator_of_notMem]
        intro hcon
        rw [Set.mem_Ioi] at hcon
        rw [Set.mem_Iio] at ht
        linarith
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [hev] with t ht
      rw [ht]
      simp
    · simp
  · fun_prop

/-- The strip on which the continued form lives. -/
def stripRegion : Set ℂ := {s : ℂ | -1 < s.re ∧ s ≠ 1}

/-- The strip region `{s | −1 < Re s ∧ s ≠ 1}` is open. -/
theorem isOpen_stripRegion : IsOpen stripRegion := by
  have h : stripRegion = {s : ℂ | -1 < s.re} ∩ {(1:ℂ)}ᶜ := by
    ext s
    simp [stripRegion]
  rw [h]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton

/-- The strip region `{s | −1 < Re s ∧ s ≠ 1}` is preconnected. -/
theorem preconnected_stripRegion : IsPreconnected stripRegion := by
  have hA : IsPreconnected {s : ℂ | -1 < s.re ∧ 0 < s.im} := by
    rw [Set.ofPred_and]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)).isPreconnected
  have hB : IsPreconnected {s : ℂ | -1 < s.re ∧ s.im < 0} := by
    rw [Set.ofPred_and]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have hC : IsPreconnected {s : ℂ | -1 < s.re ∧ s.re < 1} := by
    rw [Set.ofPred_and]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have hD : IsPreconnected {s : ℂ | 1 < s.re} :=
    (convex_halfSpace_re_gt _).isPreconnected
  have hS1 : IsPreconnected
      ({s : ℂ | -1 < s.re ∧ 0 < s.im} ∪ {s : ℂ | -1 < s.re ∧ s.re < 1}) :=
    IsPreconnected.union (⟨0, 1⟩ : ℂ)
      ⟨show (-1:ℝ) < 0 by norm_num, show (0:ℝ) < 1 by norm_num⟩
      ⟨show (-1:ℝ) < 0 by norm_num, show (0:ℝ) < 1 by norm_num⟩ hA hC
  have hS2 : IsPreconnected
      (({s : ℂ | -1 < s.re ∧ 0 < s.im} ∪ {s : ℂ | -1 < s.re ∧ s.re < 1})
        ∪ {s : ℂ | -1 < s.re ∧ s.im < 0}) :=
    IsPreconnected.union (⟨0, -1⟩ : ℂ)
      (Or.inr ⟨show (-1:ℝ) < 0 by norm_num, show (0:ℝ) < 1 by norm_num⟩)
      ⟨show (-1:ℝ) < 0 by norm_num, show (-1:ℝ) < 0 by norm_num⟩ hS1 hB
  have hS3 : IsPreconnected
      ((({s : ℂ | -1 < s.re ∧ 0 < s.im} ∪ {s : ℂ | -1 < s.re ∧ s.re < 1})
        ∪ {s : ℂ | -1 < s.re ∧ s.im < 0}) ∪ {s : ℂ | 1 < s.re}) :=
    IsPreconnected.union (⟨2, 1⟩ : ℂ)
      (Or.inl (Or.inl ⟨show (-1:ℝ) < 2 by norm_num, show (0:ℝ) < 1 by norm_num⟩))
      (show (1:ℝ) < 2 by norm_num) hS2 hD
  have hcover : stripRegion
      = (({s : ℂ | -1 < s.re ∧ 0 < s.im} ∪ {s : ℂ | -1 < s.re ∧ s.re < 1})
        ∪ {s : ℂ | -1 < s.re ∧ s.im < 0}) ∪ {s : ℂ | 1 < s.re} := by
    ext s
    constructor
    · rintro ⟨hre, hne⟩
      rcases lt_trichotomy s.im 0 with him | him | him
      · exact Or.inl (Or.inr ⟨hre, him⟩)
      · have hre1 : s.re ≠ 1 := by
          intro h1
          exact hne (Complex.ext (by rw [h1, Complex.one_re]) (by rw [him, Complex.one_im]))
        rcases lt_or_gt_of_ne hre1 with h | h
        · exact Or.inl (Or.inl (Or.inr ⟨hre, h⟩))
        · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inl ⟨hre, him⟩))
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h)
      · exact ⟨h1, fun he ↦ by rw [he] at h2; simp at h2⟩
      · exact ⟨h1, fun he ↦ by rw [he] at h2; simp at h2⟩
      · exact ⟨h1, fun he ↦ by rw [he] at h2; simp at h2⟩
      · exact ⟨lt_trans (show (-1:ℝ) < 1 by norm_num) h,
          fun he ↦ by rw [he] at h; simp at h⟩
  rw [hcover]
  exact hS3

/-- `zeta1` is analytic on the strip. -/
theorem zeta1_analyticOnNhd {N : ℕ} (Npos : 0 < N) :
    AnalyticOnNhd ℂ (zeta1 N) stripRegion := by
  apply DifferentiableOn.analyticOnNhd ?_ isOpen_stripRegion
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  obtain ⟨hre, hne⟩ := hs
  have hNne : (N:ℂ) ≠ 0 := by
    exact_mod_cast Npos.ne'
  have h1s : (1:ℂ) - s ≠ 0 := by
    intro h
    exact hne (by linear_combination -h)
  apply DifferentiableAt.add
  apply DifferentiableAt.add
  apply DifferentiableAt.add
  · apply DifferentiableAt.fun_sum
    intro n _
    have hn1 : ((n:ℂ) + 1) ≠ 0 := by
      intro h
      have h2 := congrArg Complex.re h
      simp at h2
      have h3 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
      linarith
    have h4 : (fun s : ℂ ↦ 1 / ((n:ℂ) + 1) ^ s)
        = fun s : ℂ ↦ ((n:ℂ) + 1) ^ (-s) := by
      funext w
      rw [one_div_cpow_eq_cpow_neg]
    rw [h4]
    exact (differentiable_neg.const_cpow (Or.inl hn1)).differentiableAt
  · apply DifferentiableAt.div
    · exact ((differentiable_const _).sub differentiable_id).const_cpow
        (Or.inl hNne) |>.neg.differentiableAt
    · fun_prop
    · exact h1s
  · apply DifferentiableAt.div_const
    exact (differentiable_neg.const_cpow (Or.inl hNne)).neg.differentiableAt
  · apply DifferentiableAt.mul differentiableAt_id
    apply DifferentiableAt.mul (by fun_prop)
    exact tail_differentiableAt Npos hre

/-- **The continuation**: `zeta1 = ζ` on the whole strip. -/
theorem zeta1_eq_zeta_strip {N : ℕ} (Npos : 0 < N) :
    Set.EqOn (zeta1 N) riemannZeta stripRegion := by
  have hζ : AnalyticOnNhd ℂ riemannZeta stripRegion :=
    DifferentiableOn.analyticOnNhd
      (fun _ hs ↦ (differentiableAt_riemannZeta hs.2).differentiableWithinAt)
      isOpen_stripRegion
  have hdiff : AnalyticOnNhd ℂ (fun s ↦ zeta1 N s - riemannZeta s) stripRegion :=
    (zeta1_analyticOnNhd Npos).sub hζ
  have h2mem : (2:ℂ) ∈ stripRegion := ⟨by norm_num, by norm_num⟩
  have hev : (fun s ↦ zeta1 N s - riemannZeta s) =ᶠ[nhds 2] 0 := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (2:ℂ) ∈ {s : ℂ | 1 < s.re} by norm_num)] with s hs
    have hs1 : s ≠ 1 := by
      intro h
      rw [h] at hs
      simp at hs
    have h3 := zeta1_eq_zeta Npos (by
      have : (1:ℝ) < s.re := hs
      linarith) hs1
    show zeta1 N s - riemannZeta s = 0
    rw [h3]
    ring
  have hzero := hdiff.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    preconnected_stripRegion h2mem hev
  intro s hs
  have h4 := hzero hs
  have h5 : zeta1 N s - riemannZeta s = 0 := h4
  linear_combination h5

/-- Crude norm bound for the tail integral: `(1/4)·N^(−σ−1)`. -/
theorem tail_norm_le {N : ℕ} (Npos : 0 < N) {s : ℂ} (hσ : -1/2 ≤ s.re) :
    ‖∫ x in Ioi (N:ℝ), (emA x : ℂ) * (x:ℂ) ^ (-(s+2))‖
      ≤ (1/4) * (N:ℝ) ^ (-s.re - 1) := by
  have hN0 : (0:ℝ) < (N:ℝ) := by exact_mod_cast Npos
  have hlt : -s.re - 2 < -1 := by linarith
  have hdom : IntegrableOn (fun x : ℝ ↦ (1/8) * x ^ (-s.re - 2)) (Ioi (N:ℝ)) := by
    apply Integrable.const_mul
    exact integrableOn_Ioi_rpow_of_lt hlt hN0
  calc ‖∫ x in Ioi (N:ℝ), (emA x : ℂ) * (x:ℂ) ^ (-(s+2))‖
      ≤ ∫ x in Ioi (N:ℝ), ‖(emA x : ℂ) * (x:ℂ) ^ (-(s+2))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi (N:ℝ), (1/8) * x ^ (-s.re - 2) := by
        apply MeasureTheory.integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun x ↦ norm_nonneg _)
        · exact hdom
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
          rw [Set.mem_Ioi] at hx
          have hx0 : 0 < x := lt_of_le_of_lt hN0.le hx
          rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
          have h1 : |emA x| = emA x := abs_of_nonneg (emA_nonneg x)
          rw [Real.norm_eq_abs, h1]
          have h2 : (-(s+2)).re = -s.re - 2 := by
            simp
            ring
          rw [h2]
          have h3 : (0:ℝ) ≤ x ^ (-s.re - 2) := Real.rpow_nonneg hx0.le _
          nlinarith [emA_le x]
    _ = (1/8) * ∫ x in Ioi (N:ℝ), x ^ (-s.re - 2) := by
        rw [MeasureTheory.integral_const_mul]
    _ = (1/8) * (-(N:ℝ) ^ ((-s.re - 2) + 1) / ((-s.re - 2) + 1)) := by
        rw [integral_Ioi_rpow_of_lt hlt hN0]
    _ ≤ (1/4) * (N:ℝ) ^ (-s.re - 1) := by
        have h4 : (0:ℝ) < s.re + 1 := by linarith
        have h5 : (0:ℝ) ≤ (N:ℝ) ^ (-s.re - 1) := Real.rpow_nonneg hN0.le _
        have h7 : ((-s.re - 2) + 1 : ℝ) = -s.re - 1 := by ring
        rw [h7]
        have h8 : -(N:ℝ) ^ (-s.re - 1) / (-s.re - 1)
            = (N:ℝ) ^ (-s.re - 1) * (1/(s.re + 1)) := by
          rw [show (-s.re - 1 : ℝ) = -(s.re + 1) by ring, div_neg, neg_div, neg_neg]
          ring
        rw [h8]
        have h6 : (1:ℝ)/(s.re + 1) ≤ 2 := by
          rw [div_le_iff₀ h4]
          linarith
        calc (1/8) * ((N:ℝ) ^ (-s.re - 1) * (1/(s.re + 1)))
            ≤ (1/8) * ((N:ℝ) ^ (-s.re - 1) * 2) := by
              apply mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact mul_le_mul_of_nonneg_left h6 h5
          _ = (1/4) * (N:ℝ) ^ (-s.re - 1) := by ring

/-- Crude bound for the shifted finite sum: `N·N^(1/2)`. -/
theorem sum_norm_le {N : ℕ} {s : ℂ} (hσ : -1/2 ≤ s.re) (hN : 1 ≤ N) :
    ‖∑ n ∈ Finset.range N, 1 / ((n:ℂ) + 1) ^ s‖
      ≤ (N:ℝ) * (N:ℝ) ^ ((1:ℝ)/2) := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  calc ‖∑ n ∈ Finset.range N, 1 / ((n:ℂ) + 1) ^ s‖
      ≤ ∑ n ∈ Finset.range N, ‖1 / ((n:ℂ) + 1) ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.range N, (N:ℝ) ^ ((1:ℝ)/2) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_range] at hn
        have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
        have hcast : ((n:ℂ) + 1) = ((((n:ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
        rw [norm_div, norm_one, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hn1]
        rw [show (1:ℝ) / ((n:ℝ)+1) ^ s.re = ((n:ℝ)+1) ^ (-s.re) by
          rw [Real.rpow_neg hn1.le]
          ring]
        calc ((n:ℝ)+1) ^ (-s.re)
            ≤ ((n:ℝ)+1) ^ ((1:ℝ)/2) := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith)
              linarith
          _ ≤ (N:ℝ) ^ ((1:ℝ)/2) := by
              apply Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
              have h9 : (n:ℝ) + 1 ≤ (N:ℝ) := by exact_mod_cast hn
              linarith
    _ = (N:ℝ) * (N:ℝ) ^ ((1:ℝ)/2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Polynomial growth of `ζ` on the strip** — crude and explicit:
`‖ζ(σ+it)‖ ≤ 15·t²` on `σ ∈ [−1/2, 4]`, `|t| ≥ 2`. -/
theorem zeta_growth_strip {s : ℂ} (hσ1 : -1/2 ≤ s.re) (hσ2 : s.re ≤ 4)
    (ht : 2 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 15 * |s.im| ^ 2 := by
  set N : ℕ := ⌊|s.im|⌋₊ with hNd
  have hN2 : (2:ℕ) ≤ N := Nat.le_floor (by exact_mod_cast ht)
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hN0 : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos
  have hN1' : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
  have hNt : (N:ℝ) ≤ |s.im| := Nat.floor_le (abs_nonneg _)
  have ht1 : (1:ℝ) ≤ |s.im| := by linarith
  have ht0 : (0:ℝ) < |s.im| := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at ht
    simp at ht
    linarith
  have hmem : s ∈ stripRegion := ⟨by linarith, hs1⟩
  rw [← zeta1_eq_zeta_strip hNpos hmem, zeta1]
  have hcastN : ((N:ℕ):ℂ) = (((N:ℝ)):ℂ) := by push_cast; ring
  have hhalf_le : |s.im| ^ ((1:ℝ)/2) ≤ |s.im| := by
    calc |s.im| ^ ((1:ℝ)/2) ≤ |s.im| ^ ((1:ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      _ = |s.im| := Real.rpow_one _
  have hb1 : ‖∑ n ∈ Finset.range N, 1 / ((n:ℂ) + 1) ^ s‖ ≤ |s.im| ^ 2 := by
    calc ‖∑ n ∈ Finset.range N, 1 / ((n:ℂ) + 1) ^ s‖
        ≤ (N:ℝ) * (N:ℝ) ^ ((1:ℝ)/2) := sum_norm_le hσ1 hN1
      _ ≤ |s.im| * |s.im| ^ ((1:ℝ)/2) := by
          apply mul_le_mul hNt ?_ (by positivity) (abs_nonneg _)
          exact Real.rpow_le_rpow hN0.le hNt (by norm_num)
      _ ≤ |s.im| * |s.im| := mul_le_mul_of_nonneg_left hhalf_le (abs_nonneg _)
      _ = |s.im| ^ 2 := by ring
  have hb2 : ‖(- (N:ℂ) ^ (1 - s)) / (1 - s)‖ ≤ |s.im| ^ 2 := by
    rw [norm_div, norm_neg, hcastN, Complex.norm_cpow_eq_rpow_re_of_pos hN0]
    have h1 : (1 - s).re = 1 - s.re := by simp
    rw [h1]
    have h2 : |s.im| ≤ ‖1 - s‖ := by
      have h3 := Complex.abs_im_le_norm (1 - s)
      have h4 : (1 - s).im = -s.im := by simp
      rw [h4, abs_neg] at h3
      exact h3
    have h6 : (0:ℝ) < ‖1 - s‖ := lt_of_lt_of_le ht0 h2
    rw [div_le_iff₀ h6]
    calc (N:ℝ) ^ (1 - s.re)
        ≤ |s.im| ^ ((3:ℝ)/2) := by
          calc (N:ℝ) ^ (1 - s.re) ≤ (N:ℝ) ^ ((3:ℝ)/2) :=
                Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
            _ ≤ |s.im| ^ ((3:ℝ)/2) := Real.rpow_le_rpow hN0.le hNt (by norm_num)
      _ = |s.im| ^ ((1:ℝ)/2) * |s.im| := by
          rw [show (3:ℝ)/2 = 1/2 + 1 by norm_num, Real.rpow_add ht0, Real.rpow_one]
      _ ≤ |s.im| ^ ((1:ℝ)/2) * ‖1 - s‖ :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ |s.im| ^ 2 * ‖1 - s‖ := by
          apply mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc |s.im| ^ ((1:ℝ)/2) ≤ |s.im| := hhalf_le
            _ ≤ |s.im| ^ 2 := by nlinarith
  have hb3 : ‖(- (N:ℂ) ^ (-s)) / 2‖ ≤ |s.im| ^ 2 := by
    rw [norm_div, norm_neg, hcastN, Complex.norm_cpow_eq_rpow_re_of_pos hN0]
    have h1 : (-s).re = -s.re := by simp
    rw [h1]
    have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h2]
    have h3 : (N:ℝ) ^ (-s.re) ≤ |s.im| := by
      calc (N:ℝ) ^ (-s.re) ≤ (N:ℝ) ^ ((1:ℝ)/2) :=
            Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
        _ ≤ |s.im| ^ ((1:ℝ)/2) := Real.rpow_le_rpow hN0.le hNt (by norm_num)
        _ ≤ |s.im| := hhalf_le
    have h4 : (0:ℝ) ≤ (N:ℝ) ^ (-s.re) := Real.rpow_nonneg hN0.le _
    nlinarith
  have hb4 : ‖s * ((s+1) * ∫ x in Ioi (N:ℝ), (emA x : ℂ) * (x:ℂ) ^ (-(s+2)))‖
      ≤ 12 * |s.im| ^ 2 := by
    rw [norm_mul, norm_mul]
    have hnorm_s : ‖s‖ ≤ 4 + |s.im| := by
      rw [Complex.norm_def]
      calc Real.sqrt (Complex.normSq s) ≤ Real.sqrt ((4 + |s.im|)^2) := by
            apply Real.sqrt_le_sqrt
            rw [Complex.normSq_apply]
            nlinarith [sq_abs s.im, abs_nonneg s.im]
        _ = 4 + |s.im| := Real.sqrt_sq (by positivity)
    have hnorm_s1 : ‖s + 1‖ ≤ 5 + |s.im| := by
      rw [Complex.norm_def]
      calc Real.sqrt (Complex.normSq (s+1)) ≤ Real.sqrt ((5 + |s.im|)^2) := by
            apply Real.sqrt_le_sqrt
            rw [Complex.normSq_apply]
            simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
              add_zero]
            nlinarith [sq_abs s.im, abs_nonneg s.im]
        _ = 5 + |s.im| := Real.sqrt_sq (by positivity)
    have h1 := tail_norm_le hNpos hσ1
    have h2 : (N:ℝ) ^ (-s.re - 1) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hN1'
      linarith
    have h3 : ‖∫ x in Ioi (N:ℝ), (emA x : ℂ) * (x:ℂ) ^ (-(s+2))‖ ≤ 1/4 := by
      calc ‖∫ x in Ioi (N:ℝ), (emA x : ℂ) * (x:ℂ) ^ (-(s+2))‖
          ≤ (1/4) * (N:ℝ) ^ (-s.re - 1) := h1
        _ ≤ 1/4 := by nlinarith [Real.rpow_nonneg hN0.le (-s.re - 1)]
    have h4 : ‖s‖ ≤ 3 * |s.im| := le_trans hnorm_s (by linarith)
    have h5 : ‖s + 1‖ ≤ 4 * |s.im| := le_trans hnorm_s1 (by linarith)
    calc ‖s‖ * (‖s + 1‖ * ‖∫ x in Ioi (N:ℝ), (emA x : ℂ) * (x:ℂ) ^ (-(s+2))‖)
        ≤ (3 * |s.im|) * ((4 * |s.im|) * (1/4)) := by
          apply mul_le_mul h4 ?_ (by positivity) (by positivity)
          apply mul_le_mul h5 h3 (norm_nonneg _) (by positivity)
      _ = 3 * |s.im| ^ 2 := by ring
      _ ≤ 12 * |s.im| ^ 2 := by nlinarith
  calc ‖(∑ n ∈ Finset.range N, 1 / ((n:ℂ) + 1) ^ s)
        + (- (N:ℂ) ^ (1 - s)) / (1 - s) + (- (N:ℂ) ^ (-s)) / 2
        + s * ((s+1) * ∫ x in Ioi (N:ℝ), (emA x : ℂ) * (x:ℂ) ^ (-(s+2)))‖
      ≤ ‖∑ n ∈ Finset.range N, 1 / ((n:ℂ) + 1) ^ s‖
        + ‖(- (N:ℂ) ^ (1 - s)) / (1 - s)‖ + ‖(- (N:ℂ) ^ (-s)) / 2‖
        + ‖s * ((s+1) * ∫ x in Ioi (N:ℝ), (emA x : ℂ) * (x:ℂ) ^ (-(s+2)))‖ :=
        norm_add₄_le
    _ ≤ |s.im| ^ 2 + |s.im| ^ 2 + |s.im| ^ 2 + 12 * |s.im| ^ 2 := by
        have := hb1
        have := hb2
        have := hb3
        have := hb4
        linarith
    _ = 15 * |s.im| ^ 2 := by ring

/-- `(s−1)²·ζ` is analytic everywhere. -/
theorem sq_mul_zeta_analytic (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)^2 * riemannZeta z) s := by
  by_cases hs : s = 1
  · rw [hs]
    exact ContourShift.sq_mul_zeta_analyticAt_one
  · exact ((analyticAt_id.fun_sub analyticAt_const).fun_pow 2).fun_mul
      (ContourShift.zeta_analyticAt hs)

/-- **The Landau-ball input**: `(s−1)²·ζ` bounded on the band
`re ∈ [−1/2, 4]` by a power of the height — explicit for `|im| ≥ 2`,
an existential constant absorbing the compact patch below. -/
theorem sq_zeta_band_bound : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1/2 ≤ s.re → s.re ≤ 4 →
    ‖(s - 1)^2 * riemannZeta s‖ ≤ C * (2 + |s.im|) ^ 4 := by
  classical
  set K : Set ℂ := Set.Icc (-1/2 : ℝ) 4 ×ℂ Set.Icc (-2 : ℝ) 2 with hKd
  have hKcompact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn (fun z : ℂ ↦ (z - 1)^2 * riemannZeta z) K := by
    intro z _
    exact ((sq_mul_zeta_analytic z).continuousAt).continuousWithinAt
  obtain ⟨CK, hCK⟩ := hKcompact.exists_bound_of_continuousOn hcont
  refine ⟨max 135 CK + 1, by positivity, ?_⟩
  intro s hσ1 hσ2
  have hpow1 : (1:ℝ) ≤ (2 + |s.im|) ^ 4 := by
    have h0 : (0:ℝ) ≤ |s.im| := abs_nonneg _
    have h1 : (1:ℝ) ≤ 2 + |s.im| := by linarith
    calc (1:ℝ) = 1 ^ 4 := by norm_num
      _ ≤ (2 + |s.im|) ^ 4 := by
        apply pow_le_pow_left₀ (by norm_num) h1
  by_cases ht : 2 ≤ |s.im|
  · -- growth regime
    have hζ := zeta_growth_strip hσ1 hσ2 ht
    have hs1 : ‖s - 1‖ ≤ 5 + |s.im| := by
      rw [Complex.norm_def]
      calc Real.sqrt (Complex.normSq (s - 1))
          ≤ Real.sqrt ((5 + |s.im|)^2) := by
            apply Real.sqrt_le_sqrt
            rw [Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
              sub_zero]
            nlinarith [sq_abs s.im, abs_nonneg s.im]
        _ = 5 + |s.im| := Real.sqrt_sq (by positivity)
    have h6 : (5:ℝ) + |s.im| ≤ 3 * (2 + |s.im|) := by
      have := abs_nonneg s.im
      linarith
    have h7 : |s.im| ≤ 2 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖(s - 1)^2 * riemannZeta s‖
        = ‖s - 1‖^2 * ‖riemannZeta s‖ := by
          rw [norm_mul, norm_pow]
      _ ≤ (3 * (2 + |s.im|))^2 * (15 * |s.im|^2) := by
          apply mul_le_mul ?_ hζ (norm_nonneg _) (by positivity)
          apply pow_le_pow_left₀ (norm_nonneg _)
          exact le_trans hs1 h6
      _ ≤ (3 * (2 + |s.im|))^2 * (15 * (2 + |s.im|)^2) := by
          apply mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h8 : |s.im|^2 ≤ (2 + |s.im|)^2 := by
            apply pow_le_pow_left₀ (abs_nonneg _) h7
          linarith
      _ = 135 * (2 + |s.im|) ^ 4 := by ring
      _ ≤ (max 135 CK + 1) * (2 + |s.im|) ^ 4 := by
          apply mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := le_max_left (135:ℝ) CK
          linarith
  · -- compact regime
    push Not at ht
    have hmem : s ∈ K := by
      rw [hKd, Complex.mem_reProdIm]
      rw [abs_lt] at ht
      exact ⟨⟨hσ1, hσ2⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have h9 := hCK s hmem
    have h10 : CK ≤ max 135 CK := le_max_right _ _
    calc ‖(s - 1)^2 * riemannZeta s‖ ≤ CK := h9
      _ ≤ (max 135 CK + 1) * 1 := by linarith
      _ ≤ (max 135 CK + 1) * (2 + |s.im|) ^ 4 := by
          apply mul_le_mul_of_nonneg_left hpow1
          have := le_max_left (135:ℝ) CK
          linarith

/-- info: 'ZetaGrowth.sq_zeta_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sq_zeta_band_bound

/-- info: 'ZetaGrowth.zeta_growth_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeta_growth_strip

/-- info: 'ZetaGrowth.zeta1_eq_zeta_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeta1_eq_zeta_strip

/-- info: 'ZetaGrowth.zeta1_eq_zeta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeta1_eq_zeta

/-- info: 'ZetaGrowth.tail_differentiableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tail_differentiableAt

/-- info: 'ZetaGrowth.tail_ibp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tail_ibp

/-- info: 'ZetaGrowth.interval_ibp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interval_ibp

/-- info: 'ZetaGrowth.integrable_emA_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integrable_emA_tail

end ZetaGrowth
