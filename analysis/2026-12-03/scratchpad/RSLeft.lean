import RSPieces
import RSMellin

/-!
RSLeft — the frequencies left of the cut: the mirror term, the cut integrals and the tails.

For a frequency `k` whose stationary point `c/k` lies right of the cut `x`, the Poisson term over `[x, A]` is the
whole Gamma integral over `[0, A]` (which carries the mirror term `Γℝ(1−s)/Γℝ(s)·k^(s−1)`) less the cut integral
over `[0, x]`. At a half-integer `A` the two boundary terms of the Gamma integrals cancel; what is left at `A` is a
tail of size `‖s‖ A^(−3/2)/k²`.

  kern_eq_e      the Gamma kernel at rate `±2πk i` is `t^(−s) e(∓kt)`
  mirror_split   `P_k + N_k = mirror − tail − (cut integrals)`, exactly
-/

namespace RSLeft

open Real Complex MeasureTheory Set Filter Topology ZetaAppendix RSOsc RSPieces RSMellin

noncomputable section

theorem kern_eq_e (s : ℂ) (k t : ℝ) :
    kern (1 - s) (((2 * π * k : ℝ) : ℂ) * I) t = (t : ℂ) ^ (-s) * ZetaAppendix.e ((-k) * t) := by
  unfold kern ZetaAppendix.e
  rw [show (1 - s - 1 : ℂ) = -s by ring]
  congr 2
  push_cast; ring

theorem kern_eq_e' (s : ℂ) (k t : ℝ) :
    kern (1 - s) (((-(2 * π * k) : ℝ) : ℂ) * I) t = (t : ℂ) ^ (-s) * ZetaAppendix.e (k * t) := by
  unfold kern ZetaAppendix.e
  rw [show (1 - s - 1 : ℂ) = -s by ring]
  congr 2
  push_cast; ring

/-- `t^(−s) e(νt)` is integrable on `[0, b]` when `Re s < 1`. -/
theorem intervalIntegrable_cpow_e {s : ℂ} (hs1 : s.re < 1) (ν : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-s) * ZetaAppendix.e (ν * t)) volume 0 b := by
  have hg : IntervalIntegrable (fun t : ℝ => t ^ (-s.re)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  refine hg.mono_fun' ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s) * ZetaAppendix.e (ν * t)) (Ioi 0) := by
      intro t ht
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.mul
      · exact (continuousAt_cpow_const (Or.inl (by simpa using ht))).comp continuous_ofReal.continuousAt
      · exact (continuous_e.comp (continuous_const.mul continuous_id)).continuousAt
    rw [uIoc_of_le hb]
    exact (hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le hb]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, norm_e, mul_one, norm_cpow_eq_rpow_re_of_pos ht.1]
    simp

/-- **The mirror split, exactly.** For `0 < Re s < 1`, `k ≥ 1`, `0 < x < A` with `A` a half-integer, the two
Poisson integrals of frequency `k` over `[x, A]` are the mirror term less the tails at `A` less the two cut
integrals over `[0, x]`. -/
theorem mirror_split {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) {k : ℕ} (hk : 1 ≤ k) {x A : ℝ}
    (hx : 0 < x) (hxA : x < A) (hAh : A.IsHalfInteger) :
    (∫ t in x..A, (t : ℂ) ^ (-s) * ZetaAppendix.e ((k : ℝ) * t))
      + (∫ t in x..A, (t : ℂ) ^ (-s) * ZetaAppendix.e ((-(k : ℝ)) * t))
    = Gammaℝ (1 - s) / Gammaℝ s * (k : ℂ) ^ (s - 1)
      - ((1 - s - 1) / ((2 * π * k : ℝ) * I) * (∫ t in Ioi A, (t : ℂ) ^ (1 - s - 1 - 1)
            * exp (-((2 * π * k : ℝ) * I * t)))
        + (1 - s - 1) / (((-(2 * π * k)) : ℝ) * I) * (∫ t in Ioi A, (t : ℂ) ^ (1 - s - 1 - 1)
            * exp (-(((-(2 * π * k)) : ℝ) * I * t))))
      - ((∫ t in (0 : ℝ)..x, (t : ℂ) ^ (-s) * ZetaAppendix.e ((k : ℝ) * t))
        + (∫ t in (0 : ℝ)..x, (t : ℂ) ^ (-s) * ZetaAppendix.e ((-(k : ℝ)) * t))) := by
  have hA0 : 0 < A := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hκ : (2 * π * k : ℝ) ≠ 0 := by positivity
  have hκ' : (-(2 * π * k) : ℝ) ≠ 0 := neg_ne_zero.mpr hκ
  have ha : 0 < (1 - s).re := by simp; linarith
  have ha1 : (1 - s).re < 1 := by simp; linarith
  have hP := cut_imag ha ha1 hκ' hA0
  have hN := cut_imag ha ha1 hκ hA0
  simp only [kern_eq_e, kern_eq_e'] at hP hN
  -- split `[0, A]` at `x`
  have hsplit : ∀ ν : ℝ, (∫ t in (0 : ℝ)..A, (t : ℂ) ^ (-s) * ZetaAppendix.e (ν * t))
      = (∫ t in (0 : ℝ)..x, (t : ℂ) ^ (-s) * ZetaAppendix.e (ν * t))
        + ∫ t in x..A, (t : ℂ) ^ (-s) * ZetaAppendix.e (ν * t) := by
    intro ν
    have hiA := intervalIntegrable_cpow_e hs1 ν hA0.le
    have hix := intervalIntegrable_cpow_e hs1 ν hx.le
    rw [intervalIntegral.integral_add_adjacent_intervals hix]
    exact hix.symm.trans hiA
  rw [hsplit] at hP
  rw [hsplit] at hN
  -- the two boundary terms at the half-integer `A` cancel
  have hbd : (A : ℂ) ^ (1 - s - 1) * exp (-(((-(2 * π * k)) : ℝ) * I * A)) / (((-(2 * π * k)) : ℝ) * I)
      + (A : ℂ) ^ (1 - s - 1) * exp (-((2 * π * k : ℝ) * I * A)) / ((2 * π * k : ℝ) * I) = 0 := by
    have e1 : exp (-(((-(2 * π * k)) : ℝ) * I * A)) = ZetaAppendix.e ((k : ℝ) * A) := by
      unfold ZetaAppendix.e; congr 1; push_cast; ring
    have e2 : exp (-((2 * π * k : ℝ) * I * A)) = ZetaAppendix.e ((-(k : ℝ)) * A) := by
      unfold ZetaAppendix.e; congr 1; push_cast; ring
    rw [e1, e2, e_nat_mul_half hAh, e_neg_nat_mul_half hAh]
    have hκc : ((2 * π * k : ℝ) : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hκ) I_ne_zero
    push_cast at hκc ⊢
    field_simp
    ring
  have hmir := mirror_coeff hs hs1 hk
  -- assemble
  have key : ∀ (P0 Px N0 Nx G1 G2 B1 B2 T1 T2 R : ℂ),
      P0 + Px = G1 - (B1 + T1) → N0 + Nx = G2 - (B2 + T2) → B1 + B2 = 0 → G1 + G2 = R →
      Px + Nx = R - (T2 + T1) - (P0 + N0) := by
    intro P0 Px N0 Nx G1 G2 B1 B2 T1 T2 R h1 h2 h3 h4
    linear_combination h1 + h2 - h3 + h4
  refine (key _ _ _ _ _ _ _ _ _ _ (Gammaℝ (1 - s) / Gammaℝ s * (k : ℂ) ^ (s - 1)) hP hN hbd ?_).trans ?_
  · rw [add_comm, ← hmir]
  · ring_nf

#print axioms mirror_split

/-! ## The tails at `A` -/

/-- On the line, `t^(−s−1) e^(−κit)` is `t^(−3/2) e(−κt/(2π) − c log t)`. -/
theorem tail_integrand {s : ℂ} (hs : s.re = 1 / 2) (κ : ℝ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (1 - s - 1 - 1) * exp (-((κ : ℂ) * I * t))
      = ((t ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * ZetaAppendix.e ((-(κ / (2 * π))) * t - s.im / (2 * π) * Real.log t) := by
  rw [cpow_split_re_im t _ ht]
  have hre : (1 - s - 1 - 1).re = -(3 / 2) := by simp [hs]; norm_num
  have him : (1 - s - 1 - 1).im = -s.im := by simp
  rw [hre, him, ← ofReal_cpow ht.le, mul_assoc, ← Complex.exp_add]
  congr 1
  unfold ZetaAppendix.e
  congr 1
  push_cast
  field_simp
  ring

/-- **The tail bound.** If `|ν − c/t| ≥ m > 0` for `t ≥ A`, then `‖∫_A^∞ t^(−3/2) e(νt − c log t)‖ ≤ A^(−3/2)/(πm)`,
in the form the mirror split writes it. -/
theorem tail_norm {s : ℂ} (hs : s.re = 1 / 2) (hT : 0 ≤ s.im) {A : ℝ} (hA : 0 < A) (κ : ℝ) {m : ℝ} (hm : 0 < m)
    (hlow : ∀ t, A ≤ t → m ≤ |(-(κ / (2 * π))) - s.im / (2 * π) / t|) :
    ‖∫ t in Ioi A, (t : ℂ) ^ (1 - s - 1 - 1) * exp (-((κ : ℂ) * I * t))‖ ≤ A ^ (-(3 / 2) : ℝ) * (1 / (π * m)) := by
  set c := s.im / (2 * π) with hcdef
  have hc : 0 ≤ c := by positivity
  set ν := -(κ / (2 * π)) with hν
  have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (1 - s - 1 - 1) * exp (-((κ : ℂ) * I * t))) (Ioi A) := by
    have h := integrableOn_tail (a := 1 - s) (r := (κ : ℂ) * I) (by simp [hs]) (by simp) hA
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    ring_nf
  have hlim := intervalIntegral_tendsto_integral_Ioi A hint tendsto_id
  refine le_of_tendsto (hlim.norm) ?_
  filter_upwards [Filter.eventually_gt_atTop A] with B hB
  simp only [id]
  rw [← integral_Icc_eq_interval' hB.le]
  have hcongr : ∫ t in Icc A B, (t : ℂ) ^ (1 - s - 1 - 1) * exp (-((κ : ℂ) * I * t))
      = ∫ t in Icc A B, ((t ^ (-(3 / 2) : ℝ) : ℝ) : ℂ) * ZetaAppendix.e (ν * t - c * Real.log t) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    exact tail_integrand hs κ (lt_of_lt_of_le hA ht.1)
  rw [hcongr]
  apply amp_bound hA hB (by norm_num) _ (continuousOn_e_phase ν c hA)
  intro b hb
  rcases eq_or_lt_of_le hb.1 with h | h
  · rw [← h, intervalIntegral.integral_same, norm_zero]; positivity
  · obtain ⟨h1, h2, h3⟩ := phase_facts ν c (b := b) hA
    have hsub : ∀ t ∈ Icc A b, 0 < t := fun t ht => lt_of_lt_of_le hA ht.1
    have hmono : MonotoneOn (deriv (fun t : ℝ => ν * t - c * Real.log t)) (Icc A b) := by
      intro u hu v hv huv
      rw [h3 u hu, h3 v hv]
      have := div_le_div_of_nonneg_left hc (hsub u hu) huv
      linarith
    have hl : ∀ t ∈ Icc A b, m ≤ |deriv (fun t : ℝ => ν * t - c * Real.log t) t| := by
      intro t ht; rw [h3 t ht]; exact hlow t ht.1
    have := fd_unit h hm _ h1 h2 hmono hl
    rwa [integral_Icc_eq_interval' h.le] at this

/-- **The two tails of frequency `k`** cost at most `‖s‖ A^(−3/2) (1/k + 1/(k − c/A)) / (2π²k)`. -/
theorem tails_norm {s : ℂ} (hs : s.re = 1 / 2) (hT : 0 ≤ s.im) {A : ℝ} (hA : 0 < A) {k : ℕ} (hk : 1 ≤ k)
    (hkA : s.im / (2 * π) / A < k) :
    ‖(1 - s - 1) / ((2 * π * k : ℝ) * I) * (∫ t in Ioi A, (t : ℂ) ^ (1 - s - 1 - 1)
            * exp (-((2 * π * k : ℝ) * I * t)))
        + (1 - s - 1) / (((-(2 * π * k)) : ℝ) * I) * (∫ t in Ioi A, (t : ℂ) ^ (1 - s - 1 - 1)
            * exp (-(((-(2 * π * k)) : ℝ) * I * t)))‖
      ≤ ‖s‖ / (2 * π * k) * (A ^ (-(3 / 2) : ℝ) * (1 / (π * k))
          + A ^ (-(3 / 2) : ℝ) * (1 / (π * (k - s.im / (2 * π) / A)))) := by
  set c := s.im / (2 * π) with hcdef
  have hc : 0 ≤ c := by positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hκ : (0 : ℝ) < 2 * π * k := by positivity
  have hm2 : 0 < (k : ℝ) - c / A := by linarith
  have h1 := tail_norm hs hT hA (2 * π * k) hk0 (fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le hA ht
    have : 0 ≤ c / t := by positivity
    rw [show -((2 * π * k) / (2 * π)) = -(k : ℝ) by field_simp, abs_of_neg (by linarith)]
    linarith)
  have h2 := tail_norm hs hT hA (-(2 * π * k)) hm2 (fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le hA ht
    have hle : c / t ≤ c / A := div_le_div_of_nonneg_left hc hA ht
    rw [show -(-(2 * π * k) / (2 * π)) = (k : ℝ) by field_simp, abs_of_pos (by linarith)]
    linarith)
  have hn1 : ‖(1 - s - 1) / ((2 * π * k : ℝ) * I : ℂ)‖ = ‖s‖ / (2 * π * k) := by
    rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hκ.le]
    congr 1; rw [show (1 - s - 1 : ℂ) = -s by ring, norm_neg]
  have hn2 : ‖(1 - s - 1) / (((-(2 * π * k)) : ℝ) * I : ℂ)‖ = ‖s‖ / (2 * π * k) := by
    rw [norm_div, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos hκ]
    congr 1; rw [show (1 - s - 1 : ℂ) = -s by ring, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hn1, hn2, ← mul_add]
  gcongr

#print axioms tail_norm
#print axioms tails_norm

/-! ## The cut integrals over `[0, x]` -/

/-- On the line, `t^(−s) e(νt) = t^(−1/2) e(νt − c log t)`. -/
theorem phase_eq {s : ℂ} (hs : s.re = 1 / 2) (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (-s) * ZetaAppendix.e (ν * t)
      = ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ZetaAppendix.e (ν * t - s.im / (2 * π) * Real.log t) := by
  rw [cpow_split_re_im t _ ht]
  have hre : (-s).re = -(1 / 2) := by simp [hs]
  have him : (-s).im = -s.im := by simp
  rw [hre, him, ← ofReal_cpow ht.le, mul_assoc]
  congr 1
  unfold ZetaAppendix.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- The piece next to `0`: `‖∫_0^ε t^(−s) e(νt)‖ ≤ 2 ε^(1/2)`. -/
theorem norm_integral_zero_eps {s : ℂ} (hs : s.re = 1 / 2) (ν : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖∫ t in (0 : ℝ)..ε, (t : ℂ) ^ (-s) * ZetaAppendix.e (ν * t)‖ ≤ 2 * ε ^ (1 / 2 : ℝ) := by
  have hg : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 ε :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h := intervalIntegral.norm_integral_le_of_norm_le hε (f := fun t : ℝ => (t : ℂ) ^ (-s) * ZetaAppendix.e (ν * t))
    (g := fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (Filter.Eventually.of_forall fun t ht => by
      rw [norm_mul, norm_e, mul_one, norm_cpow_eq_rpow_re_of_pos ht.1]; simp [hs]) hg
  refine h.trans (le_of_eq ?_)
  rw [integral_rpow (Or.inl (by norm_num))]
  rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, Real.zero_rpow (by norm_num)]
  ring

/-- **The cut integral of the stationary sign.** For `c = T/(2π) > 0`, `k ≥ 1` and `kx < c`,
`∫_0^x t^(−s) e(kt) = Φ_k(x) + x^(−3/2)/(2π²)·R` with `‖R‖ ≤ (1/2)/(c/x − k)² + (c/x)/(c/x − k)³`. -/
theorem cut_P {s : ℂ} (hs : s.re = 1 / 2) (hT : 0 < s.im) {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x)
    (hkx : (k : ℝ) * x < s.im / (2 * π)) :
    ∃ R : ℂ, ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (-s) * ZetaAppendix.e ((k : ℝ) * t)
        = ((x ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ZetaAppendix.e ((k : ℝ) * x - s.im / (2 * π) * Real.log x)
            / (2 * π * I * (((k : ℝ) - s.im / (2 * π) / x : ℝ) : ℂ))
          + ((x ^ (-(1 / 2) - 1 : ℝ) : ℝ) / (2 * π ^ 2) : ℝ) * R
      ∧ ‖R‖ ≤ (1 / 2) / (s.im / (2 * π) / x - k) ^ 2
          + (s.im / (2 * π) / x) / (s.im / (2 * π) / x - k) ^ 3 := by
  set c := s.im / (2 * π) with hcdef
  have hc : 0 < c := by positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set K : ℝ := (x ^ (-(1 / 2) - 1 : ℝ) : ℝ) / (2 * π ^ 2) with hKdef
  have hK : 0 < K := by have := Real.rpow_pos_of_pos hx (-(1 / 2) - 1 : ℝ); positivity
  set Bnd : ℝ := (1 / 2) / (c / x - k) ^ 2 + (c / x) / (c / x - k) ^ 3 with hBnd
  set Φx : ℂ := ((x ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ZetaAppendix.e ((k : ℝ) * x - c * Real.log x)
      / (2 * π * I * (((k : ℝ) - c / x : ℝ) : ℂ)) with hΦx
  set X : ℂ := ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (-s) * ZetaAppendix.e ((k : ℝ) * t) with hX
  -- the key estimate `‖X − Φx‖ ≤ K·Bnd`
  have hmain : ‖X - Φx‖ ≤ K * Bnd := by
    set g : ℝ → ℝ := fun ε => K * Bnd + (ε ^ (1 / 2 : ℝ) / (2 * π * (c - k * ε)) + 2 * ε ^ (1 / 2 : ℝ)) with hg
    have hgc : ContinuousAt g 0 := by
      apply ContinuousAt.add continuousAt_const
      apply ContinuousAt.add
      · apply ContinuousAt.div (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num)))
          (by fun_prop) (by simp; exact hc.ne')
      · exact (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).const_mul _
    have hg0 : g 0 = K * Bnd := by simp [hg, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have hlim : Tendsto g (𝓝[>] 0) (𝓝 (K * Bnd)) := by
      rw [← hg0]; exact hgc.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < x ∧ k * ε < c := by
      have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < x := nhdsWithin_le_nhds (Iio_mem_nhds hx)
      have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < c / k := nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
      filter_upwards [h1, h2] with ε h1 h2
      exact ⟨h1, by rwa [lt_div_iff₀ hk0, mul_comm] at h2⟩
    filter_upwards [hev, self_mem_nhdsWithin] with ε ⟨hεx, hεc⟩ hε0
    have hε0' : 0 < ε := hε0
    -- PNT+-style expansion on `[ε, x]`
    have hL := aachfour_left (1 / 2) (by norm_num) (by norm_num) hc hk0 hε0' hεx hkx
    simp only at hL
    obtain ⟨E, hE, hEb⟩ := hL
    have hd : ∀ t, 0 < t → deriv (fun t : ℝ => (k : ℝ) * t - c * Real.log t) t = k - c / t :=
      fun t ht => deriv_phase _ c ht
    rw [hd x hx, hd ε hε0'] at hE
    -- `X` splits at `ε`
    have hsplit : X = (∫ t in (0 : ℝ)..ε, (t : ℂ) ^ (-s) * ZetaAppendix.e ((k : ℝ) * t))
        + ∫ t in Icc ε x, ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ZetaAppendix.e ((k : ℝ) * t - c * Real.log t) := by
      rw [hX, ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cpow_e (by rw [hs]; norm_num) _ hε0'.le)
        ((intervalIntegrable_cpow_e (by rw [hs]; norm_num) _ hε0'.le).symm.trans
          (intervalIntegrable_cpow_e (by rw [hs]; norm_num) _ hx.le)),
        integral_Icc_eq_interval' hεx.le]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hεx.le] at ht
      exact phase_eq hs _ (lt_of_lt_of_le hε0' ht.1)
    rw [hsplit]
    set Φε : ℂ := ((ε ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ZetaAppendix.e ((k : ℝ) * ε - c * Real.log ε)
      / (2 * π * I * (((k : ℝ) - c / ε : ℝ) : ℂ)) with hΦε
    have hΦεn : ‖Φε‖ = ε ^ (1 / 2 : ℝ) / (2 * π * (c - k * ε)) := by
      rw [hΦε, norm_div, norm_mul, norm_e, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hε0'.le _), norm_mul, norm_mul, norm_mul, norm_I, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_eq_abs]
      have hneg : (k : ℝ) - c / ε < 0 := by
        rw [sub_neg, lt_div_iff₀ hε0']; linarith
      rw [abs_of_neg hneg]
      have e1 : -((k : ℝ) - c / ε) = (c - k * ε) / ε := by field_simp; ring
      have e2 : ε ^ (-(1 / 2) : ℝ) = ε ^ (1 / 2 : ℝ) / ε := by
        rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hε0', Real.rpow_one]
      rw [e1, e2]
      have : 0 < c - k * ε := by linarith
      field_simp
    have hE' : (∫ t in Icc ε x, ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ZetaAppendix.e ((k : ℝ) * t - c * Real.log t))
        = Φx - Φε + ((K : ℝ) : ℂ) * E := by
      rw [hE, hΦx, hΦε, hKdef]; push_cast; ring
    rw [hE']
    have hZ := norm_integral_zero_eps hs (k : ℝ) hε0'.le
    have hKE : ‖((K : ℝ) : ℂ) * E‖ ≤ K * Bnd := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK.le]
      exact mul_le_mul_of_nonneg_left hEb hK.le
    calc ‖(∫ t in (0 : ℝ)..ε, (t : ℂ) ^ (-s) * ZetaAppendix.e ((k : ℝ) * t))
            + (Φx - Φε + ((K : ℝ) : ℂ) * E) - Φx‖
        = ‖((K : ℝ) : ℂ) * E - Φε
            + ∫ t in (0 : ℝ)..ε, (t : ℂ) ^ (-s) * ZetaAppendix.e ((k : ℝ) * t)‖ := by congr 1; ring
      _ ≤ K * Bnd + (ε ^ (1 / 2 : ℝ) / (2 * π * (c - k * ε)) + 2 * ε ^ (1 / 2 : ℝ)) := by
          refine (norm_add_le _ _).trans ?_
          refine le_trans (add_le_add (norm_sub_le _ _) hZ) ?_
          rw [hΦεn]; linarith
  refine ⟨((K : ℝ) : ℂ)⁻¹ * (X - Φx), ?_, ?_⟩
  · have hK' : ((K : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hK.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hK', one_mul]; ring
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hK.le, inv_mul_le_iff₀ hK]
    exact hmain

/-- **The cut integral of the never-stationary sign.** `‖∫_0^x t^(−s) e(−kt)‖ ≤ 5 x^(1/2)/(2πc)`. -/
theorem cut_N {s : ℂ} (hs : s.re = 1 / 2) (hT : 0 < s.im) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖∫ t in (0 : ℝ)..x, (t : ℂ) ^ (-s) * ZetaAppendix.e ((-(k : ℝ)) * t)‖
      ≤ 5 * x ^ (1 / 2 : ℝ) / (2 * π * (s.im / (2 * π))) := by
  set c := s.im / (2 * π) with hcdef
  have hc : 0 < c := by positivity
  set B := 5 * x ^ (1 / 2 : ℝ) / (2 * π * c) with hB
  set X := ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (-s) * ZetaAppendix.e ((-(k : ℝ)) * t) with hX
  have hlim : Tendsto (fun ε : ℝ => B + 2 * ε ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 B) := by
    have h : ContinuousAt (fun ε : ℝ => B + 2 * ε ^ (1 / 2 : ℝ)) 0 :=
      continuousAt_const.add ((Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).const_mul _)
    have h0 : B + 2 * (0 : ℝ) ^ (1 / 2 : ℝ) = B := by simp [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    have := h.tendsto; rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < x := nhdsWithin_le_nhds (Iio_mem_nhds hx)
  filter_upwards [h1, self_mem_nhdsWithin] with ε hεx hε0
  have hε0' : 0 < ε := hε0
  have hsplit : X = (∫ t in (0 : ℝ)..ε, (t : ℂ) ^ (-s) * ZetaAppendix.e ((-(k : ℝ)) * t))
      + ∫ t in Icc ε x, ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ZetaAppendix.e ((-(k : ℝ)) * t - c * Real.log t) := by
    rw [hX, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cpow_e (by rw [hs]; norm_num) _ hε0'.le)
      ((intervalIntegrable_cpow_e (by rw [hs]; norm_num) _ hε0'.le).symm.trans
        (intervalIntegrable_cpow_e (by rw [hs]; norm_num) _ hx.le)),
      integral_Icc_eq_interval' hεx.le]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hεx.le] at ht
    exact phase_eq hs _ (lt_of_lt_of_le hε0' ht.1)
  rw [hsplit]
  have hN := neg_freq_bound (1 / 2) (by norm_num) (by norm_num) hc (Nat.cast_nonneg k) hε0' hεx
  have hZ := norm_integral_zero_eps hs (-(k : ℝ)) hε0'.le
  refine (norm_add_le _ _).trans ?_
  have e : (2 + (1 + 1 / 2) / (1 - 1 / 2)) * x ^ (1 - 1 / 2 : ℝ) / (2 * π * c) = B := by
    rw [hB]; norm_num
  rw [e] at hN
  linarith

#print axioms cut_P
#print axioms cut_N

end

end RSLeft
