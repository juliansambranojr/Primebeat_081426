import RSOsc

/-!
RSPieces — the frequencies of the Riemann–Siegel error, one by one.

With `c = T/(2π)`, the Poisson frequency `k` of the cut sum gives two integrals over `[x, A]`:
`P_k = ∫ y^(−1/2) e(ky − c log y)` (stationary at `y = c/k`) and `N_k = ∫ y^(−1/2) e(−ky − c log y)` (never
stationary).

  amp_bound   a decreasing power amplitude costs its value at the left end
  near_P      `‖P_k‖ ≤ 12 √x / √c + 1/(π √(3x) (k − c/(3x)))` when the stationary point is left of `3x`
  near_N      `‖N_k‖ ≤ 1/(π √x k)`
-/

namespace RSPieces

open Real Complex MeasureTheory Set ZetaAppendix RSOsc

noncomputable section

/-- **A decreasing power amplitude costs its value at the left end.** -/
theorem amp_bound {a b S σ : ℝ} (ha : 0 < a) (hab : a < b) (hσ : 0 ≤ σ) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc a b)) (hS : ∀ c ∈ Icc a b, ‖∫ t in a..c, f t‖ ≤ S) :
    ‖∫ t in Icc a b, ((t ^ (-σ) : ℝ) : ℂ) * f t‖ ≤ a ^ (-σ) * S := by
  rw [integral_Icc_eq_interval' hab.le]
  have hpos : ∀ x ∈ Icc a b, 0 < x := fun x hx => lt_of_lt_of_le ha hx.1
  apply abel_bound hab (u := fun t => t ^ (-σ)) (u' := fun t => -σ * t ^ (-σ - 1)) f
  · exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (hpos x hx).ne'
  · intro x hx
    have := Real.hasDerivAt_rpow_const (x := x) (p := -σ) (Or.inl (hpos x (Ioo_subset_Icc_self hx)).ne')
    simpa using this
  · exact continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (hpos x hx).ne')
  · intro x hx
    have := Real.rpow_nonneg (hpos x (Ioo_subset_Icc_self hx)).le (-σ - 1)
    nlinarith
  · exact Real.rpow_nonneg (by linarith) _
  · exact hf
  · exact hS

/-- The phase `νt − c log t` on `[a, b] ⊂ (0, ∞)`: smooth, with derivative `ν − c/t`. -/
theorem phase_facts (ν c : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (fun t : ℝ => ν * t - c * Real.log t) (Icc a b)
      ∧ ContinuousOn (deriv (fun t : ℝ => ν * t - c * Real.log t)) (Icc a b)
      ∧ ∀ t ∈ Icc a b, deriv (fun t : ℝ => ν * t - c * Real.log t) t = ν - c / t := by
  have hpos : ∀ t ∈ Icc a b, 0 < t := fun t ht => lt_of_lt_of_le ha ht.1
  have hsmooth : ContDiffOn ℝ 2 (fun t : ℝ => ν * t - c * Real.log t) (Ioi 0) := by
    apply ContDiffOn.sub
    · fun_prop
    · exact contDiffOn_const.mul (contDiffOn_log.mono fun x hx => ne_of_gt hx)
  have hIcc : Icc a b ⊆ Ioi 0 := fun t ht => hpos t ht
  refine ⟨(hsmooth.mono hIcc).of_le (by norm_num), ?_, fun t ht => deriv_phase ν c (hpos t ht)⟩
  exact (hsmooth.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hIcc

theorem continuousOn_e_phase (ν c : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => ZetaAppendix.e (ν * t - c * Real.log t)) (Icc a b) :=
  continuous_e.comp_continuousOn (phase_facts ν c (b := b) ha).1.continuousOn

/-- **The never-stationary sign on `[x, A]`.** `‖N_k‖ ≤ 1/(π √x k)` (amplitude `y^(−σ)`). -/
theorem near_N {c k x A σ : ℝ} (hc : 0 < c) (hk : 0 < k) (hx : 0 < x) (hxA : x < A) (hσ : 0 ≤ σ) :
    ‖∫ y in Icc x A, ((y ^ (-σ) : ℝ) : ℂ) * ZetaAppendix.e ((-k) * y - c * Real.log y)‖
      ≤ x ^ (-σ) * (1 / (π * k)) := by
  apply amp_bound hx hxA hσ _ (continuousOn_e_phase (-k) c hx)
  intro c' hc'
  rcases eq_or_lt_of_le hc'.1 with h | h
  · rw [← h, intervalIntegral.integral_same, norm_zero]; positivity
  · obtain ⟨h1, h2, h3⟩ := phase_facts (-k) c (b := c') hx
    have hsub : ∀ t ∈ Icc x c', 0 < t := fun t ht => lt_of_lt_of_le hx ht.1
    have hmono : MonotoneOn (deriv (fun t : ℝ => (-k) * t - c * Real.log t)) (Icc x c') := by
      intro u hu v hv huv
      rw [h3 u hu, h3 v hv]
      have := div_le_div_of_nonneg_left hc.le (hsub u hu) huv
      linarith
    have hlow : ∀ t ∈ Icc x c', k ≤ |deriv (fun t : ℝ => (-k) * t - c * Real.log t) t| := by
      intro t ht
      rw [h3 t ht]
      have : 0 < c / t := div_pos hc (hsub t ht)
      rw [abs_of_neg (by linarith)]; linarith
    have := fd_unit h hk _ h1 h2 hmono hlow
    rwa [integral_Icc_eq_interval' h.le] at this

/-- **The stationary sign near its stationary point.** If `c < 3xk` (the stationary point `c/k` lies left of
`3x`) and `3x < A`, then `‖P_k‖ ≤ x^(−σ)·12x/√c + (3x)^(−σ)/(π(k − c/(3x)))`. -/
theorem near_P {c k x A σ : ℝ} (hc : 0 < c) (hk : 0 < k) (hx : 0 < x) (h3A : 3 * x < A) (hσ : 0 ≤ σ)
    (hst : c < 3 * x * k) :
    ‖∫ y in Icc x A, ((y ^ (-σ) : ℝ) : ℂ) * ZetaAppendix.e (k * y - c * Real.log y)‖
      ≤ x ^ (-σ) * (12 * x / Real.sqrt c) + (3 * x) ^ (-σ) * (1 / (π * (k - c / (3 * x)))) := by
  have hx3 : x < 3 * x := by linarith
  have h3x : 0 < 3 * x := by linarith
  have hcont := continuousOn_e_phase k c (b := A) hx
  have hsplit : ∫ y in Icc x A, ((y ^ (-σ) : ℝ) : ℂ) * ZetaAppendix.e (k * y - c * Real.log y)
      = (∫ y in Icc x (3 * x), ((y ^ (-σ) : ℝ) : ℂ) * ZetaAppendix.e (k * y - c * Real.log y))
        + ∫ y in Icc (3 * x) A, ((y ^ (-σ) : ℝ) : ℂ) * ZetaAppendix.e (k * y - c * Real.log y) := by
    have hpos : ∀ t ∈ Icc x A, 0 < t := fun t ht => lt_of_lt_of_le hx ht.1
    have hc2 : ContinuousOn (fun y : ℝ => ((y ^ (-σ) : ℝ) : ℂ) * ZetaAppendix.e (k * y - c * Real.log y))
        (Icc x A) :=
      (continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (hpos t ht).ne')).mul hcont
    rw [integral_Icc_eq_interval' (by linarith), integral_Icc_eq_interval' hx3.le,
      integral_Icc_eq_interval' h3A.le, intervalIntegral.integral_add_adjacent_intervals]
    · exact (hc2.mono (Icc_subset_Icc le_rfl h3A.le)).intervalIntegrable_of_Icc hx3.le
    · exact (hc2.mono (Icc_subset_Icc hx3.le le_rfl)).intervalIntegrable_of_Icc h3A.le
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the second-derivative piece on `[x, 3x]`
    apply amp_bound hx hx3 hσ _ (hcont.mono (Icc_subset_Icc le_rfl h3A.le))
    intro c' hc'
    rcases eq_or_lt_of_le hc'.1 with h | h
    · rw [← h, intervalIntegral.integral_same, norm_zero]; positivity
    · obtain ⟨h1, h2, h3⟩ := phase_facts k c (b := c') hx
      have hsub : ∀ t ∈ Icc x c', 0 < t := fun t ht => lt_of_lt_of_le hx ht.1
      have hlam : 0 < c / (9 * x ^ 2) := by positivity
      have hgrow : ∀ s ∈ Icc x c', ∀ t ∈ Icc x c', s ≤ t →
          c / (9 * x ^ 2) * (t - s) ≤ deriv (fun t : ℝ => k * t - c * Real.log t) t
            - deriv (fun t : ℝ => k * t - c * Real.log t) s := by
        intro s hs t ht hst
        rw [h3 t ht, h3 s hs]
        have hs0 := hsub s hs
        have ht0 := hsub t ht
        have hst9 : s * t ≤ 9 * x ^ 2 := by nlinarith [hs.2, ht.2, hc'.2]
        have e : k - c / t - (k - c / s) = c * (t - s) / (s * t) := by field_simp; ring
        rw [e, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by nlinarith) (by positivity) hst9
      have := vdc_unit h hlam _ h1 h2 hgrow
      rw [integral_Icc_eq_interval' h.le] at this
      refine this.trans (le_of_eq ?_)
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul' _ (by positivity), Real.sqrt_sq hx.le,
        show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
      field_simp
      ring
  · -- the first-derivative piece on `[3x, A]`
    have hm : 0 < k - c / (3 * x) := by
      rw [sub_pos, div_lt_iff₀ h3x]; linarith
    apply amp_bound h3x h3A hσ _ (hcont.mono (Icc_subset_Icc hx3.le le_rfl))
    intro c' hc'
    rcases eq_or_lt_of_le hc'.1 with h | h
    · rw [← h, intervalIntegral.integral_same, norm_zero]; positivity
    · obtain ⟨h1, h2, h3⟩ := phase_facts k c (b := c') h3x
      have hsub : ∀ t ∈ Icc (3 * x) c', 0 < t := fun t ht => lt_of_lt_of_le h3x ht.1
      have hmono : MonotoneOn (deriv (fun t : ℝ => k * t - c * Real.log t)) (Icc (3 * x) c') := by
        intro u hu v hv huv
        rw [h3 u hu, h3 v hv]
        have := div_le_div_of_nonneg_left hc.le (hsub u hu) huv
        linarith
      have hlow : ∀ t ∈ Icc (3 * x) c', k - c / (3 * x) ≤ |deriv (fun t : ℝ => k * t - c * Real.log t) t| := by
        intro t ht
        rw [h3 t ht]
        have := div_le_div_of_nonneg_left hc.le h3x ht.1
        rw [abs_of_nonneg (by linarith)]; linarith
      have := fd_unit h hm _ h1 h2 hmono hlow
      rwa [integral_Icc_eq_interval' h.le] at this

#print axioms amp_bound
#print axioms near_N
#print axioms near_P

/-! ## Alternating sums -/

/-- **An alternating sum of decreasing nonnegative terms** lies between `0` and its first term. -/
theorem alt_sum_bounds (b : ℕ → ℝ) (hb0 : ∀ j, 0 ≤ b j) (hanti : ∀ j, b (j + 1) ≤ b j) :
    ∀ (L m : ℕ), 0 ≤ ∑ j ∈ Finset.range L, (-1 : ℝ) ^ j * b (m + j)
      ∧ ∑ j ∈ Finset.range L, (-1 : ℝ) ^ j * b (m + j) ≤ b m := by
  intro L
  induction L with
  | zero => intro m; simp [hb0 m]
  | succ L ih =>
    intro m
    rw [Finset.sum_range_succ']
    obtain ⟨h1, h2⟩ := ih (m + 1)
    have e : ∑ j ∈ Finset.range L, (-1 : ℝ) ^ (j + 1) * b (m + (j + 1))
        = -∑ j ∈ Finset.range L, (-1 : ℝ) ^ j * b (m + 1 + j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ, show m + (j + 1) = m + 1 + j by ring]; ring
    rw [e]
    simp only [pow_zero, one_mul, add_zero]
    have := hanti m
    constructor <;> linarith

theorem abs_alt_sum_le (b : ℕ → ℝ) (hb0 : ∀ j, 0 ≤ b j) (hanti : ∀ j, b (j + 1) ≤ b j) (L m : ℕ) :
    |∑ j ∈ Finset.range L, (-1 : ℝ) ^ j * b (m + j)| ≤ b m := by
  obtain ⟨h1, h2⟩ := alt_sum_bounds b hb0 hanti L m
  rw [abs_of_nonneg h1]; exact h2

/-- `Σ_{j<L} 1/(j+1)² ≤ 2`. -/
theorem sum_inv_sq_le (L : ℕ) : ∑ j ∈ Finset.range L, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have key : ∀ L : ℕ, ∑ j ∈ Finset.range (L + 1), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((L : ℝ) + 1) := by
    intro L
    induction L with
    | zero => norm_num
    | succ L ih =>
      rw [Finset.sum_range_succ]
      have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      have step : (1 : ℝ) / (((L + 1 : ℕ) : ℝ) + 1) ^ 2
          ≤ 1 / ((L : ℝ) + 1) - 1 / (((L + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast at step ⊢
      linarith
  rcases L with _ | L
  · simp
  · have := key L
    have : (0 : ℝ) < 1 / ((L : ℝ) + 1) := by positivity
    linarith

/-! ## The half-integer phase -/

theorem e_nat_mul_half {x : ℝ} (hx : x.IsHalfInteger) (k : ℕ) :
    ZetaAppendix.e (k * x) = (-1 : ℂ) ^ k := by
  obtain ⟨q, rfl⟩ := hx
  unfold ZetaAppendix.e
  have e1 : 2 * (π : ℂ) * I * ((((k : ℝ) * ((q : ℝ) + 1 / 2)) : ℝ) : ℂ)
      = ((k * q : ℤ) : ℂ) * (2 * π * I) + (k : ℂ) * (π * I) := by push_cast; ring
  rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]

theorem e_neg_nat_mul_half {x : ℝ} (hx : x.IsHalfInteger) (k : ℕ) :
    ZetaAppendix.e ((-(k : ℝ)) * x) = (-1 : ℂ) ^ k := by
  have h := e_nat_mul_half hx k
  unfold ZetaAppendix.e at h ⊢
  have e1 : 2 * (π : ℂ) * I * ((((-(k : ℝ)) * x) : ℝ) : ℂ) = -(2 * π * I * (((k : ℝ) * x : ℝ) : ℂ)) := by
    push_cast; ring
  rw [e1, Complex.exp_neg, h, ← inv_pow, inv_neg, inv_one]

theorem e_add' (a b : ℝ) : ZetaAppendix.e (a + b) = ZetaAppendix.e a * ZetaAppendix.e b := by
  unfold ZetaAppendix.e; rw [← Complex.exp_add]; push_cast; ring_nf

#print axioms abs_alt_sum_le
#print axioms sum_inv_sq_le
#print axioms e_nat_mul_half
#print axioms e_neg_nat_mul_half

/-! ## The far frequencies -/

/-- The boundary weight of frequency `±k` at `t`, from PNT+'s expansion. -/
def bdry (c : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ZetaAppendix.e ((k : ℝ) * t - c * Real.log t)
      / (2 * π * I * (((k : ℝ) - c / t : ℝ) : ℂ))
    + ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ZetaAppendix.e ((-(k : ℝ)) * t - c * Real.log t)
      / (2 * π * I * (((-(k : ℝ)) - c / t : ℝ) : ℂ))

/-- The real alternating weight `1/(k − ϑ) − 1/(k + ϑ)`. -/
def rho (ϑ : ℝ) (k : ℕ) : ℝ := 1 / ((k : ℝ) - ϑ) - 1 / ((k : ℝ) + ϑ)

/-- **Both signs of one far frequency.** For `s = 1/2 + iT`, `c = T/(2π)`, and `k > c/x`, PNT+'s expansion on
`[x, A]` for `±k` adds up to the boundary weight plus `x^(−3/2)/(2π²)·E`. -/
theorem aach_pair {s : ℂ} (hs : s.re = 1 / 2) {x A : ℝ} (hx : 0 < x) (hxA : x < A) {k : ℕ}
    (hk : s.im / (2 * π) / x < k) (hk0 : 0 < k) (hT : 0 ≤ s.im) :
    ∃ E : ℂ, (∫ t in Icc x A, (t : ℂ) ^ (-s) * ZetaAppendix.e ((k : ℝ) * t))
        + (∫ t in Icc x A, (t : ℂ) ^ (-s) * ZetaAppendix.e ((-(k : ℝ)) * t))
      = (bdry (s.im / (2 * π)) k A - bdry (s.im / (2 * π)) k x)
        + ((x ^ (-(3 / 2) : ℝ) : ℝ) / (2 * π ^ 2)) * E
      ∧ ‖E‖ ≤ 1 / ((k : ℝ) - s.im / (2 * π) / x) ^ 2
          + 2 * (s.im / (2 * π) / x) / ((k : ℝ) - s.im / (2 * π) / x) ^ 3 := by
  set c := s.im / (2 * π) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hϑ : s.im / (2 * π * x) = c / x := by rw [hcdef]; field_simp
  have hgap : 0 < (k : ℝ) - c / x := by linarith
  have hA0 : 0 < A := by linarith
  have hxa : x > |s.im| / (2 * π * |(k : ℝ)|) := by
    rw [abs_of_nonneg hT, abs_of_pos hkpos]
    show s.im / (2 * π * k) < x
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hx] at hk
    calc s.im = 2 * π * (s.im / (2 * π)) := by field_simp
      _ < 2 * π * (k * x) := by rw [← hcdef]; nlinarith [Real.pi_pos]
      _ = x * (2 * π * k) := by ring
  have hxa' : x > |s.im| / (2 * π * |(-(k : ℝ))|) := by rwa [abs_neg]
  have h1 := lemma_aachfour s (by rw [hs]; norm_num) (k : ℝ) hkpos.ne' x A hxa hxA
  have h2 := lemma_aachfour s (by rw [hs]; norm_num) (-(k : ℝ)) (neg_ne_zero.mpr hkpos.ne') x A hxa' hxA
  simp only at h1 h2
  obtain ⟨E1, hE1, hE1b⟩ := h1
  obtain ⟨E2, hE2, hE2b⟩ := h2
  refine ⟨E1 + E2, ?_, ?_⟩
  · rw [hE1, hE2]
    have hd : ∀ (ν : ℝ) (t : ℝ), 0 < t →
        deriv (fun t ↦ ν * t - s.im / (2 * π) * Real.log t) t = ν - c / t :=
      fun ν t ht => deriv_phase ν c ht
    rw [hd _ A hA0, hd _ x hx, hd _ A hA0, hd _ x hx, hs]
    unfold bdry
    rw [← hcdef]
    norm_num
    ring
  · rw [hϑ, hs] at hE1b hE2b
    have hb1 : ‖E1‖ ≤ (1 / 2) / ((k : ℝ) - c / x) ^ 2 + (c / x) / ((k : ℝ) - c / x) ^ 3 := by
      refine hE1b.trans (le_of_eq ?_)
      rw [abs_of_pos hgap, abs_of_nonneg (by positivity)]
    have hb2 : ‖E2‖ ≤ (1 / 2) / ((k : ℝ) - c / x) ^ 2 + (c / x) / ((k : ℝ) - c / x) ^ 3 := by
      refine hE2b.trans ?_
      have hpos : 0 < (k : ℝ) + c / x := by positivity
      rw [show -(k : ℝ) - c / x = -((k : ℝ) + c / x) by ring, abs_neg, abs_of_pos hpos,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ c / x)]
      have hle : (k : ℝ) - c / x ≤ (k : ℝ) + c / x := by have : 0 ≤ c / x := (by positivity); linarith
      gcongr
    calc ‖E1 + E2‖ ≤ ‖E1‖ + ‖E2‖ := norm_add_le _ _
      _ ≤ _ := by
        have := add_le_add hb1 hb2
        refine this.trans (le_of_eq ?_)
        ring

/-- At a half-integer the boundary weight is a fixed vector times `(−1)^k ρ`. -/
theorem bdry_half {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) (hth : t.IsHalfInteger) {k : ℕ}
    (hk : c / t < k) :
    bdry c k t = ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ZetaAppendix.e (-(c * Real.log t)) / (2 * π * I)
      * ((-1 : ℂ) ^ k * (rho (c / t) k : ℂ)) := by
  unfold bdry rho
  have h1 : (k : ℝ) - c / t ≠ 0 := by linarith
  have h2 : -(k : ℝ) - c / t ≠ 0 := by have : 0 ≤ c / t := (by positivity); linarith
  have h3 : (k : ℝ) + c / t ≠ 0 := by have : 0 ≤ c / t := (by positivity); linarith
  rw [show (k : ℝ) * t - c * Real.log t = (k : ℝ) * t + -(c * Real.log t) by ring,
    show (-(k : ℝ)) * t - c * Real.log t = (-(k : ℝ)) * t + -(c * Real.log t) by ring,
    e_add', e_add', e_nat_mul_half hth, e_neg_nat_mul_half hth]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1' : (((k : ℝ) - c / t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1
  have h2' : (((-(k : ℝ)) - c / t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h2
  have h3' : (((k : ℝ) + c / t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h3
  push_cast at h1' h2' h3' ⊢
  field_simp
  ring

theorem norm_bdry_vec (c t : ℝ) (ht : 0 < t) :
    ‖((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ZetaAppendix.e (-(c * Real.log t)) / (2 * π * I)‖
      = t ^ (-(1 / 2 : ℝ)) / (2 * π) := by
  rw [norm_div, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
    norm_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]

/-- The alternating weights `ρ_k(ϑ)` for `k ≥ m ≥ ϑ + 1`: nonnegative, decreasing, at most `2`. -/
theorem rho_facts {ϑ : ℝ} (hϑ : 0 ≤ ϑ) {m : ℕ} (hm : ϑ + 1 ≤ m) :
    (∀ j : ℕ, 0 ≤ rho ϑ (m + j)) ∧ (∀ j : ℕ, rho ϑ (m + (j + 1)) ≤ rho ϑ (m + j))
      ∧ rho ϑ m ≤ 2 := by
  have key : ∀ k : ℕ, ϑ + 1 ≤ k → rho ϑ k = 2 * ϑ / (((k : ℝ) - ϑ) * ((k : ℝ) + ϑ)) := by
    intro k hk
    unfold rho
    have h1 : (k : ℝ) - ϑ ≠ 0 := by linarith
    have h2 : (k : ℝ) + ϑ ≠ 0 := by linarith
    field_simp; ring
  have hmj : ∀ j : ℕ, ϑ + 1 ≤ ((m + j : ℕ) : ℝ) := fun j => by push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  refine ⟨fun j => ?_, fun j => ?_, ?_⟩
  · rw [key _ (hmj j)]
    have := hmj j
    apply div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  · rw [key _ (hmj (j + 1)), key _ (hmj j)]
    have hj := hmj j
    have hj1 := hmj (j + 1)
    apply div_le_div_of_nonneg_left (by linarith) (mul_pos (by linarith) (by linarith))
    push_cast at hj hj1 ⊢
    nlinarith
  · rw [key _ hm]
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith

#print axioms aach_pair
#print axioms bdry_half
#print axioms rho_facts

/-- The alternating boundary sum at a half-integer `t`: at most `t^(−1/2)/π`. -/
theorem bdry_sum_half {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) (hth : t.IsHalfInteger) {m : ℕ}
    (hm : c / t + 1 ≤ m) (L : ℕ) :
    ‖∑ j ∈ Finset.range L, bdry c (m + j) t‖ ≤ t ^ (-(1 / 2 : ℝ)) / π := by
  have hϑ : 0 ≤ c / t := by positivity
  obtain ⟨h0, hanti, h2⟩ := rho_facts hϑ hm
  set V := ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ZetaAppendix.e (-(c * Real.log t)) / (2 * π * I) with hV
  have hk : ∀ j : ℕ, c / t < ((m + j : ℕ) : ℝ) := fun j => by
    push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hsum : ∑ j ∈ Finset.range L, bdry c (m + j) t
      = V * (-1 : ℂ) ^ m * ((∑ j ∈ Finset.range L, (-1 : ℝ) ^ j * rho (c / t) (m + j) : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl fun j _ => bdry_half hc ht hth (hk j)]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  rw [hsum, norm_mul, norm_mul, hV, norm_bdry_vec c t ht, norm_pow, norm_neg, norm_one, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  have hb := abs_alt_sum_le (fun j => rho (c / t) (m + j)) h0 hanti L 0
  simp only [zero_add] at hb
  calc t ^ (-(1 / 2 : ℝ)) / (2 * π) * |∑ j ∈ Finset.range L, (-1 : ℝ) ^ j * rho (c / t) (m + j)|
      ≤ t ^ (-(1 / 2 : ℝ)) / (2 * π) * 2 := by
        gcongr
        · exact hb.trans (by simpa using h2)
    _ = t ^ (-(1 / 2 : ℝ)) / π := by field_simp

/-- **The far frequencies.** For `s = 1/2 + iT`, `c = T/(2π)`, half-integers `0 < x < A` and `m ≥ c/x + 1`,
every partial sum of the Poisson terms from `m` on is at most `A^(−1/2)/π + x^(−1/2)/π + x^(−3/2)(1 + 2c/x)/π²`. -/
theorem far_sum {s : ℂ} (hs : s.re = 1 / 2) (hT : 0 ≤ s.im) {x A : ℝ} (hx : 0 < x) (hxA : x < A)
    (hxh : x.IsHalfInteger) (hAh : A.IsHalfInteger) {m : ℕ} (hm : s.im / (2 * π) / x + 1 ≤ m) (L : ℕ) :
    ‖∑ j ∈ Finset.range L, ((∫ t in Icc x A, (t : ℂ) ^ (-s) * ZetaAppendix.e (((m + j : ℕ) : ℝ) * t))
        + (∫ t in Icc x A, (t : ℂ) ^ (-s) * ZetaAppendix.e ((-((m + j : ℕ) : ℝ)) * t)))‖
      ≤ A ^ (-(1 / 2 : ℝ)) / π + x ^ (-(1 / 2 : ℝ)) / π
        + x ^ (-(3 / 2 : ℝ)) * (1 + 2 * (s.im / (2 * π) / x)) / π ^ 2 := by
  set c := s.im / (2 * π) with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hA0 : 0 < A := by linarith
  have hϑ : 0 ≤ c / x := by positivity
  have hkj : ∀ j : ℕ, c / x + 1 + j ≤ ((m + j : ℕ) : ℝ) := fun j => by push_cast; linarith
  have hall : ∀ j : ℕ, ∃ E : ℂ,
      (∫ t in Icc x A, (t : ℂ) ^ (-s) * ZetaAppendix.e (((m + j : ℕ) : ℝ) * t))
        + (∫ t in Icc x A, (t : ℂ) ^ (-s) * ZetaAppendix.e ((-((m + j : ℕ) : ℝ)) * t))
      = (bdry c (m + j) A - bdry c (m + j) x) + ((x ^ (-(3 / 2) : ℝ) : ℝ) / (2 * π ^ 2)) * E
      ∧ ‖E‖ ≤ 1 / (((m + j : ℕ) : ℝ) - c / x) ^ 2 + 2 * (c / x) / (((m + j : ℕ) : ℝ) - c / x) ^ 3 := by
    intro j
    have hk : c / x < ((m + j : ℕ) : ℝ) := by
      linarith [hkj j, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hk0 : 0 < m + j := by
      have : (0 : ℝ) < ((m + j : ℕ) : ℝ) := lt_of_le_of_lt hϑ hk
      exact_mod_cast this
    exact aach_pair hs hx hxA hk hk0 hT
  choose E hE hEb using hall
  rw [Finset.sum_congr rfl fun j _ => hE j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have hmA : c / A + 1 ≤ m := by
    have : c / A ≤ c / x := div_le_div_of_nonneg_left hc0 hx hxA.le
    linarith
  have hmx : c / x + 1 ≤ m := hm
  have hBA := bdry_sum_half hc0 hA0 hAh hmA L
  have hBx := bdry_sum_half hc0 hx hxh hmx L
  have hK : 0 ≤ x ^ (-(3 / 2) : ℝ) / (2 * π ^ 2) := by
    have := Real.rpow_nonneg hx.le (-(3 / 2) : ℝ); positivity
  have hEsum : ∑ j ∈ Finset.range L, ‖E j‖ ≤ 2 + 4 * (c / x) := by
    have hterm : ∀ j ∈ Finset.range L, ‖E j‖ ≤ 1 / ((j : ℝ) + 1) ^ 2 + 2 * (c / x) * (1 / ((j : ℝ) + 1) ^ 2) := by
      intro j _
      refine (hEb j).trans ?_
      have hz : (j : ℝ) + 1 ≤ ((m + j : ℕ) : ℝ) - c / x := by linarith [hkj j]
      have hz1 : 1 ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have hzp : 0 < (j : ℝ) + 1 := by linarith
      gcongr
      · calc 2 * (c / x) / (((m + j : ℕ) : ℝ) - c / x) ^ 3
            ≤ 2 * (c / x) / ((j : ℝ) + 1) ^ 3 := by gcongr
          _ ≤ 2 * (c / x) * (1 / ((j : ℝ) + 1) ^ 2) := by
            rw [mul_one_div]
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have := sum_inv_sq_le L
    nlinarith
  calc ‖∑ j ∈ Finset.range L, bdry c (m + j) A - ∑ j ∈ Finset.range L, bdry c (m + j) x
        + ((x ^ (-(3 / 2) : ℝ) : ℝ) / (2 * π ^ 2) : ℂ) * ∑ j ∈ Finset.range L, E j‖
      ≤ ‖∑ j ∈ Finset.range L, bdry c (m + j) A‖ + ‖∑ j ∈ Finset.range L, bdry c (m + j) x‖
        + x ^ (-(3 / 2) : ℝ) / (2 * π ^ 2) * ∑ j ∈ Finset.range L, ‖E j‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
        rw [norm_mul]
        gcongr
        · rw [show (((x ^ (-(3 / 2) : ℝ) : ℝ) / (2 * π ^ 2) : ℂ)) = (((x ^ (-(3 / 2) : ℝ)) / (2 * π ^ 2) : ℝ) : ℂ)
            by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg hK]
        · exact norm_sum_le _ _
    _ ≤ A ^ (-(1 / 2 : ℝ)) / π + x ^ (-(1 / 2 : ℝ)) / π
        + x ^ (-(3 / 2) : ℝ) / (2 * π ^ 2) * (2 + 4 * (c / x)) := by gcongr
    _ = _ := by field_simp; ring

#print axioms bdry_sum_half
#print axioms far_sum

end

end RSPieces
