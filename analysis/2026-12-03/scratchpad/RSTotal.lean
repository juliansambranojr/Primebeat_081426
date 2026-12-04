import RSSum

/-!
RSTotal — zeta on the line against the short sum and its mirror, with an explicit error.

  G_near        one frequency next to the cut
  G_far         all frequencies from `M + 3` on, uniformly in the number of terms
  fourier_pair  PNT+'s Fourier pair at frequency `n` is the Poisson pair `G n`
-/

namespace RSTotal

open Real Complex MeasureTheory Set Filter Topology ZetaAppendix RSOsc RSPieces RSMellin RSLeft RSSum

noncomputable section

/-- The bound for one frequency `k` next to the cut `x`, with `c = T/(2π)`. -/
def nearB (c x k : ℝ) : ℝ :=
  x ^ (-(1 / 2) : ℝ) * (12 * x / Real.sqrt c) + (3 * x) ^ (-(1 / 2) : ℝ) * (1 / (π * (k - c / (3 * x))))
    + x ^ (-(1 / 2) : ℝ) * (1 / (π * k))

/-- The bound for all frequencies from `M + 3` on. -/
def farB (c x A : ℝ) : ℝ :=
  A ^ (-(1 / 2 : ℝ)) / π + x ^ (-(1 / 2 : ℝ)) / π + x ^ (-(3 / 2 : ℝ)) * (1 + 2 * (c / x)) / π ^ 2

theorem interval_to_phase {s : ℂ} (hs : s.re = 1 / 2) (ν : ℝ) {x A : ℝ} (hx : 0 < x) (hxA : x ≤ A) :
    ∫ t in x..A, (t : ℂ) ^ (-s) * ZetaAppendix.e (ν * t)
      = ∫ t in Icc x A, ((t ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)
          * ZetaAppendix.e (ν * t - s.im / (2 * π) * Real.log t) := by
  rw [← integral_Icc_eq_interval' hxA]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  exact phase_eq hs ν (lt_of_lt_of_le hx ht.1)

/-- **One frequency next to the cut.** -/
theorem G_near {s : ℂ} (hs : s.re = 1 / 2) (hT : 0 < s.im) {k : ℕ} (hk : 1 ≤ k) {x A : ℝ} (hx : 0 < x)
    (h3A : 3 * x < A) (hst : s.im / (2 * π) < 3 * x * k) :
    ‖G s x A k‖ ≤ nearB (s.im / (2 * π)) x k := by
  have hc : 0 < s.im / (2 * π) := by positivity
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hxA : x ≤ A := by linarith
  unfold G nearB
  rw [interval_to_phase hs _ hx hxA, interval_to_phase hs _ hx hxA]
  have hP := near_P hc hk0 hx h3A (by norm_num : (0 : ℝ) ≤ 1 / 2) hst
  have hN := near_N hc hk0 hx (show x < A by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact (norm_add_le _ _).trans (add_le_add hP hN)

/-- **All frequencies from `m` on**, for `c/x + 1 ≤ m`, uniformly in the number of terms. -/
theorem G_far {s : ℂ} (hs : s.re = 1 / 2) (hT : 0 ≤ s.im) {x A : ℝ} (hx : 0 < x) (hxA : x < A)
    (hxh : x.IsHalfInteger) (hAh : A.IsHalfInteger) {m : ℕ} (hm : s.im / (2 * π) / x + 1 ≤ m) (L : ℕ) :
    ‖∑ j ∈ Finset.range L, G s x A (m + j)‖ ≤ farB (s.im / (2 * π)) x A := by
  have h := far_sum hs hT hx hxA hxh hAh hm L
  unfold G farB
  simp only [← integral_Icc_eq_interval' hxA.le]
  exact h

#print axioms G_near
#print axioms G_far

/-- The function whose Fourier transform PNT+'s Poisson summation uses. -/
def fA (s : ℂ) (x A : ℝ) : ℝ → ℂ := fun y =>
  if x ≤ y ∧ y ≤ A then ((y ^ (-s.re) : ℝ) : ℂ) * ZetaAppendix.e (-(s.im / (2 * π)) * Real.log y) else 0

/-- **The Fourier pair is the Poisson pair.** -/
theorem fourier_pair {s : ℂ} (hs1 : s.re < 1) {x A : ℝ} (hx : 0 < x) (hxA : x < A) {n : ℕ} (hn : 1 ≤ n) :
    FourierTransform.fourier (fA s x A) (n : ℝ) + FourierTransform.fourier (fA s x A) (-(n : ℝ))
      = G s x A n := by
  have h := lemma_abadsumas_sum_fourier s hx hxA (n - 1)
  have hn' : ((n - 1 : ℕ) : ℝ) + 1 = n := by rw [Nat.cast_sub hn]; push_cast; ring
  have hz : ((((n - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) = (n : ℝ) := by
    push_cast; rw [Nat.cast_sub hn]; push_cast; ring
  rw [hn', hz] at h
  refine h.trans ?_
  have hA0 : 0 < A := by linarith
  have hi1 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-s) * ZetaAppendix.e ((n : ℝ) * t)) volume x A :=
    (intervalIntegrable_cpow_e hs1 _ hx.le).symm.trans (intervalIntegrable_cpow_e hs1 _ hA0.le)
  have hi2 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-s) * ZetaAppendix.e ((-(n : ℝ)) * t)) volume x A :=
    (intervalIntegrable_cpow_e hs1 _ hx.le).symm.trans (intervalIntegrable_cpow_e hs1 _ hA0.le)
  rw [G, ← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  unfold ZetaAppendix.e
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

#print axioms fourier_pair

/-- On the line the ratio of Gamma factors has size one. -/
theorem norm_ratio {s : ℂ} (hs : s.re = 1 / 2) : ‖ratio s‖ = 1 := by
  have e : s = 1 / 2 + (s.im : ℂ) * I := Complex.ext (by simp [hs]) (by simp)
  rw [ratio, e, ratio_line, Complex.norm_exp]
  simp

theorem norm_mirror {s : ℂ} (hs : s.re = 1 / 2) (k : ℕ) (hk : 1 ≤ k) :
    ‖ratio s * ((k : ℕ) : ℂ) ^ (s - 1)‖ = (k : ℝ) ^ (-(1 / 2) : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [norm_mul, norm_ratio hs, one_mul, ← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hk0]
  congr 1; simp [hs]; norm_num

/-- The bound for the frequencies `1, …, M + 2` less the mirror sum. -/
def headB (s : ℂ) (M : ℕ) (x A : ℝ) : ℝ :=
  if M = 0 then nearB (s.im / (2 * π)) x 1 + nearB (s.im / (2 * π)) x 2
  else (x ^ (-(1 / 2) : ℝ) / π
        + (x ^ (-(1 / 2) - 1 : ℝ) / (2 * π ^ 2)) * (4 + 16 * (s.im / (2 * π) / x))
        + ((M - 1 : ℕ) : ℝ) * (5 * x ^ (1 / 2 : ℝ) / (2 * π * (s.im / (2 * π))))
        + 3 * ‖s‖ * A ^ (-(3 / 2) : ℝ) / π ^ 2)
      + (M : ℝ) ^ (-(1 / 2) : ℝ) + nearB (s.im / (2 * π)) x M + nearB (s.im / (2 * π)) x (M + 1)
      + nearB (s.im / (2 * π)) x (M + 2)

/-- **The frequencies up to `M + 2` against the mirror sum.** -/
theorem head_bound {s : ℂ} (hs : s.re = 1 / 2) (hT : 0 < s.im) {M : ℕ} {x A : ℝ} (hxdef : x = M + 1 / 2)
    (hc1 : (M : ℝ) ^ 2 < s.im / (2 * π)) (hc2 : s.im / (2 * π) ≤ ((M : ℝ) + 1) ^ 2)
    (hA2 : 2 * (s.im / (2 * π)) ≤ A) (h3A : 3 * x < A) (hAh : A.IsHalfInteger) :
    ‖∑ i ∈ Finset.range (M + 2), G s x A (i + 1)
        - ratio s * ∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℂ)) ^ (s - 1)‖ ≤ headB s M x A := by
  have hx0 : 0 < x := by rw [hxdef]; positivity
  have hxA : x < A := by linarith
  unfold headB
  split_ifs with hM0
  · subst hM0
    have hst : ∀ k : ℕ, 1 ≤ k → s.im / (2 * π) < 3 * x * k := by
      intro k hk
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [hxdef]; push_cast at hc2 ⊢; nlinarith
    have g1 := G_near hs hT (k := 1) le_rfl hx0 h3A (hst 1 le_rfl)
    have g2 := G_near hs hT (k := 2) (by norm_num) hx0 h3A (hst 2 (by norm_num))
    simp only [Nat.cast_one, Nat.cast_ofNat] at g1 g2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, sub_zero]
    exact (norm_add_le _ _).trans (add_le_add g1 g2)
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have hst : ∀ k : ℕ, m + 1 ≤ k → s.im / (2 * π) < 3 * x * k := by
      intro k hk
      have : ((m : ℝ) + 1) ≤ k := by exact_mod_cast hk
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [hxdef]; push_cast at hc2 ⊢; nlinarith
    have hS := stat_block hs hT (M := m + 1) (by omega) hxdef hc1 hA2 hxA hAh
    simp only [Nat.add_sub_cancel] at hS ⊢
    rw [show m + 1 + 2 = m + 1 + 1 + 1 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have g1 := G_near hs hT (k := m + 1) (by omega) hx0 h3A (hst _ le_rfl)
    have g2 := G_near hs hT (k := m + 1 + 1) (by omega) hx0 h3A (hst _ (by omega))
    have g3 := G_near hs hT (k := m + 1 + 1 + 1) (by omega) hx0 h3A (hst _ (by omega))
    have hmir := norm_mirror hs (m + 1) (by omega)
    have e : ∑ i ∈ Finset.range m, G s x A (i + 1) + G s x A (m + 1) + G s x A (m + 1 + 1)
          + G s x A (m + 1 + 1 + 1)
        - (∑ i ∈ Finset.range m, ratio s * (((i + 1 : ℕ) : ℂ)) ^ (s - 1)
          + ratio s * (((m + 1 : ℕ) : ℂ)) ^ (s - 1))
        = ∑ i ∈ Finset.range m, (G s x A (i + 1) - ratio s * (((i + 1 : ℕ) : ℂ)) ^ (s - 1))
          + (G s x A (m + 1) - ratio s * (((m + 1 : ℕ) : ℂ)) ^ (s - 1))
          + G s x A (m + 1 + 1) + G s x A (m + 1 + 1 + 1) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [e]
    have n1 := norm_sub_le (G s x A (m + 1)) (ratio s * (((m + 1 : ℕ) : ℂ)) ^ (s - 1))
    have t1 := norm_add_le (∑ i ∈ Finset.range m, (G s x A (i + 1) - ratio s * (((i + 1 : ℕ) : ℂ)) ^ (s - 1))
          + (G s x A (m + 1) - ratio s * (((m + 1 : ℕ) : ℂ)) ^ (s - 1)) + G s x A (m + 1 + 1))
      (G s x A (m + 1 + 1 + 1))
    have t2 := norm_add_le (∑ i ∈ Finset.range m, (G s x A (i + 1) - ratio s * (((i + 1 : ℕ) : ℂ)) ^ (s - 1))
          + (G s x A (m + 1) - ratio s * (((m + 1 : ℕ) : ℂ)) ^ (s - 1))) (G s x A (m + 1 + 1))
    have t3 := norm_add_le (∑ i ∈ Finset.range m, (G s x A (i + 1) - ratio s * (((i + 1 : ℕ) : ℂ)) ^ (s - 1)))
      (G s x A (m + 1) - ratio s * (((m + 1 : ℕ) : ℂ)) ^ (s - 1))
    push_cast at g1 g2 g3 hmir n1 t1 t2 t3 hS ⊢
    rw [show (m : ℝ) + 1 + 2 = (m : ℝ) + 1 + 1 + 1 by ring]
    linarith

#print axioms head_bound

theorem sum_Icc_one (g : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, g n = ∑ i ∈ Finset.range N, g (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- **The Poisson limit against the mirror sum.** -/
theorem L_bound {s : ℂ} (hs : s.re = 1 / 2) (hT : 0 < s.im) {M : ℕ} {x A : ℝ} (hxdef : x = M + 1 / 2)
    (hc1 : (M : ℝ) ^ 2 < s.im / (2 * π)) (hc2 : s.im / (2 * π) ≤ ((M : ℝ) + 1) ^ 2)
    (hA2 : 2 * (s.im / (2 * π)) ≤ A) (h3A : 3 * x < A) (hAh : A.IsHalfInteger) {L : ℂ}
    (hL : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (FourierTransform.fourier (fA s x A) (n : ℝ)
      + FourierTransform.fourier (fA s x A) (-(n : ℝ)))) atTop (𝓝 L)) :
    ‖L - ratio s * ∑ k ∈ Finset.Icc 1 M, (k : ℂ) ^ (s - 1)‖
      ≤ headB s M x A + farB (s.im / (2 * π)) x A := by
  have hx0 : 0 < x := by rw [hxdef]; positivity
  have hxA : x < A := by linarith
  have hxh : x.IsHalfInteger := ⟨M, by rw [hxdef]; push_cast; ring⟩
  have hs1 : s.re < 1 := by rw [hs]; norm_num
  have hR : ∑ k ∈ Finset.Icc 1 M, (k : ℂ) ^ (s - 1) = ∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℂ)) ^ (s - 1) :=
    sum_Icc_one (fun k => (k : ℂ) ^ (s - 1)) M
  have hm : s.im / (2 * π) / x + 1 ≤ ((M + 3 : ℕ) : ℝ) := by
    have : s.im / (2 * π) / x ≤ M + 2 := by
      rw [div_le_iff₀ hx0, hxdef]; nlinarith
    push_cast; linarith
  have hS : ∀ N, M + 2 ≤ N → ‖(∑ n ∈ Finset.Icc 1 N, (FourierTransform.fourier (fA s x A) (n : ℝ)
      + FourierTransform.fourier (fA s x A) (-(n : ℝ)))) - ratio s * ∑ k ∈ Finset.Icc 1 M, (k : ℂ) ^ (s - 1)‖
      ≤ headB s M x A + farB (s.im / (2 * π)) x A := by
    intro N hN
    rw [Finset.sum_congr rfl (fun n hn => fourier_pair hs1 hx0 hxA (Finset.mem_Icc.mp hn).1),
      sum_Icc_one (fun n => G s x A n), hR]
    obtain ⟨j, rfl⟩ : ∃ j, N = M + 2 + j := ⟨N - (M + 2), by omega⟩
    rw [Finset.sum_range_add]
    have hfar := G_far hs hT.le hx0 hxA hxh hAh hm j
    have e : ∑ l ∈ Finset.range j, G s x A (M + 2 + l + 1) = ∑ l ∈ Finset.range j, G s x A (M + 3 + l) :=
      Finset.sum_congr rfl fun l _ => by rw [show M + 2 + l + 1 = M + 3 + l by omega]
    rw [e]
    have hhead := head_bound hs hT hxdef hc1 hc2 hA2 h3A hAh
    calc ‖∑ i ∈ Finset.range (M + 2), G s x A (i + 1) + ∑ l ∈ Finset.range j, G s x A (M + 3 + l)
          - ratio s * ∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℂ)) ^ (s - 1)‖
        = ‖(∑ i ∈ Finset.range (M + 2), G s x A (i + 1)
            - ratio s * ∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℂ)) ^ (s - 1))
            + ∑ l ∈ Finset.range j, G s x A (M + 3 + l)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hhead hfar)
  exact le_of_tendsto ((hL.sub_const _).norm) (eventually_atTop.2 ⟨M + 2, hS⟩)

#print axioms L_bound

/-- The sine estimates behind the constants of PNT+'s long sum, for `0 < u ≤ 1/2`. -/
theorem sin_consts {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 2) :
    0 ≤ 1 / Real.sin u - 1 / u ∧ 1 / Real.sin u - 1 / u ≤ 1 / 6
      ∧ 1 / Real.sin u ^ 2 - 1 / u ^ 2 ≤ 4 / 3 := by
  have h1 := Real.sin_lt hu0
  have h2 := Real.sin_gt_sub_cube hu0
  have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hhalf : u / 2 ≤ Real.sin u := by nlinarith
  have hsp : 0 < Real.sin u := by linarith
  have e1 : 1 / Real.sin u - 1 / u = (u - Real.sin u) / (u * Real.sin u) := by field_simp
  have e2 : 1 / Real.sin u ^ 2 - 1 / u ^ 2
      = (u - Real.sin u) * (u + Real.sin u) / (u ^ 2 * Real.sin u ^ 2) := by field_simp; ring
  have hus : u * (u / 2) ≤ u * Real.sin u := mul_le_mul_of_nonneg_left hhalf hu0.le
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; apply div_nonneg <;> nlinarith
  · rw [e1, div_le_iff₀ (by positivity)]
    have : u ^ 3 ≤ u ^ 2 / 2 := by nlinarith [sq_nonneg u]
    nlinarith
  · rw [e2, div_le_iff₀ (by positivity)]
    have hsq : u ^ 2 / 4 ≤ Real.sin u ^ 2 := by nlinarith
    have hA : (u - Real.sin u) * (u + Real.sin u) ≤ u ^ 3 / 6 * (2 * u) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have hB : u ^ 2 * (u ^ 2 / 4) ≤ u ^ 2 * Real.sin u ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg u)
    nlinarith

theorem zeta3_re_le : (riemannZeta 3).re ≤ 2 := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  have hs3 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have e : riemannZeta 3 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, h, Complex.ofReal_tsum]
    push_cast; rfl
  rw [e, Complex.ofReal_re]
  have h2 := hasSum_zeta_two
  have hle : ∀ n : ℕ, 1 / (n : ℝ) ^ 3 ≤ 1 / (n : ℝ) ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
  calc ∑' n : ℕ, 1 / (n : ℝ) ^ 3 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := hs3.tsum_le_tsum hle h2.summable
    _ = π ^ 2 / 6 := h2.tsum_eq
    _ ≤ 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]

#print axioms sin_consts
#print axioms zeta3_re_le

/-- The constant in front of `A^(−s)` in PNT+'s long sum is at most `1/12` for `T < A`. -/
theorem dadaro_c_le {s : ℂ} (hT : 0 < s.im) {A : ℝ} (hTA : s.im < A) :
    ‖(if s.im / (2 * π * A) ≠ 0 then
        I / 2 * (1 / Complex.sin (↑π * ↑(s.im / (2 * π * A))) - 1 / (↑π * ↑(s.im / (2 * π * A))))
      else 0)‖ ≤ 1 / 12 := by
  have hA0 : 0 < A := by linarith
  have hne : s.im / (2 * π * A) ≠ 0 := by positivity
  rw [if_pos hne, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
  have hu : π * (s.im / (2 * π * A)) = s.im / (2 * A) := by field_simp
  rw [hu]
  have hu0 : 0 < s.im / (2 * A) := by positivity
  have hu1 : s.im / (2 * A) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨h0, h1, -⟩ := sin_consts hu0 hu1
  have e : (1 / ((Real.sin (s.im / (2 * A)) : ℝ) : ℂ) - 1 / ((s.im / (2 * A) : ℝ) : ℂ))
      = (((1 / Real.sin (s.im / (2 * A)) - 1 / (s.im / (2 * A))) : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, norm_div, norm_I, Complex.norm_ofNat]
  linarith

/-- The constant of PNT+'s error term is at most `1/2` on the line for `T < A`. -/
theorem dadaro_C_le {s : ℂ} (hs : s.re = 1 / 2) (hT : 0 < s.im) {A : ℝ} (hTA : s.im < A) :
    (if s.im / (2 * π * A) ≠ 0 then
        s.re / 2 * ((1 / Complex.sin ((π : ℂ) * ((s.im / (2 * π * A) : ℝ) : ℂ)) ^ 2).re
          - (1 / ((π : ℂ) * ((s.im / (2 * π * A) : ℝ) : ℂ)) ^ 2).re) +
          |s.im / (2 * π * A)| / (2 * π ^ 2) * (1 / (1 - |s.im / (2 * π * A)|) ^ 3 + 2 * (riemannZeta 3).re - 1)
      else s.re / 6) ≤ 1 / 2 := by
  have hA0 : 0 < A := by linarith
  have hne : s.im / (2 * π * A) ≠ 0 := by positivity
  rw [if_pos hne, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
  have key : ∀ r : ℝ, (1 / ((r : ℂ)) ^ 2).re = 1 / r ^ 2 := fun r => by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [key, key, hs]
  set ϑ := s.im / (2 * π * A) with hϑ
  have hϑ0 : 0 < ϑ := by positivity
  have hϑ6 : ϑ ≤ 1 / 6 := by
    rw [hϑ, div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  have hu : π * ϑ = s.im / (2 * A) := by rw [hϑ]; field_simp
  have hu0 : 0 < s.im / (2 * A) := by positivity
  have hu1 : s.im / (2 * A) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨-, -, h2⟩ := sin_consts hu0 hu1
  rw [hu, abs_of_pos hϑ0]
  have hz := zeta3_re_le
  have hcube : 1 / (1 - ϑ) ^ 3 ≤ 2 := by
    have : (1 / 2 : ℝ) ≤ (1 - ϑ) ^ 3 := by nlinarith [sq_nonneg (1 - ϑ)]
    rw [div_le_iff₀ (by positivity)]; linarith
  have hq : ϑ / (2 * π ^ 2) ≤ 1 / 108 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  have hq0 : 0 ≤ ϑ / (2 * π ^ 2) := by positivity
  have hb : 1 / (1 - ϑ) ^ 3 + 2 * (riemannZeta 3).re - 1 ≤ 5 := by linarith
  have t2 : ϑ / (2 * π ^ 2) * (1 / (1 - ϑ) ^ 3 + 2 * (riemannZeta 3).re - 1) ≤ 5 / 108 := by
    calc _ ≤ ϑ / (2 * π ^ 2) * 5 := mul_le_mul_of_nonneg_left hb hq0
      _ ≤ 1 / 108 * 5 := by linarith
      _ = 5 / 108 := by norm_num
  have t1 : 1 / 2 / 2 * (1 / Real.sin (s.im / (2 * A)) ^ 2 - 1 / (s.im / (2 * A)) ^ 2) ≤ 1 / 3 := by
    linarith
  linarith

#print axioms dadaro_c_le
#print axioms dadaro_C_le

/-- **Zeta on the line against the short sum and its mirror.** For `s = 1/2 + iT`, `M² < T/(2π) ≤ (M+1)²`,
the cut `x = M + 1/2` and a half-integer `A` with `T < A` and `3x < A`. -/
theorem zeta_err {s : ℂ} (hs : s.re = 1 / 2) (hT : 0 < s.im) {M : ℕ} {x A : ℝ} (hxdef : x = M + 1 / 2)
    (hc1 : (M : ℝ) ^ 2 < s.im / (2 * π)) (hc2 : s.im / (2 * π) ≤ ((M : ℝ) + 1) ^ 2)
    (hTA : s.im < A) (h3A : 3 * x < A) (hAh : A.IsHalfInteger) :
    ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s)
        - ratio s * ∑ k ∈ Finset.Icc 1 M, (k : ℂ) ^ (s - 1)‖
      ≤ x ^ (1 / 2 : ℝ) / ‖1 - s‖ + (headB s M x A + farB (s.im / (2 * π)) x A)
        + A ^ (-(1 / 2) : ℝ) / 12 + A ^ (-(3 / 2) : ℝ) / 2 := by
  have hx0 : 0 < x := by rw [hxdef]; positivity
  have hA0 : 0 < A := by linarith
  have hxA : x < A := by linarith
  have hxh : x.IsHalfInteger := ⟨M, by rw [hxdef]; push_cast; ring⟩
  have hA2 : 2 * (s.im / (2 * π)) ≤ A := by
    have : 2 * (s.im / (2 * π)) = s.im / π := by field_simp
    rw [this, div_le_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_three]
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hAτ : A > |s.im| / (2 * π) := by
    rw [abs_of_pos hT, gt_iff_lt, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  obtain ⟨E, hζ, hE⟩ := proposition_dadaro hs1 (by rw [hs]; norm_num) hA0 hAh hAτ
  obtain ⟨L, hL, hsum⟩ := lemma_abadusepoisson hxh.not_isInteger hAh.not_isInteger hxA hx0 hs1
  have hfl : ⌊x⌋₊ = M := by
    rw [Nat.floor_eq_iff hx0.le, hxdef]; constructor <;> linarith
  rw [hfl] at hsum
  have hMA : M ≤ ⌊A⌋₊ := Nat.le_floor (by linarith)
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊A⌋₊, (n : ℂ) ^ (-s)
      = ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) + ∑ n ∈ Finset.Ioc M ⌊A⌋₊, (n : ℂ) ^ (-s) := by
    have h := Finset.sum_Ioc_consecutive (fun n : ℕ => (n : ℂ) ^ (-s)) (Nat.zero_le M) hMA
    have e1 : Finset.Ioc 0 M = Finset.Icc 1 M := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    have e2 : Finset.Ioc 0 ⌊A⌋₊ = Finset.Icc 1 ⌊A⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [e1, e2] at h
    exact h.symm
  have hLb := L_bound hs hT hxdef hc1 hc2 hA2 h3A hAh hL
  have hcb := dadaro_c_le hT hTA
  have hCb := dadaro_C_le hs hT hTA
  set cθ := (if s.im / (2 * π * A) ≠ 0 then
        I / 2 * (1 / Complex.sin (↑π * ↑(s.im / (2 * π * A))) - 1 / (↑π * ↑(s.im / (2 * π * A))))
      else 0) with hcθ
  set R := ratio s * ∑ k ∈ Finset.Icc 1 M, (k : ℂ) ^ (s - 1) with hR
  have hid : riemannZeta s - ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) - R
      = -((x : ℂ) ^ (1 - s) / (1 - s)) + (L - R) - cθ * (A : ℂ) ^ (-s) + E := by
    rw [hζ, hsplit, hsum]; ring
  rw [hid]
  have n1 : ‖(x : ℂ) ^ (1 - s) / (1 - s)‖ = x ^ (1 / 2 : ℝ) / ‖1 - s‖ := by
    rw [norm_div, norm_cpow_eq_rpow_re_of_pos hx0]; congr 2; simp [hs]; norm_num
  have n3 : ‖cθ * (A : ℂ) ^ (-s)‖ ≤ A ^ (-(1 / 2) : ℝ) / 12 := by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hA0]
    have : (-s).re = -(1 / 2) := by simp [hs]
    rw [this]
    have hp : 0 ≤ A ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hA0.le _
    nlinarith
  have n4 : ‖E‖ ≤ A ^ (-(3 / 2) : ℝ) / 2 := by
    refine hE.trans ?_
    rw [show s.re + 1 = 3 / 2 by rw [hs]; norm_num, Real.rpow_neg hA0.le]
    have hp : 0 < A ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hA0 _
    rw [div_le_iff₀ hp]
    have e : (A ^ (3 / 2 : ℝ))⁻¹ / 2 * A ^ (3 / 2 : ℝ) = 1 / 2 := by field_simp
    rw [e]; exact hCb
  have t := norm_add_le (-((x : ℂ) ^ (1 - s) / (1 - s)) + (L - R) - cθ * (A : ℂ) ^ (-s)) E
  have t2 := norm_sub_le (-((x : ℂ) ^ (1 - s) / (1 - s)) + (L - R)) (cθ * (A : ℂ) ^ (-s))
  have t3 := norm_add_le (-((x : ℂ) ^ (1 - s) / (1 - s))) (L - R)
  rw [norm_neg, n1] at t3
  linarith

#print axioms zeta_err

end

end RSTotal
