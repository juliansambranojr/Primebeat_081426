/-
BandAligned — the truncation at the heights where its sine sum is zero, for every M: the pair sum, the spacing of
the integers, and what they give.
Block T11 of `lean_stage3/design/table_to_proof.md`, design slug
`table_to_proof.md#t11`. 2026-12-01.

  sq_add_sq                 ⊢ (cosine sum)² + (sine sum)² = the double sum over (m, n) of (mn)^(−1/2)·cos(t·(log m − log n))
  double_sum_split          ⊢ that double sum = Σ 1/m + the pairs m ≠ n
  one_le_harmonic           1 ≤ M ⊢ 1 ≤ Σ 1/m
  log_le_harmonic           ⊢ log (M + 1) ≤ Σ 1/m
  roundTerm_sq_le           1 ≤ M, bandLo M < t ⊢ (roundTerm M t)² ≤ c0² / M
  log_sub_log_ge            1 ≤ m < n ⊢ (n − m)/n ≤ log n − log m
  abs_log_sub_log_ge        m ≠ n ⊢ 1 ≤ |m − n| ∧ |m − n| / max m n ≤ |log m − log n|
  abs_integral_cos_le       c ≠ 0 ⊢ |∫_a^b cos(t·c) dt| ≤ 2/|c|
  abs_integral_pair_le      m ≠ n ⊢ the pair's integral over band M ≤ its weight · 2·max m n / |m − n|
  abs_integral_pairs_le     ⊢ the same for the whole pair sum
  zTrunc_pos_of_pairs       sine sum = 0, hgoal ⊢ 0 < |zTrunc M t|

The sizes. `sq_add_sq` and `double_sum_split` hold for any phases; they rewrite the goal and lose nothing.
`abs_integral_pairs_le` is the first step that uses the integers: different integers are at least 1 apart, so a
pair's frequency `log m − log n` is away from zero and its cosine has a bounded integral over the band.

`hgoal` is the goal that did not close: `(roundTerm M t)²/4 − Σ 1/m < the pair sum`. It is a hypothesis of
`zTrunc_pos_of_pairs` and is proved for no `M`. By `sq_add_sq` it says the cosine sum is larger in size than half
the rounding term, so steps on the pair sum rewrote the goal. `abs_integral_pairs_le` bounds the pair sum's
integral over the band; `hgoal` speaks of one height.

The rule fails the count: measured in unit 0699, it gives fewer points than the band has zeros from band 3 on.

What the next slice needs: nothing from this rule; the rule that gives a full run is `BandEnds`'s.

Pinned: sq_add_sq, abs_integral_pairs_le, zTrunc_pos_of_pairs.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.BandTrunc

namespace BandAligned

open Finset BandTrunc

noncomputable section


/-- STEP 1. The signed values, squared: the cosine sum squared plus the sine sum squared is the double sum over
pairs, with the phase gone. For every `M`. -/
theorem sq_add_sq (M : ℕ) (t : ℝ) :
    (∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta t - t * Real.log n)) ^ 2
      + (∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (Stage3.phaseTheta t - t * Real.log n)) ^ 2
      = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
          (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n)) := by
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl (fun m _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl (fun n _ => ?_)
  have h : t * (Real.log m - Real.log n)
      = (Stage3.phaseTheta t - t * Real.log n) - (Stage3.phaseTheta t - t * Real.log m) := by ring
  have hc := Real.cos_sub (Stage3.phaseTheta t - t * Real.log n) (Stage3.phaseTheta t - t * Real.log m)
  rw [h, hc]
  ring

/-- STEP 2. The double sum is its diagonal, the harmonic sum, plus the pairs `m ≠ n`. For every `M`. -/
theorem double_sum_split (M : ℕ) (t : ℝ) :
    ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M,
        (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n))
      = ∑ m ∈ Icc 1 M, (m : ℝ)⁻¹
        + ∑ m ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).erase m,
          (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n)) := by
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl (fun m hm => ?_)
  have hm0 : (0 : ℝ) < m := by
    have := (mem_Icc.mp hm).1
    exact_mod_cast this
  rw [← Finset.add_sum_erase _ _ hm]
  congr 1
  rw [sub_self, mul_zero, Real.cos_zero, mul_one, ← Real.rpow_add hm0]
  norm_num [Real.rpow_neg_one]

/-- STEP 3. The diagonal is at least one. -/
theorem one_le_harmonic (M : ℕ) (hM : 1 ≤ M) : (1 : ℝ) ≤ ∑ m ∈ Icc 1 M, (m : ℝ)⁻¹ := by
  have h := Finset.single_le_sum (f := fun m : ℕ => (m : ℝ)⁻¹) (s := Icc 1 M)
    (fun m _ => inv_nonneg.mpr (Nat.cast_nonneg m)) (mem_Icc.mpr ⟨le_refl 1, hM⟩)
  simpa using h

/-- STEP 2 of the fix. The diagonal grows: it is at least `log (M + 1)`. -/
theorem log_le_harmonic (M : ℕ) : Real.log ((M : ℝ) + 1) ≤ ∑ m ∈ Icc 1 M, (m : ℝ)⁻¹ := by
  have h := log_add_one_le_harmonic M
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

/-- STEP 3 of the fix. In band `M` the rounding term squared is at most `c0² / M`. -/
theorem roundTerm_sq_le (M : ℕ) (hM : 1 ≤ M) {t : ℝ} (h1 : bandLo M < t) :
    (roundTerm M t) ^ 2 ≤ (c0 (roundP M t)) ^ 2 / M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hu : (M : ℝ) ^ 2 < t / (2 * Real.pi) := by
    rw [lt_div_iff₀ hπ]
    unfold bandLo at h1
    linarith
  have hu0 : (0 : ℝ) < t / (2 * Real.pi) := lt_trans (by positivity) hu
  have hpow : ((t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))) ^ 2 ≤ (M : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
    have e : (-(1 / 4 : ℝ)) * ((2 : ℕ) : ℝ) = -(1 / 2) := by norm_num
    rw [e]
    have h2 : (t / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) ≤ ((M : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hu.le (by norm_num)
    have h3 : ((M : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = (M : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
      norm_num [Real.rpow_neg_one]
    rw [h3] at h2
    exact h2
  unfold roundTerm
  have hs : ((-1 : ℝ) ^ (M + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e : ((-1 : ℝ) ^ (M + 1) * (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) * c0 (roundP M t)) ^ 2
      = ((t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))) ^ 2 * (c0 (roundP M t)) ^ 2 := by
    rw [mul_pow, mul_pow, hs, one_mul]
  have e2 : (c0 (roundP M t)) ^ 2 / (M : ℝ) = (M : ℝ)⁻¹ * (c0 (roundP M t)) ^ 2 := div_eq_inv_mul _ _
  rw [e, e2]
  exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

/-- INTEGER STEP 1. Two different integers differ by at least 1, so their logarithms are apart:
for `m < n`, `log n − log m ≥ (n − m) / n`. -/
theorem log_sub_log_ge {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ((n : ℝ) - m) / n ≤ Real.log n - Real.log m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := lt_trans hm0 (by exact_mod_cast hmn)
  have h := Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
  rw [Real.log_div hm0.ne' hn0.ne'] at h
  have e : ((n : ℝ) - m) / n = 1 - m / n := by field_simp
  rw [e]
  linarith

/-- INTEGER STEP 1, both orders: for `m ≠ n`, `|m − n| / max m n ≤ |log m − log n|`, and `1 ≤ |m − n|`. -/
theorem abs_log_sub_log_ge {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    1 ≤ |(m : ℝ) - n| ∧ |(m : ℝ) - n| / (max m n : ℕ) ≤ |Real.log m - Real.log n| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := log_sub_log_ge hm h
    have hge : (1 : ℝ) ≤ (n : ℝ) - m := by
      have : m + 1 ≤ n := h
      have : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      push_cast at this; linarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e : |(m : ℝ) - n| = (n : ℝ) - m := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [e, max_eq_right h.le, abs_sub_comm, abs_of_nonneg (le_trans (div_nonneg (by linarith) hn0.le) h1)]
    exact ⟨hge, h1⟩
  · have h1 := log_sub_log_ge hn h
    have hge : (1 : ℝ) ≤ (m : ℝ) - n := by
      have : n + 1 ≤ m := h
      have : ((n + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
      push_cast at this; linarith
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have e : |(m : ℝ) - n| = (m : ℝ) - n := abs_of_nonneg (by linarith)
    rw [e, max_eq_left h.le, abs_of_nonneg (le_trans (div_nonneg (by linarith) hm0.le) h1)]
    exact ⟨hge, h1⟩

/-- INTEGER STEP 2. A cosine of nonzero frequency `c` has an integral of size at most `2 / |c|` over any interval. -/
theorem abs_integral_cos_le (a b c : ℝ) (hc : c ≠ 0) :
    |∫ t in a..b, Real.cos (t * c)| ≤ 2 / |c| := by
  have h : ∫ t in a..b, Real.cos (t * c) = (Real.sin (b * c) - Real.sin (a * c)) / c := by
    rw [intervalIntegral.integral_comp_mul_right (fun x => Real.cos x) hc, integral_cos, smul_eq_mul]
    field_simp
  rw [h, abs_div]
  have h2 : |Real.sin (b * c) - Real.sin (a * c)| ≤ 2 := by
    have := abs_sub (Real.sin (b * c)) (Real.sin (a * c))
    linarith [Real.abs_sin_le_one (b * c), Real.abs_sin_le_one (a * c)]
  exact div_le_div_of_nonneg_right h2 (abs_nonneg c)

/-- INTEGER STEP 3. Over band `M`, each pair `m ≠ n` of the pair sum has an integral of size at most
`2 · max m n / |m − n|`, times its weight. This is where the spacing of the integers is used. -/
theorem abs_integral_pair_le (M : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hne : m ≠ n) :
    |∫ t in bandLo M..bandHi M,
        (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n))|
      ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * (max m n : ℕ) / |(m : ℝ) - n|) := by
  obtain ⟨hd1, hsp⟩ := abs_log_sub_log_ge hm hn hne
  have hmax : (0 : ℝ) < (max m n : ℕ) := by
    have : 1 ≤ max m n := le_trans hm (le_max_left m n)
    exact_mod_cast this
  have hd0 : (0 : ℝ) < |(m : ℝ) - n| := lt_of_lt_of_le one_pos hd1
  have hq0 : 0 < |(m : ℝ) - n| / (max m n : ℕ) := div_pos hd0 hmax
  have hc0 : 0 < |Real.log m - Real.log n| := lt_of_lt_of_le hq0 hsp
  have hc : Real.log m - Real.log n ≠ 0 := abs_pos.mp hc0
  have hw : 0 ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hw]
  refine mul_le_mul_of_nonneg_left ?_ hw
  refine le_trans (abs_integral_cos_le _ _ _ hc) ?_
  have h2 : (2 : ℝ) / |Real.log m - Real.log n| ≤ 2 / (|(m : ℝ) - n| / (max m n : ℕ)) :=
    div_le_div_of_nonneg_left (by norm_num) hq0 hsp
  have e : (2 : ℝ) / (|(m : ℝ) - n| / (max m n : ℕ)) = 2 * (max m n : ℕ) / |(m : ℝ) - n| := by
    field_simp
  rw [e] at h2
  exact h2

/-- INTEGER STEP 4. The integral of the whole pair sum over band `M` is at most the sum over pairs of the
weight times `2 · max m n / |m − n|`. For every `M`. -/
theorem abs_integral_pairs_le (M : ℕ) :
    |∫ t in bandLo M..bandHi M, ∑ m ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).erase m,
        (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n))|
      ≤ ∑ m ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).erase m,
        (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * (max m n : ℕ) / |(m : ℝ) - n|) := by
  have hint : ∀ m n : ℕ, IntervalIntegrable (fun t : ℝ =>
      (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n)))
      MeasureTheory.volume (bandLo M) (bandHi M) := fun m n =>
    (by fun_prop : Continuous fun t : ℝ =>
      (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n))).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun m _ =>
    (by fun_prop : Continuous fun t : ℝ => ∑ n ∈ (Icc 1 M).erase m,
      (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n))).intervalIntegrable _ _)]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun m hm => ?_))
  rw [intervalIntegral.integral_finsetSum (fun n _ => hint m n)]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun n hn => ?_))
  have hn' := Finset.mem_erase.mp hn
  exact abs_integral_pair_le M (mem_Icc.mp hm).1 (mem_Icc.mp hn'.2).1 (Ne.symm hn'.1)

/-- **What the steps leave.** At a height where the sine sum is zero, if the pair sum is above the rounding term
squared over four less the harmonic sum, then `zTrunc M` does not vanish there. The hypothesis `hgoal` is the goal
that did not close; it is proved for no `M`. -/
theorem zTrunc_pos_of_pairs (M : ℕ) {t : ℝ}
    (hI : ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sin (Stage3.phaseTheta t - t * Real.log n) = 0)
    (hgoal : (roundTerm M t) ^ 2 / 4 - ∑ m ∈ Icc 1 M, (m : ℝ)⁻¹
      < ∑ m ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).erase m,
          (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n))) :
    0 < |zTrunc M t| := by
  have hsq := sq_add_sq M t
  rw [hI, double_sum_split] at hsq
  by_contra h0
  have hz : zTrunc M t = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp h0) (abs_nonneg _))
  unfold zTrunc mainSum at hz
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
      * Real.cos (Stage3.phaseTheta t - t * Real.log n) := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : ℝ, H = ∑ m ∈ Icc 1 M, (m : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨off, hoffd⟩ : ∃ off : ℝ, off = ∑ m ∈ Icc 1 M, ∑ n ∈ (Icc 1 M).erase m,
      (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * (Real.log m - Real.log n)) := ⟨_, rfl⟩
  rw [← hC] at hz hsq
  rw [← hHd, ← hoffd] at hsq hgoal
  norm_num at hsq
  have hCr : C = -(roundTerm M t) / 2 := by linarith
  rw [hCr] at hsq
  linarith [hsq]

/-- info: 'BandAligned.sq_add_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sq_add_sq

/-- info: 'BandAligned.abs_integral_pairs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_integral_pairs_le

/-- info: 'BandAligned.zTrunc_pos_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zTrunc_pos_of_pairs

end

end BandAligned
