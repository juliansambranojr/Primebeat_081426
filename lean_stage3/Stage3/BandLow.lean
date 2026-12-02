/-
BandLow — the main sum at the bottom of its band, for every M: each term `n = M − k` with its sign, the truncation
there as a sum with alternating signs, and the join of the top end of band `M` to the bottom end of band `M+1`.
Block T15 of `lean_stage3/design/table_to_proof.md`, design slug
`table_to_proof.md#t15`. 2026-12-01.

  phase_bandLo          1 ≤ M ⊢ ∃ E, |E| ≤ 1/bandLo M ∧ ∀ x,
                          cos(phaseTheta (bandLo M) − x) = cos(bandLo M·log M − π·M² − π/8 + E − x)
  ends_join             ⊢ |zTrunc (M+1) (bandLo (M+1)) − zTrunc M (bandHi M)| ≤ 2·(M+1)^(−1/2)/bandLo (M+1)
  low_term_cos          1 ≤ M ⊢ ∃ E, |E| ≤ 1/bandLo M ∧ ∀ k < M,
                          cos(phaseTheta (bandLo M) − bandLo M·log(M − k)) = (−1)^(M+k)·cos(π/8 − E − lowR M k)
  lowR_zero             ⊢ lowR M 0 = 0
  lowR_nonneg           k < M ⊢ 0 ≤ lowR M k
  zTrunc_bandLo_alt     1 ≤ M ⊢ ∃ E, |E| ≤ 1/bandLo M ∧ zTrunc M (bandLo M)
                          = (−1)^M·(2·Σ_{k<M} (−1)^k·(M − k)^(−1/2)·cos(π/8 − E − lowR M k) − M^(−1/2)·cos(π/8))

`lowR M k = bandLo M·(−log(1 − k/M) − k/M − (k/M)²/2)`, the logarithm's remainder after two terms, times the height.

The integers are used three times. `bandHi M = bandLo (M+1)`, so the two ends are one height. At `t = 2π·M²` the first
term of `−t·log(1 − k/M)` is `2π·M·k`, full turns. Its second term is `π·k²`, and `k²` has the parity of `k`.

`phase_bandLo` repeats the size part of `BandTop.top_term_cos` line for line; the cosine there was stated for one `x`.

OPEN: `0 < |zTrunc M (bandLo M)|`. After `zTrunc_bandLo_alt` the goal holds the sum over `k < M` of
`(−1)^k·(M − k)^(−1/2)·cos(π/8 − E − lowR M k)`. No phase of the Gamma factor and no full turn is left in it.
OPEN: the top end of band `M` follows from the bottom end of band `M+1` only where that one is above the bound of
`ends_join`.

Pinned: phase_bandLo, ends_join, low_term_cos, zTrunc_bandLo_alt.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.BandTop

namespace BandLow

open Complex BandTrunc SignData StirlingSeries BandTop

/-- The phase at the bottom of band `M`, against any `x`: one `E` for all `x`. -/
theorem phase_bandLo (M : ℕ) (hM : 1 ≤ M) :
    ∃ E : ℝ, |E| ≤ 1 / bandLo M ∧ ∀ x : ℝ,
      Real.cos (Stage3.phaseTheta (bandLo M) - x)
        = Real.cos (bandLo M * Real.log M - Real.pi * (M : ℝ) ^ 2 - Real.pi / 8 + E - x) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = bandLo M := ⟨_, rfl⟩
  have ht2 : t / 2 = Real.pi * (M : ℝ) ^ 2 := by rw [htd]; unfold bandLo; ring
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    nlinarith [Real.pi_gt_three]
  have ht0 : 0 < t := by linarith
  have hlog : Real.log (t / 2) = Real.log Real.pi + 2 * Real.log M := by
    rw [ht2, Real.log_mul Real.pi_pos.ne' (by positivity), Real.log_pow]
    push_cast; ring
  obtain ⟨y, hyd⟩ : ∃ y : ℝ, y = 1 / (2 * t) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hyd]; positivity
  have hy1 : y ≤ 1 / 2 := by
    rw [hyd, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hyt : y * t = 1 / 2 := by rw [hyd]; field_simp
  obtain ⟨hLre, hLim⟩ := log_one_sub_bounds hy0 hy1
  obtain ⟨Lre, hLred⟩ : ∃ a : ℝ, a = (log (1 + cx 0 (-y))).re := ⟨_, rfl⟩
  obtain ⟨Lim, hLimd⟩ : ∃ a : ℝ, a = (log (1 + cx 0 (-y))).im := ⟨_, rfl⟩
  rw [← hLred] at hLre
  rw [← hLimd] at hLim
  have him := im_stirMain3 ht0
  rw [← hyd, ← hLred, ← hLimd] at him
  have hball := im_logG_ball (t := t) (by rw [abs_of_pos ht0]; exact ht1)
  rw [abs_of_pos ht0] at hball
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = (Stirling.logG (zz t)).im - (stirMain 3 (zz t)).im := ⟨_, rfl⟩
  rw [← hεd] at hball
  have hsig := abs_sig3_le ht1
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = t / 2 * Lre - Lim / 4 + sig3 t + ε := ⟨_, rfl⟩
  refine ⟨E, ?_, ?_⟩
  · -- the size of E
    rw [← htd]
    have hy2 : y ^ 2 ≤ y / 2 := by nlinarith
    have b1 : |t / 2 * Lre| ≤ 1 / 8 / t := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t / 2)]
      have : t / 2 * y ^ 2 = 1 / 8 / t := by
        rw [hyd]; field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hLre (by positivity : (0 : ℝ) ≤ t / 2)]
    have b2 : |Lim / 4| ≤ 3 / 16 / t := by
      have hLa : |Lim| ≤ y + y ^ 2 := by
        have := abs_sub_abs_le_abs_sub Lim (-y)
        rw [sub_neg_eq_add, abs_neg, abs_of_nonneg hy0] at this
        linarith
      have h3 : y + y ^ 2 ≤ 3 / 4 / t := by
        have hyv : y = 1 / 2 / t := by rw [hyd]; field_simp
        have : y / 2 = 1 / 4 / t := by rw [hyv]; ring
        rw [hyv] at hy2 ⊢
        have : (1 : ℝ) / 2 / t + 1 / 2 / t / 2 = 3 / 4 / t := by ring
        linarith
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have : (3 : ℝ) / 16 / t = 3 / 4 / t / 4 := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (hLa.trans h3) (by norm_num)
    have b4 : |ε| ≤ 2 / 5 / t := by
      refine hball.trans ?_
      have ht3 : t ≤ t ^ 3 := by nlinarith [sq_nonneg t, mul_pos ht0 ht0]
      exact div_le_div_of_nonneg_left (by norm_num) ht0 ht3
    have hsum : |E| ≤ 1 / 8 / t + 3 / 16 / t + 1 / 4 / t + 2 / 5 / t := by
      rw [hEd]
      have t1 := abs_add_le (t / 2 * Lre - Lim / 4 + sig3 t) ε
      have t2 := abs_add_le (t / 2 * Lre - Lim / 4) (sig3 t)
      have t3 := abs_sub (t / 2 * Lre) (Lim / 4)
      linarith
    have hfin : (1 : ℝ) / 8 / t + 3 / 16 / t + 1 / 4 / t + 2 / 5 / t ≤ 1 / t := by
      have e : (1 : ℝ) / 8 / t + 3 / 16 / t + 1 / 4 / t + 2 / 5 / t = (77 / 80) / t := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (by norm_num) ht0.le
    exact hsum.trans hfin
  · intro x
    rw [← htd, cos_phaseTheta_sub]
    have hG : (Stirling.logG (zz t)).im = (stirMain 3 (zz t)).im + ε := by rw [hεd]; ring
    congr 1
    rw [hG, him, hEd]
    linear_combination (t / 2) * hlog - ht2

/-- The top end of band `M` and the bottom end of band `M+1` are the same height; the two truncations
differ there by at most `2·(M+1)^(−1/2)/bandLo (M+1)`. -/
theorem ends_join (M : ℕ) :
    |zTrunc (M + 1) (bandLo (M + 1)) - zTrunc M (bandHi M)|
      ≤ 2 * ((M : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / bandLo (M + 1) := by
  obtain ⟨E, hE, h⟩ := zTrunc_bandLo_split M
  have h2 := BandEnds.zTrunc_bandHi_eq M
  have hm : mainSum M (bandHi M) = 2 * ∑ n ∈ Finset.Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
      * Real.cos (Stage3.phaseTheta (bandLo (M + 1)) - bandLo (M + 1) * Real.log n) := by
    rw [bandHi_eq_bandLo_succ]; rfl
  have hw : (0 : ℝ) ≤ ((M : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by positivity
  have hd : zTrunc (M + 1) (bandLo (M + 1)) - zTrunc M (bandHi M)
      = (-1 : ℝ) ^ (M + 1) * ((M : ℝ) + 1) ^ (-(1 / 2 : ℝ))
        * (2 * (Real.cos (Real.pi / 8 - E) - Real.cos (Real.pi / 8))) := by
    rw [h, h2, hm]; push_cast; ring
  have hc := Real.abs_cos_sub_cos_le (Real.pi / 8 - E) (Real.pi / 8)
  have hc' : |Real.cos (Real.pi / 8 - E) - Real.cos (Real.pi / 8)| ≤ 1 / bandLo (M + 1) := by
    refine hc.trans ?_
    have : Real.pi / 8 - E - Real.pi / 8 = -E := by ring
    rw [this, abs_neg]; exact hE
  rw [hd, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hw, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc ((M : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (2 * |Real.cos (Real.pi / 8 - E) - Real.cos (Real.pi / 8)|)
      ≤ ((M : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (2 * (1 / bandLo (M + 1))) := by gcongr
    _ = 2 * ((M : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / bandLo (M + 1) := by ring

/-- The remainder of the logarithm after its first two terms, times the height. -/
noncomputable
def lowR (M k : ℕ) : ℝ :=
  bandLo M * (-Real.log (1 - (k : ℝ) / M) - (k : ℝ) / M - ((k : ℝ) / M) ^ 2 / 2)

/-- **The term `n = M − k` of the main sum at the bottom of band `M`.** One `E` for every `k < M`. -/
theorem low_term_cos (M : ℕ) (hM : 1 ≤ M) :
    ∃ E : ℝ, |E| ≤ 1 / bandLo M ∧ ∀ k : ℕ, k < M →
      Real.cos (Stage3.phaseTheta (bandLo M) - bandLo M * Real.log ((M - k : ℕ) : ℝ))
        = (-1 : ℝ) ^ (M + k) * Real.cos (Real.pi / 8 - E - lowR M k) := by
  obtain ⟨E, hE, h⟩ := phase_bandLo M hM
  refine ⟨E, hE, fun k hk => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hkM : (k : ℝ) < M := by exact_mod_cast hk
  have hcast : ((M - k : ℕ) : ℝ) = (M : ℝ) * (1 - (k : ℝ) / M) := by
    rw [Nat.cast_sub hk.le]; field_simp
  have h1 : (0 : ℝ) < 1 - (k : ℝ) / M := by
    rw [sub_pos, div_lt_one hM0]; exact hkM
  have hlog : Real.log ((M - k : ℕ) : ℝ) = Real.log M + Real.log (1 - (k : ℝ) / M) := by
    rw [hcast, Real.log_mul hM0.ne' h1.ne']
  have harg : bandLo M * Real.log M - Real.pi * (M : ℝ) ^ 2 - Real.pi / 8 + E
        - bandLo M * Real.log ((M - k : ℕ) : ℝ)
      = -(Real.pi / 8 - E - lowR M k) + ((2 * M * k + k ^ 2 + M ^ 2 : ℕ) : ℝ) * Real.pi
        - ((M ^ 2 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hlog]; unfold lowR bandLo; push_cast; field_simp; ring
  rw [h, harg, Real.cos_sub_nat_mul_two_pi, Real.cos_add_nat_mul_pi, Real.cos_neg]
  congr 1
  rw [neg_one_pow_eq_pow_mod_two (n := 2 * M * k + k ^ 2 + M ^ 2), neg_one_pow_eq_pow_mod_two (n := M + k)]
  congr 1
  have : (2 * M * k + k ^ 2 + M ^ 2) % 2 = (k * k + M * M) % 2 := by
    have e : 2 * M * k + k ^ 2 + M ^ 2 = k * k + M * M + 2 * (M * k) := by ring
    rw [e, Nat.add_mul_mod_self_left]
  rw [this, Nat.add_mod, Nat.mul_mod k k, Nat.mul_mod M M, Nat.add_mod M k]
  rcases Nat.mod_two_eq_zero_or_one M with a | a <;> rcases Nat.mod_two_eq_zero_or_one k with b | b <;>
    simp [a, b]

/-- At `k = 0` the remainder is zero. -/
theorem lowR_zero (M : ℕ) : lowR M 0 = 0 := by
  unfold lowR; simp

/-- The remainder is nonnegative for `k < M`. -/
theorem lowR_nonneg (M k : ℕ) (hk : k < M) : 0 ≤ lowR M k := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hkM : (k : ℝ) < M := by exact_mod_cast hk
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (k : ℝ) / M := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one hM0]; exact hkM
  have hb : 0 ≤ bandLo M := bandLo_nonneg M
  unfold lowR; rw [← hu]
  refine mul_nonneg hb ?_
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := u) (by rw [abs_of_nonneg hu0]; exact hu1)
  have hle := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
  simp [Finset.sum_range_succ] at hle
  linarith

/-- **`zTrunc M` at the bottom of its band, as a sum with alternating signs.** The index is `k = M − n`. -/
theorem zTrunc_bandLo_alt (M : ℕ) (hM : 1 ≤ M) :
    ∃ E : ℝ, |E| ≤ 1 / bandLo M ∧
      zTrunc M (bandLo M)
        = (-1 : ℝ) ^ M * (2 * ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * ((M - k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
              * Real.cos (Real.pi / 8 - E - lowR M k)
            - (M : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Real.pi / 8)) := by
  obtain ⟨E, hE, h⟩ := low_term_cos M hM
  refine ⟨E, hE, ?_⟩
  rw [BandEnds.zTrunc_bandLo_eq M hM]
  have hre : mainSum M (bandLo M)
      = 2 * ∑ k ∈ Finset.range M, ((M - k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
          * Real.cos (Stage3.phaseTheta (bandLo M) - bandLo M * Real.log ((M - k : ℕ) : ℝ)) := by
    unfold mainSum
    congr 1
    rw [Finset.range_eq_Ico,
      Finset.sum_Ico_reflect (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))
        * Real.cos (Stage3.phaseTheta (bandLo M) - bandLo M * Real.log (n : ℝ))) 0 (m := M) (n := M) (by omega)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hre]
  have hs : ∑ k ∈ Finset.range M, ((M - k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
        * Real.cos (Stage3.phaseTheta (bandLo M) - bandLo M * Real.log ((M - k : ℕ) : ℝ))
      = (-1 : ℝ) ^ M * ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * ((M - k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
          * Real.cos (Real.pi / 8 - E - lowR M k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [h k (Finset.mem_range.mp hk), pow_add]; ring
  rw [hs, pow_succ]; ring

/-- info: 'BandLow.phase_bandLo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms phase_bandLo

/-- info: 'BandLow.ends_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ends_join

/-- info: 'BandLow.low_term_cos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms low_term_cos

/-- info: 'BandLow.zTrunc_bandLo_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zTrunc_bandLo_alt

end BandLow
