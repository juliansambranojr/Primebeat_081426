/-
BandExtrema — the truncation of band M at its extrema, for every M: the slopes, the equation, and what it gives.
Block T10 of `lean_stage3/design/table_to_proof.md`, design slug
`table_to_proof.md#t10`. 2026-12-01.

  hasDerivAt_phaseTheta        ⊢ phaseTheta has slope phasePoint t / 2 − log π / 2 at t
  hasDerivAt_mainSum           ⊢ mainSum M has slope 2·Σ_{1 ≤ n ≤ M} n^(−1/2)·(−sin φ_n·ω_n) at t
  hasDerivAt_roundTerm         0 < t, cos(2π·roundP M t) ≠ 0 ⊢ roundTerm M has a slope at t
  extremum_eq                  the same, deriv (zTrunc M) t = 0 ⊢ 2·Σ_{1 ≤ n ≤ M} n^(−1/2)·sin φ_n·ω_n = deriv (roundTerm M) t
  extremum_identity            1 ≤ M, the same ⊢ θ'²·((zTrunc − roundTerm)/2 − Tc)² + (r'/2 − Ts)² = θ'²
  abs_zTrunc_ge_at_extremum    1 ≤ M, bandLo M < t, the same ⊢ 2·√(θ'² − (r'/2 − Ts)²) ≤ |θ'|·(|zTrunc| + |roundTerm| + 2·|Tc|)
  abs_Tc_le, abs_Ts_le         ⊢ each sum is at most the sum of its weights
  zTrunc_pos_of_tails          the same, and hgoal ⊢ 0 < |zTrunc M t|

Here `φ_n = phaseTheta t − t·log n`, `ω_n = phasePoint t / 2 − log π / 2 − log n`, `θ' = ω_1`, `r' = deriv (roundTerm M) t`,
and `Tc`, `Ts` are the cosine and sine sums over `n` from 2 to `M`.

The sizes. `extremum_identity` solves the term `n = 1` from the value and from the equation and joins them with
`cos² + sin² = 1`; nothing is lost there. `abs_Tc_le` bounds `|Tc|` by `Σ_{2 ≤ n ≤ M} n^(−1/2)`, which is
`0.7071 + 0.5774 = 1.2845` at `M = 3` and grows like `2√M`, while `zTrunc_pos_of_tails` needs `2·|Tc|` below 2.
LOST FACTOR: the size step loses a factor that grows like `√M`. The route through the sizes of the terms fails from
`M = 3`; the goal needs the signs of the terms.

`hgoal` is the goal that did not close. It is a hypothesis of `zTrunc_pos_of_tails` and is proved for no `M`.
The extrema are one rule for the points; a band can hold one more zero than extrema, so they are not a full run.

What the next slice needs: the sizes of `Tc` and `Ts` at the points of a run, with their signs.

Pinned: extremum_eq, extremum_identity, abs_zTrunc_ge_at_extremum, zTrunc_pos_of_tails.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.BandTrunc

namespace BandExtrema

open Finset BandTrunc

noncomputable section

/-- **The slope of the phase.** -/
theorem hasDerivAt_phaseTheta (t : ℝ) :
    HasDerivAt Stage3.phaseTheta (Stage3.phasePoint t / 2 - Real.log Real.pi / 2) t := by
  have h1 : HasDerivAt (fun T : ℝ => ∫ u in (0 : ℝ)..T, Stage3.phasePoint u) (Stage3.phasePoint t) t :=
    intervalIntegral.integral_hasDerivAt_right (Stage3.intervalIntegrable_phasePoint 0 t)
      (Stage3.continuous_phasePoint.stronglyMeasurableAtFilter _ _)
      Stage3.continuous_phasePoint.continuousAt
  have h2 : HasDerivAt (fun T : ℝ => T / 2 * Real.log Real.pi) (1 / 2 * Real.log Real.pi) t :=
    ((hasDerivAt_id t).div_const 2).mul_const (Real.log Real.pi)
  have h3 : HasDerivAt (fun T : ℝ => (1 / 2) * (∫ u in (0 : ℝ)..T, Stage3.phasePoint u)
      - T / 2 * Real.log Real.pi) ((1 / 2) * Stage3.phasePoint t - 1 / 2 * Real.log Real.pi) t :=
    (h1.const_mul (1 / 2)).sub h2
  have e : Stage3.phaseTheta = fun T : ℝ => (1 / 2) * (∫ u in (0 : ℝ)..T, Stage3.phasePoint u)
      - T / 2 * Real.log Real.pi := by
    funext T; rfl
  rw [e]
  convert h3 using 1
  ring

/-- The slope of the truncation of band `M`, for every `M`. -/
theorem hasDerivAt_mainSum (M : ℕ) (t : ℝ) :
    HasDerivAt (mainSum M)
      (2 * ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
        * (-Real.sin (Stage3.phaseTheta t - t * Real.log n)
          * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))) t := by
  have hterm : ∀ n ∈ Icc 1 M, HasDerivAt
      (fun T : ℝ => (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta T - T * Real.log n))
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (-Real.sin (Stage3.phaseTheta t - t * Real.log n)
        * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))) t := by
    intro n _
    have hin : HasDerivAt (fun T : ℝ => Stage3.phaseTheta T - T * Real.log n)
        (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n) t := by
      have hb : HasDerivAt (fun T : ℝ => T * Real.log n) (Real.log n) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.log n)
      exact (hasDerivAt_phaseTheta t).fun_sub hb
    exact (hin.cos).const_mul _
  have hsum := HasDerivAt.fun_sum hterm
  have h := hsum.const_mul 2
  exact h

/-- STEP 1. The slope of the rounding term of band `M`, for every `M`, at a height `t > 0` where the
denominator of `c0` does not vanish. -/
theorem hasDerivAt_roundTerm (M : ℕ) {t : ℝ} (ht : 0 < t)
    (hc : Real.cos (2 * Real.pi * roundP M t) ≠ 0) :
    ∃ r' : ℝ, HasDerivAt (roundTerm M) r' t := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hu0 : t / (2 * Real.pi) ≠ 0 := (div_pos ht hπ).ne'
  have hu : HasDerivAt (fun T : ℝ => T / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
    simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
  have ha := hu.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hu0)
  have hp : HasDerivAt (fun T : ℝ => Real.sqrt (T / (2 * Real.pi)) - (M : ℝ))
      (1 / (2 * Real.pi) / (2 * Real.sqrt (t / (2 * Real.pi)))) t := (hu.sqrt hu0).sub_const _
  have hin : HasDerivAt (fun T : ℝ => 2 * Real.pi
      * ((Real.sqrt (T / (2 * Real.pi)) - (M : ℝ)) ^ 2 - (Real.sqrt (T / (2 * Real.pi)) - (M : ℝ)) - 1 / 16))
      (2 * Real.pi * (2 * (Real.sqrt (t / (2 * Real.pi)) - (M : ℝ)) ^ (2 - 1)
        * (1 / (2 * Real.pi) / (2 * Real.sqrt (t / (2 * Real.pi))))
        - 1 / (2 * Real.pi) / (2 * Real.sqrt (t / (2 * Real.pi))))) t := by
    have := (((hp.pow 2).fun_sub hp).sub_const (1 / 16)).const_mul (2 * Real.pi)
    simpa using this
  have hN := hin.cos
  have hD := (hp.const_mul (2 * Real.pi)).cos
  have hc' : Real.cos (2 * Real.pi * (Real.sqrt (t / (2 * Real.pi)) - (M : ℝ))) ≠ 0 := hc
  have hq := hN.fun_div hD hc'
  have hr := (ha.fun_mul hq).const_mul ((-1 : ℝ) ^ (M + 1))
  have e : roundTerm M = fun T : ℝ => (-1 : ℝ) ^ (M + 1) * ((T / (2 * Real.pi)) ^ (-(1 / 4 : ℝ))
      * (Real.cos (2 * Real.pi * ((Real.sqrt (T / (2 * Real.pi)) - (M : ℝ)) ^ 2
          - (Real.sqrt (T / (2 * Real.pi)) - (M : ℝ)) - 1 / 16))
        / Real.cos (2 * Real.pi * (Real.sqrt (T / (2 * Real.pi)) - (M : ℝ))))) := by
    funext T
    unfold roundTerm c0 roundP
    ring
  rw [e]
  exact ⟨_, hr⟩

/-- STEP 2. The equation at an extremum of `zTrunc M`, for every `M`. -/
theorem extremum_eq (M : ℕ) {t : ℝ} (ht : 0 < t)
    (hc : Real.cos (2 * Real.pi * roundP M t) ≠ 0) (hd : deriv (zTrunc M) t = 0) :
    2 * ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
        * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
          * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))
      = deriv (roundTerm M) t := by
  obtain ⟨r', hr⟩ := hasDerivAt_roundTerm M ht hc
  have hz : HasDerivAt (zTrunc M) _ t := (hasDerivAt_mainSum M t).fun_add hr
  have h0 := hz.deriv
  rw [hd] at h0
  rw [hr.deriv]
  have hneg : ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
        * (-Real.sin (Stage3.phaseTheta t - t * Real.log n)
          * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))
      = -∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
        * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
          * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  rw [hneg] at h0
  linarith

/-- STEP 3. The equation used on the size: the term `n = 1` is solved from the value and from the equation, and
`cos² + sin² = 1` joins them. For every `M ≥ 1`. -/
theorem extremum_identity (M : ℕ) (hM : 1 ≤ M) {t : ℝ} (ht : 0 < t)
    (hc : Real.cos (2 * Real.pi * roundP M t) ≠ 0) (hd : deriv (zTrunc M) t = 0) :
    (Stage3.phasePoint t / 2 - Real.log Real.pi / 2) ^ 2
        * ((zTrunc M t - roundTerm M t) / 2
          - ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta t - t * Real.log n)) ^ 2
      + (deriv (roundTerm M) t / 2
          - ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
            * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
              * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))) ^ 2
      = (Stage3.phasePoint t / 2 - Real.log Real.pi / 2) ^ 2 := by
  have heq := extremum_eq M ht hc hd
  have hsC := Finset.sum_Ioc_add_eq_sum_Icc (f := fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))
    * Real.cos (Stage3.phaseTheta t - t * Real.log n)) hM
  have hsS := Finset.sum_Ioc_add_eq_sum_Icc (f := fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))
    * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
      * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))) hM
  simp only [Nat.cast_one, Real.one_rpow, Real.log_one, mul_zero, sub_zero, one_mul] at hsC hsS
  have hval : zTrunc M t - roundTerm M t
      = 2 * ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta t - t * Real.log n) := by
    unfold zTrunc mainSum
    ring
  rw [hval, ← hsC, ← heq, ← hsS]
  have hcs := Real.cos_sq_add_sin_sq (Stage3.phaseTheta t)
  have e1 : (2 * (∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta t - t * Real.log n)
        + Real.cos (Stage3.phaseTheta t))) / 2
      - ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta t - t * Real.log n)
      = Real.cos (Stage3.phaseTheta t) := by ring
  have e2 : (2 * (∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
          * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
            * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))
        + Real.sin (Stage3.phaseTheta t) * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2))) / 2
      - ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
          * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
            * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))
      = Real.sin (Stage3.phaseTheta t) * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2) := by ring
  rw [e1, e2]
  linear_combination (Stage3.phasePoint t / 2 - Real.log Real.pi / 2) ^ 2 * hcs

/-- THE STEP, with `M` free: the lower bound that the extremum equation gives. -/
theorem abs_zTrunc_ge_at_extremum (M : ℕ) (hM : 1 ≤ M) {t : ℝ} (h1 : bandLo M < t)
    (hc : Real.cos (2 * Real.pi * roundP M t) ≠ 0) (hd : deriv (zTrunc M) t = 0) :
    2 * Real.sqrt ((Stage3.phasePoint t / 2 - Real.log Real.pi / 2) ^ 2
        - (deriv (roundTerm M) t / 2
          - ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
            * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
              * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))) ^ 2)
      ≤ |Stage3.phasePoint t / 2 - Real.log Real.pi / 2|
        * (|zTrunc M t| + |roundTerm M t|
          + 2 * |∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
              * Real.cos (Stage3.phaseTheta t - t * Real.log n)|) := by
  have ht : 0 < t := lt_of_le_of_lt (bandLo_nonneg M) h1
  have hid := extremum_identity M hM ht hc hd
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Stage3.phasePoint t / 2 - Real.log Real.pi / 2 := ⟨_, rfl⟩
  obtain ⟨Tc, hTc⟩ : ∃ Tc : ℝ, Tc = ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
      * Real.cos (Stage3.phaseTheta t - t * Real.log n) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = deriv (roundTerm M) t / 2
      - ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
        * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
          * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n)) := ⟨_, rfl⟩
  rw [← hY, ← hTc, ← hw] at hid ⊢
  have hX : w ^ 2 - Y ^ 2 = (w * ((zTrunc M t - roundTerm M t) / 2 - Tc)) ^ 2 := by
    rw [mul_pow]; linarith
  rw [hX, Real.sqrt_sq_eq_abs, abs_mul]
  have habs : |(zTrunc M t - roundTerm M t) / 2 - Tc| ≤ (|zTrunc M t| + |roundTerm M t|) / 2 + |Tc| := by
    have h3 : |(zTrunc M t - roundTerm M t) / 2| ≤ (|zTrunc M t| + |roundTerm M t|) / 2 := by
      rw [abs_div, abs_two]
      exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
    exact le_trans (abs_sub _ _) (by linarith)
  have := mul_le_mul_of_nonneg_left habs (abs_nonneg w)
  linarith

/-- STEP 4. The cosine sum by sizes, for every `M`. -/
theorem abs_Tc_le (M : ℕ) (t : ℝ) :
    |∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta t - t * Real.log n)|
      ≤ ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun n _ => ?_))
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.abs_cos_le_one _)

/-- STEP 4, the sine sum by sizes, for every `M`. -/
theorem abs_Ts_le (M : ℕ) (t : ℝ) :
    |∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
        * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
          * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))|
      ≤ ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
        * |Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n| := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun n _ => ?_))
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)

/-- **What steps 1 to 4 leave.** If the rounding term and the cosine sum, weighted by the slope of the phase, stay
below the square root that the sine sum leaves, then `zTrunc M` does not vanish at the extremum. The hypothesis `hgoal`
is the goal that did not close; it is proved for no `M`. -/
theorem zTrunc_pos_of_tails (M : ℕ) (hM : 1 ≤ M) {t : ℝ} (h1 : bandLo M < t)
    (hc : Real.cos (2 * Real.pi * roundP M t) ≠ 0) (hd : deriv (zTrunc M) t = 0)
    (hgoal : |Stage3.phasePoint t / 2 - Real.log Real.pi / 2|
        * (|roundTerm M t|
          + 2 * |∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
              * Real.cos (Stage3.phaseTheta t - t * Real.log n)|)
      < 2 * Real.sqrt ((Stage3.phasePoint t / 2 - Real.log Real.pi / 2) ^ 2
        - (deriv (roundTerm M) t / 2
          - ∑ n ∈ Ioc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ))
            * (Real.sin (Stage3.phaseTheta t - t * Real.log n)
              * (Stage3.phasePoint t / 2 - Real.log Real.pi / 2 - Real.log n))) ^ 2)) :
    0 < |zTrunc M t| := by
  have hb := abs_zTrunc_ge_at_extremum M hM h1 hc hd
  by_contra h0
  have hz : |zTrunc M t| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
  rw [hz, zero_add] at hb
  linarith

/-- info: 'BandExtrema.extremum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extremum_eq

/-- info: 'BandExtrema.extremum_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extremum_identity

/-- info: 'BandExtrema.abs_zTrunc_ge_at_extremum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms abs_zTrunc_ge_at_extremum

/-- info: 'BandExtrema.zTrunc_pos_of_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zTrunc_pos_of_tails

end

end BandExtrema
