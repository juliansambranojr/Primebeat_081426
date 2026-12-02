import TableNear

open New Finset ArithmeticFunction

namespace TwistedGcd

/-- The prime under a prime power, `1` elsewhere: `log (g n) = Λ n`. -/
def g (n : ℕ) : ℕ := if IsPrimePow n then n.minFac else 1

theorem g_pos (n : ℕ) : 0 < g n := by
  unfold g; split_ifs
  · exact Nat.minFac_pos n
  · exact Nat.one_pos

theorem log_g (n : ℕ) : Real.log (g n) = vonMangoldt n := by
  unfold g; rw [vonMangoldt_apply]; split_ifs <;> simp

variable (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]

theorem chi_le (n : ℕ) : chiK d n ≤ 1 := by
  have h := quadraticChar_isQuadratic (ZMod d) (((n : ℤ)) : ZMod d)
  have e : chiK d n = quadraticChar (ZMod d) (((n : ℤ)) : ZMod d) := by
    rw [chiK_eq_legendreSym]; rfl
  rw [e]; rcases h with h | h | h <;> rw [h] <;> norm_num

open Classical in
/-- The twist's exponent: `1 − (n/d)` on the class `1` modulo `q`, and `0` off it. -/
noncomputable def e (n : ℕ) : ℕ := if (n : ZMod q) = 1 then (1 - chiK d n).toNat else 0

theorem lam_eq (n : ℕ) : lambdaKResidueClass d q n = (e d q n : ℝ) * vonMangoldt n := by
  have hnn : 0 ≤ 1 - chiK d n := by linarith [chi_le d n]
  have hc : (((1 - chiK d n).toNat : ℕ) : ℝ) = 1 - ((chiK d n : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; push_cast; ring
  unfold lambdaKResidueClass e
  by_cases h : (n : ZMod q) = 1
  · rw [if_pos h, hc]
    simp only [vonMangoldt.residueClass, Set.indicator, Set.mem_setOf_eq, h, if_true]
    ring
  · rw [if_neg h]
    simp [vonMangoldt.residueClass, Set.indicator, h]

theorem lam_nonneg (n : ℕ) : 0 ≤ lambdaKResidueClass d q n := by
  rw [lam_eq]; exact mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg

/-- **The twisted table's integer** at order `a` and cut `w`. -/
noncomputable def Gt (a w : ℕ) : ℕ := ∏ n ∈ Icc 1 a, g n ^ (e d q n * (a / n - w))

theorem Gt_pos (a w : ℕ) : 0 < Gt d q a w := Finset.prod_pos fun n _ => pow_pos (g_pos n) _

/-- The size of the twisted integer is the twisted ramp sum. -/
theorem log_Gt (a w : ℕ) : Real.log (Gt d q a w)
    = ∑ n ∈ Icc 1 a, lambdaKResidueClass d q n * ((a / n - w : ℕ) : ℝ) := by
  unfold Gt
  push_cast
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Real.log_pow, log_g, lam_eq]; push_cast; ring
  · intro n _
    have := g_pos n
    positivity

/-- The weighted count of the cell `1` modulo `q`, up to `N`. -/
noncomputable def Psi (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, lambdaKResidueClass d q n

theorem ramp_le (x w : ℕ) (hx : 1 ≤ x) (hw : 1 ≤ w) :
    ∑ n ∈ Icc 1 (w * x), lambdaKResidueClass d q n
        * (((w * x : ℕ) : ℝ) / n - ((w * x : ℕ) : ℝ) / (x : ℝ))⁺
      ≤ Real.log (Gt d q (w * x) w) + Psi d q x := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have hPsi : Psi d q x = ∑ n ∈ Icc 1 (w * x), if n ≤ x then lambdaKResidueClass d q n else 0 := by
    rw [Psi, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [mem_Icc, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 (Nat.le_mul_of_pos_left x (by omega))⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
  rw [log_Gt, hPsi, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [mem_Icc] at hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
  have hlam := lam_nonneg d q n
  have hcut : ((w * x : ℕ) : ℝ) / (x : ℝ) = w := by push_cast; field_simp
  rw [hcut]
  by_cases hnx : n ≤ x
  · rw [if_pos hnx]
    have hge : w ≤ w * x / n := by
      rw [Nat.le_div_iff_mul_le (by omega)]; exact Nat.mul_le_mul_left w hnx
    have hsub : ((w * x / n - w : ℕ) : ℝ) = ((w * x / n : ℕ) : ℝ) - w := by
      rw [Nat.cast_sub hge]
    have hlt : ((w * x : ℕ) : ℝ) / n < ((w * x / n : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hn0]
      have := Nat.lt_div_mul_add (a := w * x) (b := n) (by omega)
      have h2 : ((w * x : ℕ) : ℝ) < ((w * x / n * n + n : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h2 ⊢; linarith
    have hpp : (((w * x : ℕ) : ℝ) / n - w)⁺ ≤ ((w * x / n - w : ℕ) : ℝ) + 1 := by
      rw [posPart_def]
      refine sup_le (by rw [hsub]; linarith) ?_
      have : (0 : ℝ) ≤ ((w * x / n - w : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    calc lambdaKResidueClass d q n * (((w * x : ℕ) : ℝ) / n - w)⁺
        ≤ lambdaKResidueClass d q n * (((w * x / n - w : ℕ) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hpp hlam
      _ = _ := by ring
  · rw [if_neg hnx, add_zero]
    have hneg : ((w * x : ℕ) : ℝ) / n - w ≤ 0 := by
      rw [sub_nonpos, div_le_iff₀ hn0]
      have : w * x ≤ w * n := Nat.mul_le_mul_left w (by omega)
      exact_mod_cast this
    rw [posPart_eq_zero.mpr hneg, mul_zero]
    exact mul_nonneg hlam (Nat.cast_nonneg _)

/-- **A ceiling on the twisted remainder from one nonzero integer.** If a nonzero integer `D` is
divisible by the twisted table's integer at order `w x` and cut `w`, the remainder at `x` is at
most `(log |D| + Ψ(x)) / (w x) − log x / φ(q) − c`. -/
theorem remainder_ceiling (x w : ℕ) (hx : 1 ≤ x) (hw : 1 ≤ w) (D : ℤ) (hD : D ≠ 0)
    (hdvd : ((Gt d q (w * x) w : ℕ) : ℤ) ∣ D) :
    primeRemainder d q (x : ℝ) ≤ (Real.log |(D : ℝ)| + Psi d q x) / ((w * x : ℕ) : ℝ)
      - Real.log x / (Nat.totient q) - (logDerivMean d q 1).re := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have hA : (0 : ℝ) < ((w * x : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hxA : (x : ℝ) ≤ ((w * x : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left x (by omega)
  have hle : Gt d q (w * x) w ≤ D.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    rw [Int.natAbs_natCast] at this
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hD) this
  have hcast : ((D.natAbs : ℕ) : ℝ) = |(D : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hGpos : (0 : ℝ) < Gt d q (w * x) w := by exact_mod_cast Gt_pos d q (w * x) w
  have hlog : Real.log (Gt d q (w * x) w) ≤ Real.log |(D : ℝ)| := by
    rw [← hcast]; exact Real.log_le_log hGpos (by exact_mod_cast hle)
  have hS := ramp_le d q x w hx hw
  rw [primeRemainder_eq_sum (w * x) hxpos hxA, ← Finset.sum_div]
  have hS' : _ ≤ Real.log |(D : ℝ)| + Psi d q x := le_trans hS (by linarith)
  have hdiv := div_le_div_of_nonneg_right hS' hA.le
  linarith

end TwistedGcd


open New in
/-- Step 4 at its call site, through the twisted table's integer. The statement is
`Data.primeRemainder_le`'s. -/
theorem primeRemainder_le_table {P : Parameters} (D : Data P) :
    primeRemainder P.d P.q₀ D.x ≤ P.q₀.totient * D.logB ^ 6 / D.m +
      |primeRemainder P.d P.q₀ D.x₁| + D.logB * |primeRemainder P.d 1 D.x₁| := by
  have hxpos : 1 ≤ D.natX := by
    have h := D.exp_logX
    have h2 : (0 : ℝ) < (D.natX : ℝ) := by rw [← h]; exact Real.exp_pos _
    exact_mod_cast h2
  have hxeq : D.x = (D.natX : ℝ) := by rw [← D.exp_logX]
  suffices h : ∃ (w : ℕ) (Z : ℤ), 1 ≤ w ∧ Z ≠ 0 ∧
      ((TwistedGcd.Gt P.d P.q₀ (w * D.natX) w : ℕ) : ℤ) ∣ Z ∧
      Real.log |(Z : ℝ)| + TwistedGcd.Psi P.d P.q₀ D.natX ≤ ((w * D.natX : ℕ) : ℝ) *
        (P.q₀.totient * D.logB ^ 6 / D.m + |primeRemainder P.d P.q₀ D.x₁|
          + D.logB * |primeRemainder P.d 1 D.x₁|
          + Real.log D.natX / P.q₀.totient + (logDerivMean P.d P.q₀ 1).re) by
    obtain ⟨w, Z, hw, hZ, hdvd, hsize⟩ := h
    have hc := TwistedGcd.remainder_ceiling P.d P.q₀ D.natX w hxpos hw Z hZ hdvd
    have hA : (0 : ℝ) < ((w * D.natX : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    have h3 := (div_le_iff₀' hA).mpr hsize
    rw [hxeq]; linarith
  done
