/-
TablePiR — Riemann's count above the table's, and its Mellin form.
Block B7.2.2 of `lean_stage3/design/table_side.md`, design slug
`table_side.md#b722`. 2026-11-28.

Riemann's prime-power count `Π(x) = Σ_{n ≤ x} Λ(n)/log n` (each `p^k` weighs `1/k`)
is at least `π(x)`, so the table's lower bound on `π` passes to `Π` for free; and
`Π`'s Mellin transform on `Re s > 1` is `L(Λ/log, s)/s`.

  lz n                    Λ n / Real.log n
  PiR x                   Σ_{n ∈ range (⌊x⌋₊ + 1)} lz n
  lz_nonneg               (none) ⊢ 0 ≤ lz n
  lz_prime                (hp : n.Prime) ⊢ lz n = 1
  lz_le_one               (none) ⊢ lz n ≤ 1   (the summability bound; not in the block's list)
  pi_le_PiR               (none; the block's M2 1 ≤ x is unused, TRAPS row 20)
                            ⊢ (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ PiR x
  piRLower_of_piLower     TableLower.StmtPiLower θ ⊢
                            ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → -(C * x ^ θ) ≤ PiR x - Stage3.Li x
  mellin_PiR              M1 1 < s.re ⊢
                            ∫ y in Ioi 1, (PiR y : ℂ) * (y : ℂ) ^ (-s - 1)
                              = LSeries (fun n => (lz n : ℂ)) s / s

The sizes. `0 ≤ lz n ≤ 1`, so the L-series of `lz` is summable on `Re s > 1` as a
bounded sequence's. One `n ≥ 1` at a time the kernel is the indicator of `[n, ∞)`
times `y^(−s−1)`, whose integral over `(1, ∞)` is `n^(−s)/s` and whose norm's
integral is `n^(−σ)/σ`. No factor that grows with a parameter is lost.

What the next slice needs: B7.2.3, `exp (L(lz, s)) = ζ(s)` for `Re s > 1`.

Pinned: pi_le_PiR, piRLower_of_piLower, mellin_PiR.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.TableLower
import Stage3.LandauMellin

namespace TablePiR

noncomputable section

open Complex MeasureTheory Set
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

/-- The weight of `n` in Riemann's count: `Λ(n)/log n`, which is `1/k` at `n = p^k`. -/
def lz (n : ℕ) : ℝ := Λ n / Real.log n

/-- Riemann's prime-power count `Π(x) = Σ_{n ≤ x} Λ(n)/log n`. -/
def PiR (x : ℝ) : ℝ := ∑ n ∈ Finset.range (⌊x⌋₊ + 1), lz n

/-- Each weight is nonnegative. -/
theorem lz_nonneg (n : ℕ) : 0 ≤ lz n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg n)

/-- A prime weighs `1`. -/
theorem lz_prime {n : ℕ} (hp : n.Prime) : lz n = 1 := by
  have h2 : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
  rw [lz, ArithmeticFunction.vonMangoldt_apply_prime hp]
  exact div_self (Real.log_pos h2).ne'

/-- Each weight is at most `1`. -/
theorem lz_le_one (n : ℕ) : lz n ≤ 1 := by
  rcases (Real.log_natCast_nonneg n).eq_or_lt with h | h
  · rw [lz, ← h, div_zero]; exact zero_le_one
  · rw [lz, div_le_one h]; exact ArithmeticFunction.vonMangoldt_le_log

/-- **Riemann's count is above π.** -/
theorem pi_le_PiR (x : ℝ) : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ PiR x := by
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Finset.range (⌊x⌋₊ + 1) := by
    rw [Nat.primesLE_eq_filter_range]; exact Finset.filter_subset _ _
  have hprimes : ∑ n ∈ Nat.primesLE ⌊x⌋₊, lz n = (Nat.primesLE ⌊x⌋₊).card := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Nat.primesLE_eq_filter_range, Finset.mem_filter] at hn
    rw [lz_prime hn.2, Nat.cast_one]
  rw [← Nat.primesLE_card_eq_primeCounting, ← hprimes, PiR]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => lz_nonneg n)

/-- **The table's lower bound passes to Riemann's count.** -/
theorem piRLower_of_piLower {θ : ℝ} (h : TableLower.StmtPiLower θ) :
    ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → -(C * x ^ θ) ≤ PiR x - Stage3.Li x := by
  obtain ⟨C, x₀, hC⟩ := h
  refine ⟨C, x₀, fun x hx => ?_⟩
  have h1 := hC x hx
  have h2 := pi_le_PiR x
  linarith

/-- The kernel of one `n`: the indicator of `[n, ∞)` times `y^(−s−1)`. -/
def piK (s : ℂ) (n : ℕ) (y : ℝ) : ℂ :=
  (Ici (n : ℝ)).indicator (fun t : ℝ => (t : ℂ) ^ (-s - 1)) y

/-- For `Re s > 1` and `n ≥ 1`, the kernel is integrable on `(1, ∞)`. -/
private lemma piK_integrable {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (piK s n) (Ioi 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Ioi (n : ℝ)) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hn0
  have h2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Ici (n : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (f := fun t : ℝ => (t : ℂ) ^ (-s - 1))).mpr h1
  exact (h2.integrable_indicator measurableSet_Ici).integrableOn

/-- For `Re s > 1` and `n ≥ 1`, the kernel's integral over `(1, ∞)` is `n^(−s)/s`. -/
private lemma piK_integral {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ∫ y in Ioi (1 : ℝ), piK s n y = (n : ℂ) ^ (-s) / s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hset : (Ioi (1 : ℝ) ∩ Ici (n : ℝ) : Set ℝ) =ᵐ[volume] Ioi (n : ℝ) := by
    have e : (Ioi (1 : ℝ) ∩ Ioi (n : ℝ) : Set ℝ) = Ioi (n : ℝ) := by
      apply inter_eq_right.mpr
      intro y hy; exact mem_Ioi.mpr (lt_of_le_of_lt hn1 hy)
    rw [← e]
    exact (Filter.EventuallyEqSet.refl _ _).inter Ioi_ae_eq_Ici.symm
  simp only [piK]
  rw [setIntegral_indicator measurableSet_Ici, setIntegral_congr_set hset,
    integral_Ioi_cpow_of_lt (by simp; linarith) hn0]
  have e2 : (-s - 1 + 1 : ℂ) = -s := by ring
  rw [e2, neg_div, div_neg, neg_neg, Complex.ofReal_natCast]

/-- For `Re s > 1` and `n ≥ 1`, the integral of the kernel's norm is `n^(−σ)/σ`. -/
private lemma piK_integral_norm {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ∫ y in Ioi (1 : ℝ), ‖piK s n y‖ = (n : ℝ) ^ (-s.re) / s.re := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hσ : 1 < ((s.re : ℝ) : ℂ).re := by simpa using hs
  have hpt : ∀ y ∈ Ioi (1 : ℝ), ((‖piK s n y‖ : ℝ) : ℂ) = piK (s.re : ℂ) n y := by
    intro y hy
    have hy0 : (0 : ℝ) < y := by linarith [mem_Ioi.mp hy]
    by_cases hny : (n : ℝ) ≤ y
    · simp only [piK, Set.indicator_of_mem (mem_Ici.mpr hny)]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rw [hre, Complex.ofReal_cpow hy0.le]
      push_cast
      rfl
    · simp only [piK, Set.indicator_of_notMem (show y ∉ Ici (n : ℝ) by simpa using hny)]
      simp
  have hC : ((∫ y in Ioi (1 : ℝ), ‖piK s n y‖ : ℝ) : ℂ)
      = (((n : ℝ) ^ (-s.re) / s.re : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, setIntegral_congr_fun measurableSet_Ioi hpt,
      piK_integral hσ hn]
    push_cast
    rw [Complex.ofReal_cpow hn0]
    push_cast
    rfl
  exact_mod_cast hC

/-- Off `range (⌊y⌋₊ + 1)` the kernel vanishes, and on it the kernel is `y^(−s−1)`. -/
private lemma piK_pointwise (s : ℂ) {y : ℝ} (hy : 1 < y) :
    ∑' n, (lz n : ℂ) * piK s n y = (PiR y : ℂ) * (y : ℂ) ^ (-s - 1) := by
  have hy0 : (0 : ℝ) ≤ y := by linarith
  rw [tsum_eq_sum (s := Finset.range (⌊y⌋₊ + 1))]
  · rw [PiR, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hle : n ≤ ⌊y⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy0).mp hle
    simp only [piK, Set.indicator_of_mem (mem_Ici.mpr hny)]
  · intro n hn
    have hlt : ⌊y⌋₊ < n := by
      simpa [Finset.mem_range, not_lt, Nat.lt_succ_iff] using hn
    have hny : ¬ (n : ℝ) ≤ y := fun h => absurd ((Nat.le_floor_iff hy0).mpr h) (not_le.mpr hlt)
    simp only [piK, Set.indicator_of_notMem (show y ∉ Ici (n : ℝ) by simpa using hny), mul_zero]

/-- **The Mellin form of Riemann's count.** For `Re s > 1`, the integral over `(1, ∞)` of
`Π(y)·y^(−s−1)` is `L(Λ/log, s)/s`. -/
theorem mellin_PiR {s : ℂ} (hs : 1 < s.re) :
    ∫ y in Set.Ioi (1 : ℝ), (PiR y : ℂ) * (y : ℂ) ^ (-s - 1)
      = LSeries (fun n => (lz n : ℂ)) s / s := by
  set F : ℕ → ℝ → ℂ := fun n y => (lz n : ℂ) * piK s n y with hF
  have hσ0 : 0 < s.re := by linarith
  have hlz0 : lz 0 = 0 := by simp [lz]
  -- each term is integrable
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi (1 : ℝ))) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF, hlz0]
    · exact (piK_integrable hs hn).const_mul _
  -- the integrals of the norms
  have hnorm : ∀ n, ∫ y in Ioi (1 : ℝ), ‖F n y‖
      = ‖LSeries.term (fun n => (lz n : ℂ)) s n‖ / s.re := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF, hlz0]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [hF, norm_mul]
      rw [integral_const_mul, piK_integral_norm hs hn, LSeries.norm_term_eq,
        if_neg (by omega : n ≠ 0), Real.rpow_neg hn0.le]
      field_simp
  have hsumm : LSeriesSummable (fun n => (lz n : ℂ)) s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
    rw [Complex.norm_real, Real.norm_of_nonneg (lz_nonneg n)]
    exact lz_le_one n
  have hsum : Summable fun n => ∫ y in Ioi (1 : ℝ), ‖F n y‖ := by
    simp_rw [hnorm]
    exact hsumm.norm.div_const _
  have key := (hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq
  -- the termwise integrals
  have hterm : ∀ n, ∫ y in Ioi (1 : ℝ), F n y = LSeries.term (fun n => (lz n : ℂ)) s n / s := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hF, hlz0]
    · simp only [hF]
      rw [integral_const_mul, piK_integral hs hn, LSeries.term_def₀ (by simp [hlz0])]
      ring
  simp_rw [hterm] at key
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => (piK_pointwise s hy).symm),
    ← key, tsum_div_const]
  rfl

/-- info: 'TablePiR.pi_le_PiR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pi_le_PiR

/-- info: 'TablePiR.piRLower_of_piLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms piRLower_of_piLower

/-- info: 'TablePiR.mellin_PiR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mellin_PiR

end

end TablePiR
