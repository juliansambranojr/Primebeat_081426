/-
TableHMellin — the Mellin form of H, step 1.
Block B7.2.7 of `lean_stage3/design/table_side.md`, design slug
`table_side.md#b727`. 2026-11-28.

`H C θ y = PiR y − Li y + C·y^θ`. The table's bound, in the hypothesis form of
`TablePiR.piRLower_of_piLower` (`∀ x, x₀ ≤ x → -(C * x ^ θ) ≤ PiR x - Li x`), makes it
nonnegative on `[x₀, ∞)`; its Mellin integral `M` starts at `X ≥ max x₀ 2`. `P₀` and `J₀`
are finite-range Mellin integrals in B7.2.5's shape `∫_{(a,b]} f y · y^(−z)`.

  H C θ y                 PiR y − Li y + C·y^θ
  M C θ X s               ∫_{(X,∞)} H y · y^(−s−1)
  P₀ X s                  ∫_{(1,X]} PiR y · y^(−(s+1))
  J₀ X s                  ∫_{(2,X]} (log y)⁻¹ · y^(−s)
  R C θ X s               −s·P₀ X s − Li X · X^(−s) + J₀ X s + s·C·X^(θ−s)/(s − θ)
  PiR_nonneg              (none) ⊢ 0 ≤ PiR y
  PiR_le                  0 ≤ y ⊢ PiR y ≤ y + 1
  PiR_measurable          (none) ⊢ Measurable PiR
  PiR_mellin_integrable   H3 1 < s.re ⊢ IntegrableOn (y ↦ PiR y · y^(−s−1)) (Ioi 1)
  rpow_mellin             0 < X, H4 θ < s.re ⊢
                            IntegrableOn (y ↦ y^θ · y^(−s−1)) (Ioi X) ∧
                            ∫_{(X,∞)} y^θ · y^(−s−1) = X^(θ−s)/(s − θ)
  H_nonneg                hC ∀ x, x₀ ≤ x → −(C·x^θ) ≤ PiR x − Li x, x₀ ≤ y ⊢ 0 ≤ H C θ y
  H_mellin_integrable     H1 2 ≤ X, H2 θ < 1, H3 1 < s.re ⊢
                            IntegrableOn (y ↦ H y · y^(−s−1)) (Ioi X)
  mellin_H                H1 2 ≤ X, H2 θ < 1, H3 1 < s.re ⊢
                            s · M C θ X s = L(lz, s) − J s + R C θ X s

The sizes. `0 ≤ PiR y ≤ y + 1` (`lz ≤ 1`, `⌊y⌋₊ + 1` terms), so
`‖PiR y · y^(−s−1)‖ ≤ 2·y^(−σ)` on `y ≥ 1`, integrable at σ > 1. The C-term needs
θ < σ, which H2 and H3 give. No factor is lost; the rest are identities. By hand at
θ = 1/2, X = 4, s = 2: `∫_{(4,∞)} y^(−5/2) = 4^(−3/2)/(3/2) = 1/12 = X^(θ−s)/(s−θ)`.

What the next slice needs: B7.2.8 reads `M` as a Mellin transform holomorphic right of a
point of integrability, and `R` holomorphic off θ (`P₀`, `J₀` by
`TableFinMellin.finMellin_differentiable`).

Pinned: PiR_mellin_integrable, H_mellin_integrable, mellin_H.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.TablePiR
import Stage3.TableLiMellin
import Stage3.TableLiPart

namespace TableHMellin

open Complex MeasureTheory Set Filter Topology

noncomputable section

/-- `H = PiR − Li + C·y^θ`, nonnegative where the table's bound holds. -/
def H (C θ : ℝ) (y : ℝ) : ℝ := TablePiR.PiR y - Stage3.Li y + C * y ^ θ

/-- `H`'s Mellin integral from `X`. -/
def M (C θ X : ℝ) (s : ℂ) : ℂ := ∫ y in Set.Ioi X, (H C θ y : ℂ) * (y : ℂ) ^ (-s - 1)

/-- `PiR`'s Mellin integral over `(1, X]`. -/
def P₀ (X : ℝ) (s : ℂ) : ℂ :=
  ∫ y in Set.Ioc 1 X, (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-(s + 1))

/-- The log kernel's Mellin integral over `(2, X]`. -/
def J₀ (X : ℝ) (s : ℂ) : ℂ :=
  ∫ y in Set.Ioc 2 X, ((Real.log y)⁻¹ : ℂ) * (y : ℂ) ^ (-s)

/-- The remainder of `s·M`: finite-range pieces, the boundary term, the C-term. -/
def R (C θ X : ℝ) (s : ℂ) : ℂ :=
  -s * P₀ X s - (Stage3.Li X : ℂ) * (X : ℂ) ^ (-s) + J₀ X s
    + s * C * (X : ℂ) ^ ((θ : ℂ) - s) / (s - θ)

theorem PiR_nonneg (y : ℝ) : 0 ≤ TablePiR.PiR y := by
  unfold TablePiR.PiR
  exact Finset.sum_nonneg (fun n _ => TablePiR.lz_nonneg n)

theorem PiR_le {y : ℝ} (hy : 0 ≤ y) : TablePiR.PiR y ≤ y + 1 := by
  unfold TablePiR.PiR
  calc ∑ n ∈ Finset.range (⌊y⌋₊ + 1), TablePiR.lz n
      ≤ ∑ n ∈ Finset.range (⌊y⌋₊ + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun n _ => TablePiR.lz_le_one n)
    _ = (⌊y⌋₊ : ℝ) + 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
          Nat.cast_one]
    _ ≤ y + 1 := by linarith [Nat.floor_le hy]

theorem PiR_measurable : Measurable TablePiR.PiR := by
  have h : TablePiR.PiR
      = (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), TablePiR.lz k) ∘ Nat.floor := by
    funext x; rfl
  rw [h]
  exact measurable_from_nat.comp Nat.measurable_floor

/-- `PiR y · y^(−s−1)` is integrable on `(1, ∞)` for `re s > 1`. -/
theorem PiR_mellin_integrable {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1)) (Set.Ioi 1) := by
  have hg : IntegrableOn (fun y : ℝ => 2 * y ^ (-s.re)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 2
  refine Integrable.mono' hg ?_ ?_
  · exact ((Complex.measurable_ofReal.comp PiR_measurable).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y hy => ?_)
    have hy1 : 1 < y := hy
    have hy0 : 0 < y := lt_trans one_pos hy1
    show ‖(TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1)‖ ≤ 2 * y ^ (-s.re)
    have hn : ‖(TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1)‖
        = TablePiR.PiR y * y ^ (-s.re - 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (PiR_nonneg y),
        Complex.norm_cpow_eq_rpow_re_of_pos hy0]
      simp
    have key : ∀ σ : ℝ, y * y ^ (-σ - 1) = y ^ (-σ) := fun σ => by
      rw [show -σ = 1 + (-σ - 1) by ring, Real.rpow_add hy0, Real.rpow_one]
      ring_nf
    have hk : 0 < y ^ (-s.re - 1) := Real.rpow_pos_of_pos hy0 _
    have hP := PiR_le hy0.le
    have h1k : 1 * y ^ (-s.re - 1) ≤ y * y ^ (-s.re - 1) :=
      mul_le_mul_of_nonneg_right hy1.le hk.le
    rw [hn]
    calc TablePiR.PiR y * y ^ (-s.re - 1)
        ≤ (y + 1) * y ^ (-s.re - 1) := mul_le_mul_of_nonneg_right hP hk.le
      _ ≤ 2 * (y * y ^ (-s.re - 1)) := by linarith
      _ = 2 * y ^ (-s.re) := by rw [key s.re]

/-- `∫_{(X,∞)} y^θ · y^(−s−1) = X^(θ−s)/(s − θ)` for `X > 0`, `θ < re s`. -/
theorem rpow_mellin {θ X : ℝ} (hX : 0 < X) {s : ℂ} (hθs : θ < s.re) :
    IntegrableOn (fun y : ℝ => ((y ^ θ : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1)) (Set.Ioi X) ∧
      ∫ y in Set.Ioi X, ((y ^ θ : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1)
        = (X : ℂ) ^ ((θ : ℂ) - s) / (s - θ) := by
  have heq : EqOn (fun y : ℝ => ((y ^ θ : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1))
      (fun y : ℝ => (y : ℂ) ^ ((θ : ℂ) - s - 1)) (Set.Ioi X) := by
    intro y hy
    have hy0 : 0 < y := lt_trans hX hy
    show ((y ^ θ : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1) = (y : ℂ) ^ ((θ : ℂ) - s - 1)
    rw [Complex.ofReal_cpow hy0.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy0.ne')]
    ring_nf
  have hre : ((θ : ℂ) - s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith
  refine ⟨(integrableOn_Ioi_cpow_of_lt hre hX).congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_cpow_of_lt hre hX,
    show (θ : ℂ) - s - 1 + 1 = (θ : ℂ) - s by ring, neg_div, ← div_neg, neg_sub]

theorem H_nonneg {C θ x₀ : ℝ}
    (hC : ∀ x : ℝ, x₀ ≤ x → -(C * x ^ θ) ≤ TablePiR.PiR x - Stage3.Li x)
    {y : ℝ} (hy : x₀ ≤ y) : 0 ≤ H C θ y := by
  simp only [H]
  linarith [hC y hy]

/-- `H y · y^(−s−1)` is integrable on `(X, ∞)` for `X ≥ 2`, `θ < 1`, `re s > 1`. -/
theorem H_mellin_integrable {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun y : ℝ => (H C θ y : ℂ) * (y : ℂ) ^ (-s - 1)) (Set.Ioi X) := by
  have h1 : IntegrableOn (fun y : ℝ => (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1))
      (Set.Ioi X) :=
    (PiR_mellin_integrable hs).mono_set (Set.Ioi_subset_Ioi (by linarith))
  have h2 := TableLiPart.Li_mellin_integrable hX hs
  have h3 : IntegrableOn
      (fun y : ℝ => (C : ℂ) * (((y ^ θ : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1))) (Set.Ioi X) :=
    (rpow_mellin (θ := θ) (X := X) (s := s) (by linarith) (by linarith)).1.const_mul _
  refine IntegrableOn.congr_fun ((h1.sub h2).add h3) (fun y _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Pi.sub_apply, H]
  push_cast
  ring

/-- `s · M C θ X s = L(lz, s) − J s + R C θ X s` for `X ≥ 2`, `θ < 1`, `re s > 1`. -/
theorem mellin_H {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) {s : ℂ} (hs : 1 < s.re) :
    s * M C θ X s
      = LSeries (fun n => (TablePiR.lz n : ℂ)) s - TableLiMellin.J s + R C θ X s := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hθs : θ < s.re := by linarith
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    linarith
  have h1 : IntegrableOn (fun y : ℝ => (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1))
      (Set.Ioi X) :=
    (PiR_mellin_integrable hs).mono_set (Set.Ioi_subset_Ioi hX1)
  have h2 := TableLiPart.Li_mellin_integrable hX hs
  have h3 := (rpow_mellin (θ := θ) hX0 hθs).1
  -- M splits into the three pieces
  have hM : M C θ X s
      = (∫ y in Set.Ioi X, (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1))
        - (∫ y in Set.Ioi X, (Stage3.Li y : ℂ) * (y : ℂ) ^ (-s - 1))
        + (C : ℂ) * (∫ y in Set.Ioi X, ((y ^ θ : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1)) := by
    have heq : M C θ X s = ∫ y in Set.Ioi X, (((TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1)
        - (Stage3.Li y : ℂ) * (y : ℂ) ^ (-s - 1))
        + (C : ℂ) * (((y ^ θ : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1))) := by
      unfold M
      refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
      simp only [H]
      push_cast
      ring
    rw [heq, integral_add, integral_sub, integral_const_mul]
    all_goals first
      | exact h1
      | exact h2
      | exact h1.sub h2
      | exact h3.const_mul _
  -- (i) PiR's piece: the Mellin form on (1, ∞) less the range (1, X]
  have hPi : ∫ y in Set.Ioi X, (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1)
      = LSeries (fun n => (TablePiR.lz n : ℂ)) s / s - P₀ X s := by
    have hc : IntegrableOn (fun y : ℝ => (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1))
        (Set.Ioc 1 X) :=
      (PiR_mellin_integrable hs).mono_set Set.Ioc_subset_Ioi_self
    have hsplit : ∫ y in Set.Ioi (1 : ℝ), (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1)
        = (∫ y in Set.Ioc 1 X, (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1))
          + (∫ y in Set.Ioi X, (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1)) := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hc h1,
        Set.Ioc_union_Ioi_eq_Ioi hX1]
    have hP₀ : P₀ X s = ∫ y in Set.Ioc 1 X, (TablePiR.PiR y : ℂ) * (y : ℂ) ^ (-s - 1) := by
      unfold P₀
      rw [show -(s + 1) = -s - 1 by ring]
    rw [TablePiR.mellin_PiR hs] at hsplit
    rw [hP₀, hsplit]
    ring
  -- (ii) the log kernel on (X, ∞) is J less the range (2, X]
  have hI : ∫ y in Set.Ioi X, (y : ℂ) ^ (-s) / (Real.log y : ℂ)
      = TableLiMellin.J s - J₀ X s := by
    have hJ := TableLiMellin.J_integrable hs
    have hc : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (-s) / (Real.log y : ℂ)) (Set.Ioc 2 X) :=
      hJ.mono_set Set.Ioc_subset_Ioi_self
    have hi : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (-s) / (Real.log y : ℂ)) (Set.Ioi X) :=
      hJ.mono_set (Set.Ioi_subset_Ioi hX)
    have hJ₀ : J₀ X s = ∫ y in Set.Ioc 2 X, (y : ℂ) ^ (-s) / (Real.log y : ℂ) := by
      unfold J₀
      refine setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
      show ((Real.log y)⁻¹ : ℂ) * (y : ℂ) ^ (-s) = (y : ℂ) ^ (-s) / (Real.log y : ℂ)
      rw [div_eq_inv_mul]
    have hJsplit : TableLiMellin.J s
        = J₀ X s + ∫ y in Set.Ioi X, (y : ℂ) ^ (-s) / (Real.log y : ℂ) := by
      unfold TableLiMellin.J
      rw [hJ₀, ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hc hi,
        Set.Ioc_union_Ioi_eq_Ioi hX]
    rw [hJsplit]
    ring
  -- (iii) the C-term
  have hθ' := (rpow_mellin (θ := θ) hX0 hθs).2
  rw [hM, hPi, TableLiPart.mellin_Li hX hs, hθ', hI]
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
  simp only [R]
  linear_combination (LSeries (fun n => (TablePiR.lz n : ℂ)) s
    - ((Stage3.Li X : ℂ) * (X : ℂ) ^ (-s) + (TableLiMellin.J s - J₀ X s))) * hss

/-- info: 'TableHMellin.PiR_mellin_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PiR_mellin_integrable

/-- info: 'TableHMellin.H_mellin_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms H_mellin_integrable

/-- info: 'TableHMellin.mellin_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mellin_H

end

end TableHMellin
