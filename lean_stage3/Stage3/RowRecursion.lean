/-
RowRecursion — the one-row recursion, the open leaf of the table route. Block T22 of
`lean_stage3/design/table_to_proof.md`, design slug `table_to_proof.md#t22`. 2026-12-03.

  cell_one_eq              (none) ⊢ cellResid a r 1 = cellResid a r 0 − cellResid a (r − 1) 0
  rowsLower_of_recursion   Q0 0 < θ, StmtRowRecursion θ ⊢ TableLower.StmtRowsLower θ
  rh_of_recursion          ∀ θ, Q1 1/2 < θ → Q2 θ < 1 → StmtRowRecursion θ ⊢ RiemannHypothesis
  recursion_of_zeroFree    Z1 StmtZeroFreeRight B, 1/2 ≤ B < 1, B < θ ⊢ StmtRowRecursion θ
  recursion_of_rh          RiemannHypothesis, Q1 ⊢ StmtRowRecursion θ
  rh_iff_recursion         RiemannHypothesis ↔ ∀ θ, Q1 → Q2 → StmtRowRecursion θ
  recursion_sevenEighths   O1 ζ s ≠ 0 for 7/8 < Re s, 7/8 < θ ⊢ StmtRowRecursion θ

`StmtRowRecursion θ`: every ladder `1 ≤ a ≤ 2` has its depth-1 cell at least `−(2^θ − 1)·C·2^((r−1)θ)`
from row `r₀` on. The depth-1 cell is the depth-0 cell less the one of the row before, so each row's floor
is the floor of the row before times `2^θ`: `2^(rθ) + (2^θ − 1)·2^(rθ) = 2^((r+1)θ)`. The first rung
`r₁ = max r₀ 2` is covered by `CellResidual.base_bound`. No factor grows with `r`.

The recursion at every θ in (1/2, 1) is the hypothesis of `TableLandauClose.rh_of_table`, through
`rowsLower_of_recursion`. RH gives it back at every θ above 1/2, through the zero-free half-plane right of
1/2 and T19's two-sided bound on the residual; so it is RH in the table's own terms. The last theorem takes,
as a hypothesis, the statement of OpenAI's `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`.

What the next slice needs: a proof of `StmtRowRecursion θ` for θ in (1/2, 7/8], the open leaf.

Pinned: rowsLower_of_recursion, rh_of_recursion, recursion_of_rh, rh_iff_recursion, recursion_sevenEighths.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.ForceCap

namespace RowRecursion

open Stage3

noncomputable section

/-- **The one-row recursion, as a statement.** Every ladder `1 ≤ a ≤ 2` has its depth-1 cell at least
`−(2^θ − 1)·C·2^((r−1)θ)` from row `r₀` on. -/
def StmtRowRecursion (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ r₀ : ℤ, ∀ a ∈ Set.Icc (1 : ℝ) 2, ∀ r : ℤ, r₀ < r →
    -(((2 : ℝ) ^ θ - 1) * C * (2 : ℝ) ^ (((r - 1 : ℤ) : ℝ) * θ)) ≤ CellResidual.cellResid a r 1

/-- The depth-1 cell is the depth-0 cell less the depth-0 cell of the row before. -/
theorem cell_one_eq (a : ℝ) (r : ℤ) :
    CellResidual.cellResid a r 1
      = CellResidual.cellResid a r 0 - CellResidual.cellResid a (r - 1) 0 := by
  rw [TableLower.cellResid_zero, TableLower.cellResid_zero]
  unfold CellResidual.cellResid
  simp [Nonvanishing.stencilR, Finset.sum_range_succ]
  rw [show r - 2 = r - 1 - 1 by ring]
  ring

/-- **The recursion gives the rows from below.** Each row's floor is the floor of the row before
times `2^θ`. -/
theorem rowsLower_of_recursion {θ : ℝ} (hθ : 0 < θ) (h : StmtRowRecursion θ) :
    TableLower.StmtRowsLower θ := by
  obtain ⟨C, r₀, hC⟩ := h
  set r₁ : ℤ := max r₀ 2 with hr₁
  have hr1 : 2 ≤ r₁ := le_max_right _ _
  have hr0 : r₀ ≤ r₁ := le_max_left _ _
  obtain ⟨M1, hM1⟩ := CellResidual.base_bound r₁ (by omega)
  obtain ⟨M2, hM2⟩ := CellResidual.base_bound (r₁ - 1) (by omega)
  have hq : 1 < (2 : ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hθ
  have hP : 0 < (2 : ℝ) ^ ((r₁ : ℝ) * θ) := Real.rpow_pos_of_pos (by norm_num) _
  set C' : ℝ := max (max C 0) ((M1 + M2) / (2 : ℝ) ^ ((r₁ : ℝ) * θ)) with hC'
  have hCC : C ≤ C' := le_trans (le_max_left C 0) (le_max_left _ _)
  refine ⟨C', r₁, fun a ha r hr => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = r₁ + n := ⟨(r - r₁).toNat, by omega⟩
  clear hr
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    rw [TableLower.cellResid_zero]
    have e1 := hM1 a ha
    have e2 := hM2 a ha
    have hb : M1 + M2 ≤ C' * (2 : ℝ) ^ ((r₁ : ℝ) * θ) := by
      have h1 := le_max_right (max C 0) ((M1 + M2) / (2 : ℝ) ^ ((r₁ : ℝ) * θ))
      rw [← hC', div_le_iff₀ hP] at h1
      exact h1
    have a1 := neg_abs_le (CellResidual.resid a r₁)
    have a2 := le_abs_self (CellResidual.resid a (r₁ - 1))
    linarith
  | succ k ih =>
    have hstep := hC a ha (r₁ + ((k + 1 : ℕ) : ℤ)) (by omega)
    rw [cell_one_eq] at hstep
    have hsub : r₁ + ((k + 1 : ℕ) : ℤ) - 1 = r₁ + (k : ℤ) := by push_cast; ring
    rw [hsub] at hstep
    have hpow : (2 : ℝ) ^ ((((r₁ + ((k + 1 : ℕ) : ℤ)) : ℤ) : ℝ) * θ)
        = (2 : ℝ) ^ θ * (2 : ℝ) ^ ((((r₁ + (k : ℤ)) : ℤ) : ℝ) * θ) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    have hQ : 0 ≤ (2 : ℝ) ^ θ - 1 := by linarith
    have hR : 0 ≤ (2 : ℝ) ^ ((((r₁ + (k : ℤ)) : ℤ) : ℝ) * θ) := Real.rpow_nonneg (by norm_num) _
    have hmono : ((2 : ℝ) ^ θ - 1) * C * (2 : ℝ) ^ ((((r₁ + (k : ℤ)) : ℤ) : ℝ) * θ)
        ≤ ((2 : ℝ) ^ θ - 1) * C' * (2 : ℝ) ^ ((((r₁ + (k : ℤ)) : ℤ) : ℝ) * θ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCC hQ) hR
    have key : C' * ((2 : ℝ) ^ θ * (2 : ℝ) ^ ((((r₁ + (k : ℤ)) : ℤ) : ℝ) * θ))
        = C' * (2 : ℝ) ^ ((((r₁ + (k : ℤ)) : ℤ) : ℝ) * θ)
          + ((2 : ℝ) ^ θ - 1) * C' * (2 : ℝ) ^ ((((r₁ + (k : ℤ)) : ℤ) : ℝ) * θ) := by ring
    rw [hpow, key]
    linarith

/-- **The recursion at every θ above one half gives the Riemann hypothesis.** -/
theorem rh_of_recursion (h : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → StmtRowRecursion θ) :
    RiemannHypothesis :=
  TableLandauClose.rh_of_table fun θ h1 h2 => rowsLower_of_recursion (by linarith) (h θ h1 h2)

/-- A zero-free half-plane gives the recursion at every θ right of it. -/
theorem recursion_of_zeroFree {B θ : ℝ} (hB : StmtZeroFreeRight B) (hBlo : 1 / 2 ≤ B)
    (hBhi : B < 1) (h : B < θ) : StmtRowRecursion θ := by
  obtain ⟨C, -, x₀, hS⟩ := schoenfeldWeakTheta_of_zeroFree hB hBlo hBhi
  obtain ⟨K, X, hK, hX1, hb⟩ := RowsHalfPlane.pi_bound_no_log h hS
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
  have hθ0 : 0 < θ := by linarith
  have hq : 1 < (2 : ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hθ0
  have hKp : 0 ≤ K * (2 : ℝ) ^ θ := mul_nonneg hK (Real.rpow_nonneg (by norm_num) _)
  refine ⟨4 * (K * (2 : ℝ) ^ θ) * (2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1), (n : ℤ) + 2,
    fun a ha r hr => ?_⟩
  have hres : ∀ m : ℤ, (n : ℤ) ≤ m →
      |CellResidual.resid a m| ≤ K * (2 : ℝ) ^ θ * (2 : ℝ) ^ ((m : ℝ) * θ) := by
    intro m hm
    have h2m : (2 : ℝ) ^ (((n : ℤ) : ℝ)) ≤ (2 : ℝ) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hm)
    rw [Int.cast_natCast, Real.rpow_natCast] at h2m
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hxX : X ≤ a * (2 : ℝ) ^ (m : ℝ) := by
      calc X ≤ (2 : ℝ) ^ (m : ℝ) := by linarith
        _ ≤ a * (2 : ℝ) ^ (m : ℝ) := le_mul_of_one_le_left hpos ha.1
    have hx_le : a * (2 : ℝ) ^ (m : ℝ) ≤ 2 * (2 : ℝ) ^ (m : ℝ) :=
      mul_le_mul_of_nonneg_right ha.2 hpos
    have hxpos : 0 ≤ a * (2 : ℝ) ^ (m : ℝ) := mul_nonneg (by linarith [ha.1]) hpos
    calc |CellResidual.resid a m|
        = |(Nat.primeCounting ⌊a * (2 : ℝ) ^ (m : ℝ)⌋₊ : ℝ) - Stage3.Li (a * (2 : ℝ) ^ (m : ℝ))| := rfl
      _ ≤ K * (a * (2 : ℝ) ^ (m : ℝ)) ^ θ := hb _ hxX
      _ ≤ K * (2 * (2 : ℝ) ^ (m : ℝ)) ^ θ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxpos hx_le hθ0.le) hK
      _ = K * (2 : ℝ) ^ θ * (2 : ℝ) ^ ((m : ℝ) * θ) := by
          rw [Real.mul_rpow (by norm_num) hpos, ← Real.rpow_mul (by norm_num)]; ring
  have e0 := hres r (by omega)
  have e1 := hres (r - 1) (by omega)
  have e2 := hres (r - 1 - 1) (by omega)
  have hm1 : (2 : ℝ) ^ ((((r - 1 : ℤ)) : ℝ) * θ) ≤ (2 : ℝ) ^ ((r : ℝ) * θ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; nlinarith
  have hm2 : (2 : ℝ) ^ ((((r - 1 - 1 : ℤ)) : ℝ) * θ) ≤ (2 : ℝ) ^ ((r : ℝ) * θ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; nlinarith
  have e1' := mul_le_mul_of_nonneg_left hm1 hKp
  have e2' := mul_le_mul_of_nonneg_left hm2 hKp
  have hpw : (2 : ℝ) ^ θ * (2 : ℝ) ^ ((((r - 1 : ℤ)) : ℝ) * θ) = (2 : ℝ) ^ ((r : ℝ) * θ) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
  have hc : ((2 : ℝ) ^ θ - 1) * (4 * (K * (2 : ℝ) ^ θ) * (2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1))
      = 4 * (K * (2 : ℝ) ^ θ) * (2 : ℝ) ^ θ := by
    have hne : (2 : ℝ) ^ θ - 1 ≠ 0 := by linarith
    field_simp
  rw [hc, mul_assoc, hpw, cell_one_eq, TableLower.cellResid_zero, TableLower.cellResid_zero]
  have a0 := neg_abs_le (CellResidual.resid a r)
  have a1 := le_abs_self (CellResidual.resid a (r - 1))
  have a1' := neg_abs_le (CellResidual.resid a (r - 1))
  have a2 := neg_abs_le (CellResidual.resid a (r - 1 - 1))
  nlinarith

/-- **The Riemann hypothesis gives the recursion at every θ above one half.** -/
theorem recursion_of_rh (hRH : RiemannHypothesis) {θ : ℝ} (hθ : 1 / 2 < θ) :
    StmtRowRecursion θ := by
  have hcap := (ForceCap.cap_half_iff_rh (b := 2) (by norm_num)).mpr hRH
  have hZ := ForceCap.zeroFree_of_cap (by norm_num) le_rfl hcap
  exact recursion_of_zeroFree hZ le_rfl (by norm_num) hθ

/-- **The recursion on (1/2, 1) is the Riemann hypothesis.** -/
theorem rh_iff_recursion :
    RiemannHypothesis ↔ ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → StmtRowRecursion θ :=
  ⟨fun h _ h1 _ => recursion_of_rh h h1, rh_of_recursion⟩

/-- The 7/8 statement, as OpenAI's theorem states it, gives the recursion above 7/8. It is a hypothesis
here. -/
theorem recursion_sevenEighths
    (hOAI : ∀ {s : ℂ}, (7 / 8 : ℝ) < s.re → riemannZeta s ≠ 0) {θ : ℝ} (h : 7 / 8 < θ) :
    StmtRowRecursion θ :=
  recursion_of_zeroFree (fun s hs _ => hOAI hs) (by norm_num) (by norm_num) h

/-- info: 'RowRecursion.rowsLower_of_recursion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rowsLower_of_recursion

/-- info: 'RowRecursion.rh_of_recursion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rh_of_recursion

/-- info: 'RowRecursion.recursion_of_rh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recursion_of_rh

/-- info: 'RowRecursion.rh_iff_recursion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rh_iff_recursion

/-- info: 'RowRecursion.recursion_sevenEighths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recursion_sevenEighths


end

end RowRecursion
