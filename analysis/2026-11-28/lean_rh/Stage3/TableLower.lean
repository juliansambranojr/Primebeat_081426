/-
TableLower — the rows from below give π from below.
Block B7.1 of `lean_stage3/design/table_side.md`, design slug
`table_side.md#b71`. 2026-11-28.

  StmtRowsLower θ        ∃ C r₀, every ladder 1 ≤ a ≤ 2 has its depth-0 cell
                           cellResid a r 0 ≥ −C·2^(rθ) from row r₀ on
  StmtPiLower θ          ∃ C x₀, π(⌊x⌋) − Li x ≥ −C·x^θ for every x ≥ x₀
  cellResid_zero         (none) ⊢ cellResid a r 0 = resid a r − resid a (r − 1)
  resid_telescope        (R3 has no `r` to bind here; the statement holds for every n : ℕ)
                           ⊢ resid a (r₀ + n) = resid a r₀ + Σ_{k<n} cellResid a (r₀ + k + 1) 0
  rows_sum_le            0 < θ ⊢ Σ_{k<n} 2^((r₁+k+1)θ) ≤ 2^θ/(2^θ − 1)·2^((r₁+n)θ)
  piLower_of_rowsLower   R1 1/2 ≤ θ, R2 θ < 1, StmtRowsLower θ ⊢ StmtPiLower θ

The sizes. From the first rung `r₁ = max r₀ 1`, the telescope gives
`resid a r = resid a r₁ + Σ cells ≥ −M − C·Σ_{k ≤ r} 2^(kθ)`, with `M` the bound
`CellResidual.base_bound` gives on the first rung over `1 ≤ a ≤ 2`. The geometric sum
is at most `2^θ/(2^θ − 1)·2^(rθ)`, a constant for fixed θ > 0; no factor that grows
with `r` is lost. With `x = a·2^r`, `r = ⌊log₂ x⌋`, `2^(rθ) ≤ x^θ` and `1 ≤ x^θ`, so
`π(⌊x⌋) − Li x ≥ −(M + C·2^θ/(2^θ − 1))·x^θ` for `x ≥ 2^r₁`.

One-sided only: nothing here bounds the rows or π from above.

What the next slice needs: B7.2, the π-form Landau criterion, takes `StmtPiLower θ`.

Pinned: cellResid_zero, resid_telescope, piLower_of_rowsLower.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.CellResidual

namespace TableLower

open Finset

noncomputable section

/-- **The rows from below, as a statement.** Every ladder `1 ≤ a ≤ 2` has its depth-0
cell at least `−C·2^(rθ)` from row `r₀` on. -/
def StmtRowsLower (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∃ r₀ : ℤ, ∀ a ∈ Set.Icc (1 : ℝ) 2, ∀ r : ℤ, r₀ ≤ r →
    -(C * (2 : ℝ) ^ ((r : ℝ) * θ)) ≤ CellResidual.cellResid a r 0

/-- **π from below, as a statement.** `π(⌊x⌋) − Li x ≥ −C·x^θ` for every `x ≥ x₀`. -/
def StmtPiLower (θ : ℝ) : Prop :=
  ∃ C x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    -(C * x ^ θ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) - Stage3.Li x

/-- A depth-0 cell is the residual of one row: two neighbouring rungs, subtracted. -/
theorem cellResid_zero (a : ℝ) (r : ℤ) :
    CellResidual.cellResid a r 0
      = CellResidual.resid a r - CellResidual.resid a (r - 1) :=
  CellResidual.stencilR_one (CellResidual.resid a) r

/-- **The telescope.** A rung is the first rung plus the depth-0 cells between them. -/
theorem resid_telescope (a : ℝ) (r₀ : ℤ) (n : ℕ) :
    CellResidual.resid a (r₀ + n)
      = CellResidual.resid a r₀ + ∑ k ∈ Finset.range n, CellResidual.cellResid a (r₀ + k + 1) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, cellResid_zero, add_sub_cancel_right,
        Nat.cast_succ, ← add_assoc]
      ring

/-- The rows' bounds summed from the first rung are at most `2^θ/(2^θ − 1)` times the last. -/
theorem rows_sum_le {θ : ℝ} (hθ : 0 < θ) (r₁ : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ) ^ (((r₁ + k + 1 : ℤ) : ℝ) * θ)
      ≤ (2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1) * (2 : ℝ) ^ (((r₁ + n : ℤ) : ℝ) * θ) := by
  have hq : 1 < (2 : ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hθ
  have hq1 : (2 : ℝ) ^ θ - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  have hK : (2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1) * ((2 : ℝ) ^ θ - 1) = (2 : ℝ) ^ θ :=
    div_mul_cancel₀ _ hq1
  have hK0 : 0 ≤ (2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1) := div_nonneg (by linarith) (by linarith)
  induction n with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg hK0 (Real.rpow_nonneg (by norm_num) _)
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have hsplit : (2 : ℝ) ^ (((r₁ + n + 1 : ℤ) : ℝ) * θ)
          = (2 : ℝ) ^ (((r₁ + n : ℤ) : ℝ) * θ) * (2 : ℝ) ^ θ := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        push_cast
        ring
      have hidx : r₁ + ((n + 1 : ℕ) : ℤ) = r₁ + (n : ℤ) + 1 := by
        rw [Nat.cast_succ, ← add_assoc]
      rw [hidx, hsplit]
      have e : (2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1)
            * ((2 : ℝ) ^ (((r₁ + n : ℤ) : ℝ) * θ) * (2 : ℝ) ^ θ)
          = (2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1) * (2 : ℝ) ^ (((r₁ + n : ℤ) : ℝ) * θ)
            + (2 : ℝ) ^ (((r₁ + n : ℤ) : ℝ) * θ) * (2 : ℝ) ^ θ := by
        linear_combination (2 : ℝ) ^ (((r₁ + n : ℤ) : ℝ) * θ) * hK
      rw [e]
      linarith [ih]

/-- **The rows from below give π from below.** -/
theorem piLower_of_rowsLower {θ : ℝ} (hθ1 : 1 / 2 ≤ θ) (hθ2 : θ < 1)
    (h : StmtRowsLower θ) : StmtPiLower θ := by
  obtain ⟨C, r₀, hC⟩ := h
  have hθ : 0 < θ := by linarith
  obtain ⟨r₁, h01, h11⟩ : ∃ r₁ : ℤ, r₀ ≤ r₁ ∧ 1 ≤ r₁ :=
    ⟨max r₀ 1, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨M, hM⟩ := CellResidual.base_bound r₁ h11
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 1 ⟨le_rfl, by norm_num⟩)
  have hq : 1 < (2 : ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hθ
  have hK0 : 0 ≤ (2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1) := div_nonneg (by linarith) (by linarith)
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨M + max C 0 * ((2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1)), (2 : ℝ) ^ (r₁ : ℝ),
    fun x hx => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hx
  have hx1 : 1 ≤ x := le_trans
    (Real.one_le_rpow (by norm_num) (by exact_mod_cast (by omega : (0 : ℤ) ≤ r₁))) hx
  -- the row of x and its starting point, as in `CellResidual.schoenfeldWeak_of_cells`
  have hLs : (r₁ : ℝ) ≤ Real.logb 2 x :=
    (Real.le_logb_iff_rpow_le (by norm_num) hxpos).mpr hx
  have hxL : (2 : ℝ) ^ (Real.logb 2 x) = x :=
    Real.rpow_logb (by norm_num) (by norm_num) hxpos
  have hsr : r₁ ≤ ⌊Real.logb 2 x⌋ := Int.le_floor.mpr hLs
  have hrL : ((⌊Real.logb 2 x⌋ : ℤ) : ℝ) ≤ Real.logb 2 x := Int.floor_le _
  have hLr : Real.logb 2 x < ((⌊Real.logb 2 x⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hp : (0 : ℝ) < (2 : ℝ) ^ ((⌊Real.logb 2 x⌋ : ℤ) : ℝ) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hlo : (2 : ℝ) ^ ((⌊Real.logb 2 x⌋ : ℤ) : ℝ) ≤ x := by
    calc (2 : ℝ) ^ ((⌊Real.logb 2 x⌋ : ℤ) : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 x) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hrL
      _ = x := hxL
  have hhi : x ≤ 2 * (2 : ℝ) ^ ((⌊Real.logb 2 x⌋ : ℤ) : ℝ) := by
    calc x = (2 : ℝ) ^ (Real.logb 2 x) := hxL.symm
      _ ≤ (2 : ℝ) ^ (((⌊Real.logb 2 x⌋ : ℤ) : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hLr.le
      _ = 2 * (2 : ℝ) ^ ((⌊Real.logb 2 x⌋ : ℤ) : ℝ) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
          ring
  generalize ⌊Real.logb 2 x⌋ = r at hsr hp hlo hhi
  obtain ⟨a, ha, hax⟩ : ∃ a : ℝ, a ∈ Set.Icc (1 : ℝ) 2 ∧ a * (2 : ℝ) ^ (r : ℝ) = x :=
    ⟨x / (2 : ℝ) ^ (r : ℝ), ⟨(one_le_div hp).mpr hlo, (div_le_iff₀ hp).mpr hhi⟩,
      div_mul_cancel₀ _ hp.ne'⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r₁ + (n : ℤ) = r :=
    ⟨(r - r₁).toNat, by rw [Int.toNat_of_nonneg (sub_nonneg.mpr hsr)]; ring⟩
  -- the rung of x is π(⌊x⌋) − Li x
  have hres : CellResidual.resid a r = (Nat.primeCounting ⌊x⌋₊ : ℝ) - Stage3.Li x := by
    unfold CellResidual.resid
    rw [hax]
  -- up the ladder from the first rung
  have htel := resid_telescope a r₁ n
  rw [hn] at htel
  have hsum := rows_sum_le hθ r₁ n
  rw [hn] at hsum
  have hcells : -(max C 0 * ∑ k ∈ Finset.range n, (2 : ℝ) ^ (((r₁ + k + 1 : ℤ) : ℝ) * θ))
      ≤ ∑ k ∈ Finset.range n, CellResidual.cellResid a (r₁ + k + 1) 0 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := hC a ha (r₁ + k + 1) (by omega)
    have h2 : C * (2 : ℝ) ^ (((r₁ + k + 1 : ℤ) : ℝ) * θ)
        ≤ max C 0 * (2 : ℝ) ^ (((r₁ + k + 1 : ℤ) : ℝ) * θ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by norm_num) _)
    linarith
  have hb := neg_abs_le (CellResidual.resid a r₁)
  have hMa := hM a ha
  -- sizes in x
  have hux : (2 : ℝ) ^ ((r : ℝ) * θ) ≤ x ^ θ := by
    rw [Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow hp.le hlo hθ.le
  have hx1θ : 1 ≤ x ^ θ := Real.one_le_rpow hx1 hθ.le
  have h3 : max C 0 * ((2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1) * (2 : ℝ) ^ ((r : ℝ) * θ))
      ≤ max C 0 * ((2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1) * x ^ θ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hux hK0) hC0
  have h4 : M ≤ M * x ^ θ := le_mul_of_one_le_right hM0 hx1θ
  have h5 := mul_le_mul_of_nonneg_left hsum hC0
  have e : (M + max C 0 * ((2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1))) * x ^ θ
      = M * x ^ θ + max C 0 * ((2 : ℝ) ^ θ / ((2 : ℝ) ^ θ - 1) * x ^ θ) := by
    ring
  rw [e, ← hres, htel]
  linarith

/-- info: 'TableLower.cellResid_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cellResid_zero

/-- info: 'TableLower.resid_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms resid_telescope

/-- info: 'TableLower.piLower_of_rowsLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms piLower_of_rowsLower

end

end TableLower
