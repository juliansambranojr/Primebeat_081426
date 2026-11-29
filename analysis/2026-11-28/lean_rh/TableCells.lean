/- B12a of `lean_stage3/design/table_side.md`: the far rows through the twisted table's depth-`D`
cells. The depth-`D` cell is the `D`-th forward difference along the rows at a fixed ladder point.
The far rows give the cells at every depth (B12a.1); the cells at depth `D`, with the rows' limit,
give the far rows back (B12a.2); RH through depth `D` (B12a.4). The rows' limit is read from the far
rows: the cells at depth `D` fix the rows only up to a polynomial in `r` of degree at most `D`. -/
import TableClose

open Filter Set Real Finset New Topology

namespace TableCells

/-- The depth-`D` cell of the twisted table at row `r` and ladder point `a`. -/
noncomputable def dcell (d : Nat.Primes) (q : ℕ) [NeZero q] : ℕ → ℕ → ℝ → ℝ
  | 0, r, a => TwistedTable.cell d q r a
  | D + 1, r, a => dcell d q D (r + 1) a - dcell d q D r a

/-- The depth-`D` cells of the far rows save every power of the row. -/
def StmtFarCells (D : ℕ) (d : Nat.Primes) (q : ℕ) [NeZero q] : Prop :=
  ∀ B : ℕ, ∀ᶠ r : ℕ in atTop, ∀ a ∈ Icc (1 : ℝ) 2, |dcell d q D r a| ≤ 1 / (r : ℝ) ^ B

variable {d : Nat.Primes} {q : ℕ} [NeZero q]

lemma log_eq {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) (r : ℕ) :
    Real.log (a * 2 ^ r) = Real.log a + r * Real.log 2 := by
  rw [Real.log_mul (by linarith [ha.1]) (by positivity), Real.log_pow]

lemma log_lower {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) (r : ℕ) :
    (r : ℝ) * Real.log 2 ≤ Real.log (a * 2 ^ r) := by
  rw [log_eq ha]; linarith [Real.log_nonneg ha.1]

lemma log_upper {a : ℝ} (ha : a ∈ Icc (1 : ℝ) 2) (r : ℕ) :
    Real.log (a * 2 ^ r) ≤ (r + 1) * Real.log 2 := by
  rw [log_eq ha]; linarith [Real.log_le_log (by linarith [ha.1]) ha.2]

/-- Rows to depth `0`. -/
lemma cells0_of_rows (h : TableFarRows.StmtFarRows d q) : StmtFarCells 0 d q := by
  intro B
  filter_upwards [h (2 * B), eventually_ge_atTop 4] with r hr hr4 a ha
  have hl := log_lower ha r
  have hlog2 := Real.log_two_gt_d9
  have hr4' : (4 : ℝ) ≤ r := by exact_mod_cast hr4
  have hpos : 0 < (r : ℝ) := by linarith
  have h1 : (r : ℝ) / 2 ≤ Real.log (a * 2 ^ r) := by nlinarith
  have hsq : (r : ℝ) ≤ Real.log (a * 2 ^ r) ^ 2 := by
    have h2 : ((r : ℝ) / 2) ^ 2 ≤ Real.log (a * 2 ^ r) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  calc |dcell d q 0 r a| = |TwistedTable.cell d q r a| := rfl
    _ ≤ 1 / Real.log (a * 2 ^ r) ^ (2 * B) := hr a ha
    _ ≤ 1 / (r : ℝ) ^ B := by
        rw [pow_mul]
        exact one_div_le_one_div_of_le (pow_pos hpos B) (pow_le_pow_left₀ hpos.le hsq B)

/-- Depth `0` to rows. -/
lemma rows_of_cells0 (h : StmtFarCells 0 d q) : TableFarRows.StmtFarRows d q := by
  intro B
  filter_upwards [h (B + 1), eventually_ge_atTop (2 ^ B), eventually_ge_atTop 1]
    with r hr hrB hr1 a ha
  have hu := log_upper ha r
  have hl := log_lower ha r
  have hlog2 := Real.log_two_lt_d9
  have hlog2' := Real.log_two_gt_d9
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrB' : (2 : ℝ) ^ B ≤ r := by exact_mod_cast hrB
  have hLpos : 0 < Real.log (a * 2 ^ r) := by nlinarith
  have hm : ((r : ℝ) + 1) * Real.log 2 ≤ ((r : ℝ) + 1) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hlog2.le (by positivity)
  have hL : Real.log (a * 2 ^ r) ≤ 2 * r := by linarith
  have key : Real.log (a * 2 ^ r) ^ B ≤ (r : ℝ) ^ (B + 1) := by
    calc Real.log (a * 2 ^ r) ^ B ≤ (2 * r) ^ B := pow_le_pow_left₀ hLpos.le hL B
      _ = 2 ^ B * (r : ℝ) ^ B := by rw [mul_pow]
      _ ≤ r * (r : ℝ) ^ B := by gcongr
      _ = (r : ℝ) ^ (B + 1) := by rw [pow_succ']
  calc |TwistedTable.cell d q r a| = |dcell d q 0 r a| := rfl
    _ ≤ 1 / (r : ℝ) ^ (B + 1) := hr a ha
    _ ≤ 1 / Real.log (a * 2 ^ r) ^ B := one_div_le_one_div_of_le (pow_pos hLpos B) key

lemma half_le {r : ℕ} (hr : (2 : ℝ) ≤ r) (B : ℕ) :
    2 * (1 / (r : ℝ) ^ (B + 1)) ≤ 1 / (r : ℝ) ^ B := by
  have hpos : 0 < (r : ℝ) := by linarith
  have hX : 0 ≤ 1 / (r : ℝ) ^ B := by positivity
  have he : 1 / (r : ℝ) ^ (B + 1) = 1 / (r : ℝ) ^ B * (1 / r) := by
    rw [pow_succ]; field_simp
  have hr' : 2 * (1 / (r : ℝ)) ≤ 1 := by rw [mul_one_div, div_le_one hpos]; exact hr
  rw [he]
  calc 2 * (1 / (r : ℝ) ^ B * (1 / r)) = 1 / (r : ℝ) ^ B * (2 * (1 / r)) := by ring
    _ ≤ 1 / (r : ℝ) ^ B * 1 := mul_le_mul_of_nonneg_left hr' hX
    _ = 1 / (r : ℝ) ^ B := mul_one _

/-- **B12a.1, one depth down.** -/
lemma cells_succ {D : ℕ} (h : StmtFarCells D d q) : StmtFarCells (D + 1) d q := by
  intro B
  filter_upwards [h (B + 1), (tendsto_add_atTop_nat 1).eventually (h (B + 1)),
    eventually_ge_atTop 2] with r hr hr' hr2 a ha
  have hr2' : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hpos : 0 < (r : ℝ) := by linarith
  have h1 := hr' a ha
  have h0 := hr a ha
  have hmono : 1 / (((r + 1 : ℕ) : ℝ)) ^ (B + 1) ≤ 1 / (r : ℝ) ^ (B + 1) :=
    one_div_le_one_div_of_le (pow_pos hpos _) (pow_le_pow_left₀ hpos.le (by push_cast; linarith) _)
  calc |dcell d q (D + 1) r a| = |dcell d q D (r + 1) a - dcell d q D r a| := rfl
    _ ≤ |dcell d q D (r + 1) a| + |dcell d q D r a| := abs_sub _ _
    _ ≤ 2 * (1 / (r : ℝ) ^ (B + 1)) := by linarith
    _ ≤ 1 / (r : ℝ) ^ B := half_le hr2' B

/-- **B12a.1: the far rows give the cells at every depth.** -/
theorem cells_of_rows (D : ℕ) (h : TableFarRows.StmtFarRows d q) : StmtFarCells D d q := by
  induction D with
  | zero => exact cells0_of_rows h
  | succ D ih => exact cells_succ ih

/-- A depth is its value further up the rows minus the cells one depth down in between. -/
lemma telescope (D r : ℕ) (a : ℝ) (n : ℕ) :
    dcell d q D r a = dcell d q D (r + n) a - ∑ j ∈ range n, dcell d q (D + 1) (r + j) a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    conv_lhs => rw [ih]
    simp only [dcell]
    rw [show r + (n + 1) = r + n + 1 by ring]
    ring

lemma sum_inv_sq_le {r : ℕ} (hr : (2 : ℝ) ≤ r) (n : ℕ) :
    ∑ j ∈ range n, 1 / (((r + j : ℕ) : ℝ)) ^ 2 ≤ 1 / ((r : ℝ) - 1) - 1 / ((r : ℝ) + n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hk : (2 : ℝ) ≤ r + n := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    have key : 1 / ((r : ℝ) + n) ^ 2 ≤ 1 / ((r : ℝ) + n - 1) - 1 / ((r : ℝ) + n) := by
      rw [div_sub_div _ _ (by linarith) (by linarith),
        div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    push_cast at ih ⊢
    have e : (r : ℝ) + (n + 1) - 1 = r + n := by ring
    rw [e]
    linarith

/-- **B12a.2, one depth up.** The cells one depth down and the limit give this depth. -/
lemma cells_pred {D : ℕ} (h : StmtFarCells (D + 1) d q)
    (hlim : ∀ a ∈ Icc (1 : ℝ) 2, Tendsto (fun r => dcell d q D r a) atTop (𝓝 0)) :
    StmtFarCells D d q := by
  intro B
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (B + 2))
  refine eventually_atTop.2 ⟨max N 2, fun r hr a ha => ?_⟩
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast (le_max_right N 2).trans hr
  have hpos : 0 < (r : ℝ) := by linarith
  set E : ℝ := 1 / (r : ℝ) ^ B * (1 / ((r : ℝ) - 1)) with hE
  have hsum (n : ℕ) : |∑ j ∈ range n, dcell d q (D + 1) (r + j) a| ≤ E := by
    calc |∑ j ∈ range n, dcell d q (D + 1) (r + j) a|
        ≤ ∑ j ∈ range n, |dcell d q (D + 1) (r + j) a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range n, 1 / (r : ℝ) ^ B * (1 / (((r + j : ℕ) : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : N ≤ r + j := ((le_max_left N 2).trans hr).trans (Nat.le_add_right r j)
          have hk : (r : ℝ) ≤ ((r + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right r j
          have hkpos : 0 < ((r + j : ℕ) : ℝ) := by linarith
          calc |dcell d q (D + 1) (r + j) a| ≤ 1 / (((r + j : ℕ) : ℝ)) ^ (B + 2) := hN _ hj a ha
            _ = 1 / (((r + j : ℕ) : ℝ)) ^ B * (1 / (((r + j : ℕ) : ℝ)) ^ 2) := by
                rw [pow_add]; field_simp
            _ ≤ 1 / (r : ℝ) ^ B * (1 / (((r + j : ℕ) : ℝ)) ^ 2) := by
                gcongr
      _ = 1 / (r : ℝ) ^ B * ∑ j ∈ range n, 1 / (((r + j : ℕ) : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 1 / (r : ℝ) ^ B * (1 / ((r : ℝ) - 1) - 1 / ((r : ℝ) + n - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le hr2 n) (by positivity)
      _ ≤ E := by
          have : 0 ≤ 1 / ((r : ℝ) + n - 1) := by
            have : (0 : ℝ) ≤ n := n.cast_nonneg
            exact div_nonneg zero_le_one (by linarith)
          rw [hE]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hcomp : Tendsto (fun n => |dcell d q D (r + n) a| + E) atTop (𝓝 E) := by
    have h1 : Tendsto (fun n => dcell d q D (r + n) a) atTop (𝓝 0) :=
      ((hlim a ha).comp (tendsto_add_atTop_nat r)).congr fun n => by simp [add_comm]
    simpa using h1.abs.add_const E
  have hle : |dcell d q D r a| ≤ E := by
    refine ge_of_tendsto hcomp (Eventually.of_forall fun n => ?_)
    rw [telescope D r a n]
    exact (abs_sub _ _).trans (by linarith [hsum n])
  have h1r : 1 / ((r : ℝ) - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  calc |dcell d q D r a| ≤ E := hle
    _ ≤ 1 / (r : ℝ) ^ B * 1 := mul_le_mul_of_nonneg_left h1r (by positivity)
    _ = 1 / (r : ℝ) ^ B := mul_one _

/-- The rows' limit passes to every depth. -/
lemma tendsto_dcell (h : ∀ a ∈ Icc (1 : ℝ) 2, Tendsto (fun r => TwistedTable.cell d q r a) atTop (𝓝 0))
    (D : ℕ) : ∀ a ∈ Icc (1 : ℝ) 2, Tendsto (fun r => dcell d q D r a) atTop (𝓝 0) := by
  induction D with
  | zero => exact h
  | succ D ih =>
    intro a ha
    simpa [dcell] using ((ih a ha).comp (tendsto_add_atTop_nat 1)).sub (ih a ha)

/-- **B12a.2: the cells at depth `D` and the rows' limit give the far rows.** -/
theorem rows_of_cells (D : ℕ) (h : StmtFarCells D d q)
    (hlim : ∀ a ∈ Icc (1 : ℝ) 2, Tendsto (fun r => TwistedTable.cell d q r a) atTop (𝓝 0)) :
    TableFarRows.StmtFarRows d q := by
  induction D with
  | zero => exact rows_of_cells0 h
  | succ D ih => exact ih (cells_pred h (tendsto_dcell hlim D))

/-- The far rows' limit. -/
lemma tendsto_of_rows (h : TableFarRows.StmtFarRows d q) :
    ∀ a ∈ Icc (1 : ℝ) 2, Tendsto (fun r => TwistedTable.cell d q r a) atTop (𝓝 0) := by
  intro a ha
  refine squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [cells0_of_rows h 1] with r hr
  simpa [Real.norm_eq_abs, dcell] using hr a ha

/-- **B12a.3: the far rows through the depth-`D` cells.** -/
theorem far_rows_through (D : ℕ) (d : Nat.Primes) (q : ℕ) [NeZero q] (hd : (d : ℕ) ≠ 2)
    (h_cop : q.Coprime d) : TableFarRows.StmtFarRows d q :=
  rows_of_cells D (cells_of_rows D (TableClose.far_rows d q hd h_cop))
    (tendsto_of_rows (TableClose.far_rows d q hd h_cop))

/-- **B12a.4: RH, the far rows through the twisted table's depth-`D` cells.** B11.4's chain. -/
theorem rh_through_depth (D : ℕ) : RiemannHypothesis := by
  refine TableNear.rh_of_far_rows fun q₀ _ hq₀ d hd => ?_
  let P : Parameters :=
    { q₀ := q₀
      d := d
      dvd_q₀ := hq₀
      d_prime := d.2
      q₀_dvd_and_not_dvd := dvd_two_mul_succ_and_not_dvd_succ (NeZero.pos q₀) (by omega) hd }
  have hd2 : (d : ℕ) ≠ 2 := by
    have := P.sixty_four_lt_d
    exact fun h => by simp [P, h] at this
  have h_cop : q₀.Coprime d := (P.coprime_q₁_d 0).coprime_mul_right
  exact ⟨far_rows_through D d q₀ hd2 h_cop, far_rows_through D d 1 hd2 (Nat.coprime_one_left _)⟩

/-- RH through depth `6`, the depth of the (20,6) zero. -/
theorem rh_through_depth_six : RiemannHypothesis := rh_through_depth 6

end TableCells

#print axioms TableCells.rh_through_depth_six
