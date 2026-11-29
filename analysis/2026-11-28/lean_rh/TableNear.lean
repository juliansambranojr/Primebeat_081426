/- B11.5 of `lean_stage3/design/table_side.md`: the near rows' data, with the table's region. B9's
near-row step reaches the RH proof's zero-free region through the data's existence: a prime
`p ≡ 1` mod `M^k` with `log p` in a window (`New.exists_prime_modEq_one_log_mem`), whose input is the
region near `s = 1` (`New.eventually_norm_logDeriv_entireL_le_near_one`). Here the four lemmas of
that chain are copied with `TableRegion.Copy.norm_logDeriv_entireL_le` (the region with the table's
3-4-1 product) in place of the RH proof's, and B9's three near-row steps are copied onto them. -/
import New.Main
import New.Reduction.OneSidedBound
import New.Reduction.Data.Existence
import Lib.Analytic.Primes
import TableFarRows
import TableRegion

namespace TableNear

section Primes

open New ArithmeticFunction ArithmeticFunction.vonMangoldt ZMod DirichletCharacter Complex Set Filter MeasureTheory LSeries Finset Real

/-- The RH proof's `eventually_norm_logDeriv_entireL_le_near_one`, through the table's region. -/
lemma near_one (A : ℕ) {M : ℕ} [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, 1 < k → ∀ (χ : DirichletCharacter ℂ (M ^ k)) (s : ℂ),
      (M : ℝ) ^ k ≤ X ^ A → ‖s - 1‖ ≤ X⁻¹ → entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ X := by
  have h_log : Tendsto (fun X : ℝ ↦ (A + 1 : ℕ) * X.log) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by positivity)
  have h_inv : Tendsto (fun X : ℝ ↦ 1 / ((A + 1 : ℕ) * X.log)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h_log
  have h_small : (fun X : ℝ ↦ 2 * ((A + 1 : ℕ) * X.log) ^ 25) =o[atTop] id := by
    simpa only [mul_pow, ← mul_assoc] using
      (isLittleO_pow_log_id_atTop (n := 25)).const_mul_left (2 * ((A + 1 : ℕ) : ℝ) ^ 25)
  filter_upwards [h_log.eventually_ge_atTop (10 ^ 10), h_small.eventuallyLE, eventually_ge_atTop 2,
    h_inv.eventually (eventually_all.2 fun χ₀ : DirichletCharacter ℂ (M ^ 2) ↦
      eventually_le_norm_regularL χ₀)] with X hl h_pow hX h_near k hk χ s hq hs
  set l : ℝ := (A + 1 : ℕ) * X.log with l_def
  have hX_pos : 0 < X := by linarith
  have hl_pow : 0 < l ^ 25 := pow_pos (by linarith) 25
  replace h_pow : 2 * l ^ 25 ≤ X := (le_abs_self _).trans (h_pow.trans_eq (abs_of_pos hX_pos))
  have h_exp : rexp l = X ^ A * X := by
    rw [l_def, Real.exp_natCast_mul, Real.exp_log hX_pos, pow_succ]
  have h_one : 1 ≤ X ^ A := one_le_pow₀ (by linarith)
  have h_re_lower : 1 - 1 / l ^ 25 ≤ s.re := by
    have h_inv_le : X⁻¹ ≤ 1 / l ^ 25 := by
      simpa using inv_anti₀ hl_pow (show l ^ 25 ≤ X by linarith)
    have h_re : |s.re - 1| ≤ X⁻¹ := by simpa using (abs_re_le_norm (s - 1)).trans hs
    linarith [abs_le.1 h_re]
  have h_norm : ‖s‖ ≤ 2 := by
    linarith [norm_le_norm_sub_add s 1, norm_one (α := ℂ),
      inv_le_one_of_one_le₀ (show 1 ≤ X by linarith)]
  have h_level : ((M ^ k : ℕ) : ℝ) ≤ rexp l := by push_cast; nlinarith
  have h_not_small : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖ := fun hχ ↦ by
    obtain ⟨χ₀, h_eq⟩ := exists_regularL_eq_of_sq_eq_one hM hk hχ
    simpa only [h_eq] using h_near χ₀
  -- The one changed call: the region with the table's 3-4-1 product.
  exact (TableRegion.Copy.norm_logDeriv_entireL_le χ hl h_level h_not_small h_re_lower
    (by nlinarith)).imp_right fun h_le ↦ h_le.trans h_pow

/-- The RH proof's `exists_prime_modEq_one_log_mem`, through `near_one`. -/
theorem exists_prime (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → (M : ℝ) ^ k ≤ W ^ A → ∀ U : ℝ, U ∈ Set.Icc W (W ^ A) →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ Real.log p ∈ Set.Icc U (U + W) := by
  let b (n : ℕ) : ℂ := ↑(if n.Prime then 0 else vonMangoldt n : ℝ)
  have h_sum : Summable fun n ↦ ‖term b (1 + -4⁻¹) n‖ := by
    refine (vonMangoldt.summable_nonprime_div_rpow (σ := (1 + -(4 : ℂ)⁻¹).re)
      (by norm_num [Complex.inv_re, Complex.normSq_apply])).congr fun n ↦ ?_
    rw [norm_term_eq]
    by_cases hn : n = 0
    · simp [hn]
    simp [b, hn, apply_ite, abs_of_nonneg vonMangoldt_nonneg]
  obtain ⟨C, hC⟩ := h_sum
  rw [← comap_sqrt_atTop, eventually_comap]
  filter_upwards [near_one (2 * A) hM,
    (tendsto_exp_mul_div_rpow_atTop ↑(4 * A) 4⁻¹ (by simp)).eventually_gt_atTop (.exp 2 * 3),
    eventually_ge_atTop 200, eventually_ge_atTop C, eventually_gt_atTop 0] with
    X h_free h_exp hX200 hXC hX W hW k hk hq U ⟨hWU, hU⟩
  obtain rfl : W = X ^ 2 := by rw [← hW, sq_sqrt (sqrt_pos.1 (hX.trans_eq hW.symm)).le]
  have hU_pos : 0 < U := (pow_pos hX 2).trans_le hWU
  set q : ℕ := M ^ k
  simp only [← pow_mul, rpow_natCast, ← natCast_eq_natCast_iff, Nat.cast_one,
    Set.mem_Icc] at hq hU h_exp ⊢
  have hq_cast : (q : ℝ) ≤ X ^ (2 * A) := by simpa [q] using hq
  let a (n : ℕ) : ℂ := residueClass (1 : ZMod q) n
  let F (z : ℂ) : ℂ :=
    (1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient
  have h_series (z : ℂ) (hz : 0 < z.re) : LSeriesHasSum a (1 + z) (F z / z) :=
    hasSum_residueClass_one q hz
  have h_disc {z : ℂ} (hz : ‖z‖ ≤ X⁻¹) (χ : DirichletCharacter ℂ q) :
      entireL χ (1 + z) ≠ 0 ∧ ‖logDeriv (entireL χ) (1 + z)‖ ≤ X :=
    h_free k hk χ (1 + z) hq (by simpa)
  have hF (z : ℂ) (hz : ‖z‖ ≤ X⁻¹) : ‖F z‖ ≤ 2 := norm_one_sub_mul_sum_div_totient_le fun χ ↦ by
    grw [norm_mul, hz, (h_disc hz χ).2, inv_mul_cancel₀ hX.ne']
  by_contra h_none
  let P (z : ℂ) : ℂ := ∑ n ∈ .range ⌈U.exp⌉₊, term a (1 + z) n
  let G (z : ℂ) : ℂ := (F z - z * P z) / (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2).exp
  suffices h_circle : ∀ z : ℂ, ‖z‖ = X⁻¹ → ‖G z‖ ≤ 3 * U by
    have hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 X⁻¹) := fun s hs ↦
      (analyticOnNhd_sub_mul_sum_term q ⌈U.exp⌉₊ (fun z hz χ ↦ (h_disc hz χ).1) s hs).div
        (by fun_prop) (Complex.exp_ne_zero _)
    have h_zero : ‖G 0‖ ≤ 3 * U := by
      simpa using norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 (inv_pos.2 hX)
        (hG.differentiableOn.diffContOnCl_ball le_rfl) (by simpa using h_circle)
    have h_value : ‖G 0‖ = rexp (4⁻¹ * X) / rexp 2 / q.totient := by
      simp [G, F, norm_exp, Real.exp_sub, field]
    have h_large : 3 * U < rexp (4⁻¹ * X) / rexp 2 / q.totient := by
      rw [lt_div_iff₀ (mod_cast Nat.totient_pos.2 (NeZero.pos q)), lt_div_iff₀ (exp_pos 2)]
      calc
        3 * U * q.totient * rexp 2 ≤ 3 * X ^ (2 * A) * X ^ (2 * A) * rexp 2 := by
          grw [Nat.totient_le, hq_cast, hU]
        _ = rexp 2 * 3 * X ^ (4 * A) := by ring
        _ < rexp (4⁻¹ * X) := (lt_div_iff₀ (by positivity)).1 h_exp
    linarith
  intro z hz
  rw [norm_div, norm_exp, div_le_iff₀' (by bound)]
  refine norm_sub_mul_sum_term_le (residueClass_nonneg _) h_series hF hC hXC hX200 hWU
    (fun n hn ↦ ?_) hz
  by_cases h_prime : n.Prime
  · have h_class : (n : ZMod q) ≠ 1 := fun h ↦ h_none ⟨n, h_prime, h, hn⟩
    simp [residueClass, h_class]
  · simpa [b, h_prime, abs_of_nonneg, residueClass_nonneg] using residueClass_le (1 : ZMod q) n

end Primes

section Data

open New Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

/-- The RH proof's `eventually_exists_data`, through `exists_prime`. -/
theorem exists_data (P : Parameters) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P,
      D.natX = x ∧
      D.natX₁ = ⌊exp ((x : ℝ) ^ (ε / 6))⌋₊ ∧
      IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} D.m ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} D.r ∧
      (x : ℝ) ^ (ε / 6) - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) := by
  obtain ⟨n, h_scale⟩ := P.exists_eventually_isLargeScale hε hε_lt
  have h_four : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  have hW : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  -- The one changed call: the window's prime through the table's region.
  filter_upwards [h_scale, hW.eventually (exists_prime _ (n + 7) h_four)]
    with x hx h_window
  obtain ⟨m, r, s, b, T, g, α, N, β, h_adm⟩ := hx.exists_isAdmissibleData h_window
  obtain ⟨D, h_fields, h_logX₁, h_logB⟩ := h_adm.exists_hasFields hx
  obtain rfl : D.m = m := h_fields.m_eq
  obtain rfl : D.r = r := h_fields.r_eq
  obtain rfl : D.natB = b := h_fields.natB_eq
  obtain rfl : D.towerExp = s := h_fields.towerExp_eq
  have h_natB : IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB := by
    simpa only [h_fields.natX₁_eq, rpow_div_six_pow_six] using h_adm.isLeast_b
  exact ⟨D, h_fields.natX_eq, h_fields.natX₁_eq, h_natB, h_adm.isLeast_m, h_adm.isLeast_r, h_logX₁,
    by simpa only [rpow_div_six_pow_six] using h_logB⟩

end Data

section Rows

open DirichletCharacter Filter Finset Real ZMod Set New

/-- The RH proof's `eventually_exists_data_scales`, through `exists_data`. -/
lemma data_scales (P : Parameters) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P, D.x = x ∧ D.logB ≤ 2 * (x : ℝ) ^ ε ∧
      (x : ℝ) ^ (1 / 2 : ℝ) ≤ D.m ∧ (x : ℝ) ^ (ε / 12) ≤ D.logX₁ := by
  have h_two : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ (x : ℝ) ^ (ε / 12) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [exists_data P hε hε_lt, h_two, eventually_ge_atTop 1]
    with x ⟨D, hx, _, _, _, _, hx₁_ge, _, hb_le⟩ hx_two hx_one
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx_one
  have hx_eq : D.x = x := by rw [← hx, ← D.exp_logX]
  refine ⟨D, hx_eq, by linarith [one_le_rpow hx_ge hε.le], ?_, ?_⟩
  · rw [← hx_eq, Data.x, ← exp_mul, mul_one_div]
    exact (Set.mem_Icc.1 D.m_mem).1
  · have h_sq : (x : ℝ) ^ (ε / 6) = (x : ℝ) ^ (ε / 12) * (x : ℝ) ^ (ε / 12) := by
      rw [← rpow_add (by positivity)]
      ring_nf
    nlinarith

/-- B9's `natCast_le`, through `data_scales`. -/
lemma natCast_le (P : Parameters) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 100)
    (hfar : ∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |primeRemainder P.d P.q₀ y| ≤ 1 / Real.log y ^ B ∧
      |primeRemainder P.d 1 y| ≤ 1 / Real.log y ^ B) :
    ∀ᶠ x : ℕ in atTop,
      primeRemainder P.d P.q₀ x ≤ (64 * P.q₀.totient + 3) * (x : ℝ) ^ (-1 / 2 + 6 * ε) := by
  filter_upwards [data_scales P hε hε_lt, TableFarRows.abs_exp_le P hε hfar,
    eventually_ge_atTop 1]
    with x ⟨D, hx_eq, h_logB, hm, h_logX₁⟩ h_at_x₁ hx_one
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx_one
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_ge
  obtain ⟨h_rem_q₀, h_rem_one⟩ : |primeRemainder P.d P.q₀ D.x₁| ≤ (x : ℝ) ^ (-2 : ℝ) ∧
      |primeRemainder P.d 1 D.x₁| ≤ (x : ℝ) ^ (-2 : ℝ) := h_at_x₁ D.logX₁ h_logX₁
  have h_logB_pos : 0 < D.logB := Data.HasLogBound.pos D
  have h_remainder_decay : (x : ℝ) ^ (-2 : ℝ) ≤ (x : ℝ) ^ (-1 / 2 + 6 * ε) :=
    rpow_le_rpow_of_exponent_le hx_ge (by linarith)
  have h_weighted_remainder_decay :
      (x : ℝ) ^ ε * (x : ℝ) ^ (-2 : ℝ) ≤ (x : ℝ) ^ (-1 / 2 + 6 * ε) := by
    rw [← rpow_add hx_pos]
    exact rpow_le_rpow_of_exponent_le hx_ge (by linarith)
  have h_main_exponent :
      ((x : ℝ) ^ ε) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) ^ (-1 / 2 + 6 * ε) := by
    rw [← rpow_mul_natCast hx_pos.le, ← rpow_sub hx_pos]
    ring_nf
  calc primeRemainder P.d P.q₀ x = primeRemainder P.d P.q₀ D.x := by rw [hx_eq]
    _ ≤ P.q₀.totient * D.logB ^ 6 / D.m + |primeRemainder P.d P.q₀ D.x₁| +
        D.logB * |primeRemainder P.d 1 D.x₁| := D.primeRemainder_le
    _ ≤ P.q₀.totient * (2 * (x : ℝ) ^ ε) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ) + (x : ℝ) ^ (-2 : ℝ) +
        2 * (x : ℝ) ^ ε * (x : ℝ) ^ (-2 : ℝ) := by
      grw [h_rem_q₀, h_rem_one, h_logB, ← hm]
    _ ≤ (64 * P.q₀.totient + 3) * (x : ℝ) ^ (-1 / 2 + 6 * ε) := by
      rw [mul_pow, mul_div_assoc, mul_div_assoc, h_main_exponent]
      linarith

/-- B9's `le_mul_rpow`, through `natCast_le`. -/
theorem le_mul_rpow {q₀ : ℕ} [NeZero q₀] (hq₀ : 18480 ∣ q₀) {d : ℕ}
    [hd_prime : Fact d.Prime] (hd : d ≡ q₀ / 2 - 1 [MOD q₀]) {ε : ℝ} (hε : 0 < ε)
    (hfar : ∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |primeRemainder d q₀ y| ≤ 1 / Real.log y ^ B ∧
      |primeRemainder d 1 y| ≤ 1 / Real.log y ^ B) :
    ∀ᶠ y : ℝ in atTop, primeRemainder d q₀ y ≤ (128 * q₀.totient + 32) * y ^ (-1 / 2 + ε) := by
  let P : Parameters :=
    { q₀ := q₀
      d := d
      dvd_q₀ := hq₀
      d_prime := hd_prime.out
      q₀_dvd_and_not_dvd := dvd_two_mul_succ_and_not_dvd_succ (NeZero.pos q₀) (by omega) hd }
  obtain ⟨δ, hδ, hδ_lt, h_exponent_slack⟩ : ∃ δ > (0 : ℝ), δ < 1 / 100 ∧ 6 * δ ≤ ε := by
    refine ⟨min (1 / 200) (ε / 6), by positivity, ?_, ?_⟩
    · linarith [min_le_left (1 / 200) (ε / 6)]
    · linarith [min_le_right (1 / 200) (ε / 6)]
  set C : ℝ := 64 * q₀.totient + 3
  set t : ℝ := -1 / 2 + 6 * δ with ht
  have ht_ge : -1 ≤ t := by linarith
  have ht_le : t ≤ 0 := by linarith
  have h_integer_bound : ∀ᶠ y : ℝ in atTop, primeRemainder d q₀ ⌊y⌋₊ ≤ C * (⌊y⌋₊ : ℝ) ^ t :=
    tendsto_nat_floor_atTop.eventually (natCast_le P hδ hδ_lt hfar)
  filter_upwards [h_integer_bound, eventually_ge_atTop 2] with y hy_floor hy
  have hy_one : 1 ≤ y := one_le_two.trans hy
  calc primeRemainder d q₀ y
      ≤ primeRemainder d q₀ ⌊y⌋₊ + 26 / y :=
        sub_le_iff_le_add'.1 (primeRemainder_sub_primeRemainder_floor_le hy)
    _ ≤ C * (⌊y⌋₊ : ℝ) ^ t + 26 * y ^ (-1 : ℝ) := by grw [hy_floor, rpow_neg_one, div_eq_mul_inv]
    _ ≤ C * (2 * y ^ t) + 26 * y ^ t := by
        gcongr
        exact natFloor_rpow_le_two_mul_rpow hy ht_ge ht_le
    _ = (128 * q₀.totient + 32) * y ^ t := by dsimp [C]; ring
    _ ≤ (128 * q₀.totient + 32) * y ^ (-1 / 2 + ε) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hy_one (by linarith [ht]))
          (by positivity)

/-- B9's `rowsUpper_of_far_rows`, through `le_mul_rpow`. -/
lemma rowsUpper_of_far_rows {q₀ : ℕ} [NeZero q₀] (hq₀ : 18480 ∣ q₀) {β : ℝ} (hβ : 1 / 2 < β)
    (hfar : ∀ d : Nat.Primes, (d : ℕ) ≡ q₀ / 2 - 1 [MOD q₀] →
      TableFarRows.StmtFarRows d q₀ ∧ TableFarRows.StmtFarRows d 1) :
    TwistedTable.StmtRowsUpper q₀ (q₀ / 2 - 1) β := by
  intro d hd
  refine ⟨128 * q₀.totient + 32, ?_⟩
  have h_exp : β - 1 = -1 / 2 + (β - 1 / 2) := by ring
  have hb := le_mul_rpow (d := d) hq₀ hd (sub_pos.2 hβ)
    (fun B => (TableFarRows.far_of_rows (hfar d hd).1 B).and
      (TableFarRows.far_of_rows (hfar d hd).2 B))
  rw [← h_exp] at hb
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hb
  obtain ⟨N, hN'⟩ := pow_unbounded_of_one_lt Y (by norm_num : (1 : ℝ) < 2)
  have hN : Y ≤ (2 : ℝ) ^ N := hN'.le
  filter_upwards [eventually_ge_atTop N] with r hr a ha
  apply hY
  calc Y ≤ (2 : ℝ) ^ N := hN
    _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
    _ ≤ a * 2 ^ r := le_mul_of_one_le_left (by positivity) ha.1

/-- B9's `rh_of_far_rows`, the near rows' data through the table's region. -/
theorem rh_of_far_rows
    (hfar : ∀ (q₀ : ℕ) [NeZero q₀], 18480 ∣ q₀ → ∀ d : Nat.Primes,
      (d : ℕ) ≡ q₀ / 2 - 1 [MOD q₀] → TableFarRows.StmtFarRows d q₀ ∧
        TableFarRows.StmtFarRows d 1) :
    RiemannHypothesis :=
  New.zeta_zeros_on_line (TableCriterion.nonvanishing_of_rows'
    fun q₀ _ hq₀ _ hβ => rowsUpper_of_far_rows hq₀ hβ (hfar q₀ hq₀))

end Rows

end TableNear

#print axioms TableNear.rh_of_far_rows
