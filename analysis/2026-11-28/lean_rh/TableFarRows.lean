/- B9 of `lean_stage3/design/table_side.md`: the near rows of the twisted table from its far rows. The
RH proof's main inequality (`Data.primeRemainder_le`, from `star_inequality`) bounds the remainder
at a scale `x` by a term `log⁶ b / m`, `m` a power of two near `√x`, plus the remainders at a far
scale `x₁`. Here the far scale's input is a hypothesis on the twisted table's far rows,
`StmtFarRows`, in place of the RH proof's prime number theorem; the near rows' one-sided bound
follows, and RH through path 2 (`TableCriterion.nonvanishing_of_rows'`). -/
import New.Main
import New.Reduction.OneSidedBound
import New.Reduction.Zeros.PrimeNumberTheorem
import TwistedTable
import TableCriterion

open Filter Set Real New

namespace TableFarRows

/-- **The far rows save every power of the logarithm.** Every row of the twisted table at modulus
`q`, from some row on, is at most `(log (a·2^r))^(−B)` in size, for every `B`. -/
def StmtFarRows (d : Nat.Primes) (q : ℕ) [NeZero q] : Prop :=
  ∀ B : ℕ, ∀ᶠ r : ℕ in atTop, ∀ a ∈ Icc (1 : ℝ) 2,
    |TwistedTable.cell d q r a| ≤ 1 / Real.log (a * 2 ^ r) ^ B

/-- B9.1: the far rows give the bound at every large real. -/
lemma far_of_rows {d : Nat.Primes} {q : ℕ} [NeZero q] (h : StmtFarRows d q) (B : ℕ) :
    ∀ᶠ y : ℝ in atTop, |primeRemainder d q y| ≤ 1 / Real.log y ^ B := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h B)
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ N)] with x hx
  obtain ⟨r, hr, a, ha, rfl⟩ := TwistedTable.exists_row N hx
  exact hN r hr a ha

/-- B9.2, after `New.eventually_abs_primeRemainder_exp_le`, with the far bound as a hypothesis. -/
lemma abs_exp_le (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (hfar : ∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |primeRemainder P.d P.q₀ y| ≤ 1 / Real.log y ^ B ∧
      |primeRemainder P.d 1 y| ≤ 1 / Real.log y ^ B) :
    ∀ᶠ x : ℕ in atTop, ∀ l : ℝ, (x : ℝ) ^ (ε / 12) ≤ l →
      |primeRemainder P.d P.q₀ (exp l)| ≤ (x : ℝ) ^ (-2 : ℝ) ∧
      |primeRemainder P.d 1 (exp l)| ≤ (x : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, 24 / ε ≤ B := exists_nat_ge (24 / ε)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (hfar B)
  have h_large : ∀ᶠ x : ℕ in atTop, Y ≤ (x : ℝ) ^ (ε / 12) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Y
  filter_upwards [h_large, eventually_ge_atTop 1] with x hY_le hx_one l hl
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx_one
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_ge
  have h_exp : -(ε / 12 * B) ≤ -2 := by linarith [(div_le_iff₀ hε).1 hB]
  have h_small : 1 / Real.log (exp l) ^ B ≤ (x : ℝ) ^ (-2 : ℝ) :=
    calc 1 / Real.log (exp l) ^ B ≤ 1 / ((x : ℝ) ^ (ε / 12)) ^ B := by grw [log_exp, ← hl]
      _ = (x : ℝ) ^ (-(ε / 12 * B)) := by
        rw [← rpow_mul_natCast hx_pos.le, rpow_neg hx_pos.le, one_div]
      _ ≤ (x : ℝ) ^ (-2 : ℝ) := rpow_le_rpow_of_exponent_le hx_ge h_exp
  exact (hY (exp l) (by linarith [add_one_le_exp l])).imp h_small.trans' h_small.trans'

/-- B9.2, after `New.eventually_primeRemainder_natCast_le`: the main inequality with the far bound
as a hypothesis. -/
lemma natCast_le (P : Parameters) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 100)
    (hfar : ∀ B : ℕ, ∀ᶠ y : ℝ in atTop, |primeRemainder P.d P.q₀ y| ≤ 1 / Real.log y ^ B ∧
      |primeRemainder P.d 1 y| ≤ 1 / Real.log y ^ B) :
    ∀ᶠ x : ℕ in atTop,
      primeRemainder P.d P.q₀ x ≤ (64 * P.q₀.totient + 3) * (x : ℝ) ^ (-1 / 2 + 6 * ε) := by
  filter_upwards [eventually_exists_data_scales P hε hε_lt, abs_exp_le P hε hfar,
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

/-- B9.2, after `New.eventually_primeRemainder_le_mul_rpow`: the one-sided bound at every large real,
from the far bound. -/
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

/-- B9.3: **the near rows from the far rows.** Far rows saving every power of the logarithm, at `q₀`
and at `1`, give the twisted table's rows from above at every `β > 1/2`. -/
lemma rowsUpper_of_far_rows {q₀ : ℕ} [NeZero q₀] (hq₀ : 18480 ∣ q₀) {β : ℝ} (hβ : 1 / 2 < β)
    (hfar : ∀ d : Nat.Primes, (d : ℕ) ≡ q₀ / 2 - 1 [MOD q₀] →
      StmtFarRows d q₀ ∧ StmtFarRows d 1) :
    TwistedTable.StmtRowsUpper q₀ (q₀ / 2 - 1) β := by
  intro d hd
  refine ⟨128 * q₀.totient + 32, ?_⟩
  have h_exp : β - 1 = -1 / 2 + (β - 1 / 2) := by ring
  have hb := le_mul_rpow (d := d) hq₀ hd (sub_pos.2 hβ)
    (fun B => (far_of_rows (hfar d hd).1 B).and (far_of_rows (hfar d hd).2 B))
  rw [← h_exp] at hb
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hb
  obtain ⟨N, hN'⟩ := pow_unbounded_of_one_lt Y (by norm_num : (1 : ℝ) < 2)
  have hN : Y ≤ (2 : ℝ) ^ N := hN'.le
  filter_upwards [eventually_ge_atTop N] with r hr a ha
  apply hY
  calc Y ≤ (2 : ℝ) ^ N := hN
    _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
    _ ≤ a * 2 ^ r := le_mul_of_one_le_left (by positivity) ha.1

/-- B9.4: **RH from the twisted table's far rows.** -/
theorem rh_of_far_rows
    (hfar : ∀ (q₀ : ℕ) [NeZero q₀], 18480 ∣ q₀ → ∀ d : Nat.Primes,
      (d : ℕ) ≡ q₀ / 2 - 1 [MOD q₀] → StmtFarRows d q₀ ∧ StmtFarRows d 1) :
    RiemannHypothesis :=
  New.zeta_zeros_on_line (TableCriterion.nonvanishing_of_rows'
    fun q₀ _ hq₀ _ hβ => rowsUpper_of_far_rows hq₀ hβ (hfar q₀ hq₀))

/-- The far rows from the RH proof's prime number theorem, for an odd prime `d` and `q` prime to
`d`. -/
lemma far_rows_of_pnt (d : Nat.Primes) (q : ℕ) [NeZero q] (hd : (d : ℕ) ≠ 2)
    (h_cop : q.Coprime d) : StmtFarRows d q := by
  intro B
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (eventually_abs_primeRemainder_le hd h_cop B)
  obtain ⟨N, hN'⟩ := pow_unbounded_of_one_lt Y (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop N] with r hr a ha
  apply hY
  calc Y ≤ (2 : ℝ) ^ N := hN'.le
    _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
    _ ≤ a * 2 ^ r := le_mul_of_one_le_left (by positivity) ha.1

/-- The far rows hold, at `q₀` and at `1`, for every prime of the class. -/
theorem far_rows (q₀ : ℕ) [NeZero q₀] (hq₀ : 18480 ∣ q₀) (d : Nat.Primes)
    (hd : (d : ℕ) ≡ q₀ / 2 - 1 [MOD q₀]) : StmtFarRows d q₀ ∧ StmtFarRows d 1 := by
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
  exact ⟨far_rows_of_pnt d q₀ hd2 h_cop, far_rows_of_pnt d 1 hd2 (Nat.coprime_one_left _)⟩

/-- **RH from the twisted table's far rows**, the far rows discharged by the RH proof's prime number
theorem: the near rows by the main inequality, the criterion by the table's Landau lemma. -/
theorem rh_of_twisted_far_rows : RiemannHypothesis :=
  rh_of_far_rows fun q₀ _ hq₀ d hd => far_rows q₀ hq₀ d hd

end TableFarRows

#print axioms TableFarRows.rh_of_far_rows
#print axioms TableFarRows.rh_of_twisted_far_rows
