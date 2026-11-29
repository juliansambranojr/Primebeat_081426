/- The twisted table: the RH proof's twisted remainder read on the dyadic ladder, row `r` at the
points `a·2^r`, `a ∈ [1, 2]`. Path 1 of the bridge: the table's one-sided bound on every row, for
every prime of the class, gives the RH proof's criterion hypothesis, and the criterion closes at RH.
The rows' bound itself is the RH proof's `eventually_primeRemainder_le_mul_rpow`, read on the rows. -/
import New.Main

open Filter Set New

namespace TwistedTable

/-- The cell of row `r` at the ladder point `a`: the twisted remainder at `a·2^r`. -/
noncomputable def cell (d : Nat.Primes) (q : ℕ) [NeZero q] (r : ℕ) (a : ℝ) : ℝ :=
  primeRemainder d q (a * 2 ^ r)

/-- The twisted table's rows from above at exponent `β`: for every prime `d ≡ d₀` mod `q₀`, every
row from some row on, at every point of its ladder, is at most `A·(a·2^r)^(β−1)`. -/
def StmtRowsUpper (q₀ : ℕ) [NeZero q₀] (d₀ : ℕ) (β : ℝ) : Prop :=
  ∀ d : Nat.Primes, (d : ℕ) ≡ d₀ [MOD q₀] →
    ∃ A : ℝ, ∀ᶠ r : ℕ in atTop, ∀ a ∈ Icc (1 : ℝ) 2, cell d q₀ r a ≤ A * (a * 2 ^ r) ^ (β - 1)

/-- Every large real `x` is a ladder point of a large row: `x = a·2^r` with `a ∈ [1, 2]`. -/
lemma exists_row (N : ℕ) {x : ℝ} (hx : (2 : ℝ) ^ N ≤ x) :
    ∃ r : ℕ, N ≤ r ∧ ∃ a ∈ Icc (1 : ℝ) 2, x = a * 2 ^ r := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx
  set n : ℕ := ⌊x⌋₊ with hn
  have hn_ge : 2 ^ N ≤ n := by
    rw [hn]; exact Nat.le_floor (by exact_mod_cast hx)
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := N); omega
  set r : ℕ := Nat.log 2 n
  have hr_le : 2 ^ r ≤ n := Nat.pow_log_le_self 2 hn0
  have hr_lt : n < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hNr : N ≤ r := Nat.le_log_of_pow_le (by norm_num) hn_ge
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have hlow : (2 : ℝ) ^ r ≤ x :=
    le_trans (by exact_mod_cast hr_le) (Nat.floor_le (by linarith))
  have hhigh : x < (2 : ℝ) ^ (r + 1) := by
    have h1 : (n : ℝ) + 1 ≤ 2 ^ (r + 1) := by exact_mod_cast hr_lt
    linarith [Nat.lt_floor_add_one x]
  refine ⟨r, hNr, x / 2 ^ r, ⟨?_, ?_⟩, by field_simp⟩
  · rw [le_div_iff₀ h2r]; linarith
  · rw [div_le_iff₀ h2r]; rw [pow_succ] at hhigh; linarith

/-- **The rows give the criterion's hypothesis.** A bound on every ladder point of every large row
is a bound at every large real `x`. -/
lemma bound_of_rows {d : Nat.Primes} {q₀ : ℕ} [NeZero q₀] {β A : ℝ}
    (h : ∀ᶠ r : ℕ in atTop, ∀ a ∈ Icc (1 : ℝ) 2, cell d q₀ r a ≤ A * (a * 2 ^ r) ^ (β - 1)) :
    ∀ᶠ x : ℝ in atTop, primeRemainder d q₀ x ≤ A * x ^ (β - 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ N)] with x hx
  obtain ⟨r, hr, a, ha, rfl⟩ := exists_row N hx
  exact hN r hr a ha

/-- **The rows from the RH proof's one-sided bound.** For `q₀` a multiple of `18480` and
`d₀ = q₀/2 − 1`, the twisted table's rows are bounded from above at every `β > 1/2`. -/
lemma rowsUpper {q₀ : ℕ} [NeZero q₀] (hq₀ : 18480 ∣ q₀) {β : ℝ} (hβ : 1 / 2 < β) :
    StmtRowsUpper q₀ (q₀ / 2 - 1) β := by
  intro d hd
  refine ⟨128 * q₀.totient + 32, ?_⟩
  have h_exp : β - 1 = -1 / 2 + (β - 1 / 2) := by ring
  have hb := eventually_primeRemainder_le_mul_rpow (d := d) hq₀ hd (sub_pos.2 hβ)
  rw [← h_exp] at hb
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hb
  obtain ⟨N, hN'⟩ := pow_unbounded_of_one_lt Y (by norm_num : (1 : ℝ) < 2)
  have hN : Y ≤ (2 : ℝ) ^ N := hN'.le
  filter_upwards [eventually_ge_atTop N] with r hr a ha
  apply hY
  calc Y ≤ (2 : ℝ) ^ N := hN
    _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
    _ ≤ a * 2 ^ r := le_mul_of_one_le_left (by positivity) ha.1

/-- **No Dirichlet `L`-function vanishes right of one half, from the twisted table.** The proof of
`New.grh` with its bound read off the table's rows. -/
theorem nonvanishing_of_rows
    (hrows : ∀ (q₀ : ℕ) [NeZero q₀], 18480 ∣ q₀ → ∀ β : ℝ, 1 / 2 < β →
      StmtRowsUpper q₀ (q₀ / 2 - 1) β) :
    DirichletLNonvanishingRightOfHalf := by
  intro q _ χ ρ hρ h_pole
  obtain rfl | hρ_ne := eq_or_ne ρ 1
  · exact χ.LFunction_ne_zero_of_one_le_re h_pole le_rfl
  obtain ⟨β, hβ, hβρ⟩ : ∃ β : ℝ, 1 / 2 < β ∧ β < ρ.re := exists_between hρ
  have hq_pos : 0 < q := NeZero.pos q
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℕ, d₀ + 1 = 9240 * q := ⟨9240 * q - 1, by omega⟩
  have hd₀_cop : d₀.Coprime (18480 * q) := by
    have h_two : d₀.Coprime 2 := (Nat.odd_iff.2 (by omega)).coprime_two_right
    have h_eq : 18480 * q = 2 * (d₀ + 1) := by omega
    rw [h_eq]
    exact h_two.mul_right (by simp)
  have hd₀_eq : d₀ = 18480 * q / 2 - 1 := by omega
  have h_criterion_bound (d : Nat.Primes) (hd : (d : ℕ) ≡ d₀ [MOD 18480 * q]) :
      ∃ A : ℝ, ∀ᶠ x : ℝ in atTop, primeRemainder d (18480 * q) x ≤ A * x ^ (β - 1) := by
    rw [hd₀_eq] at hd
    obtain ⟨A, hA⟩ := hrows (18480 * q) (dvd_mul_right 18480 q) β hβ d hd
    exact ⟨A, bound_of_rows hA⟩
  have h_induced_nonvanishing : (χ.changeLevel (dvd_mul_left q 18480)).LFunction ρ ≠ 0 :=
    LFunction_ne_zero_of_primeRemainder_le (by omega) (by omega) hd₀_cop hβ
      h_criterion_bound _ hρ_ne hβρ
  rw [DirichletCharacter.LFunction_changeLevel _ χ h_pole] at h_induced_nonvanishing
  exact left_ne_zero_of_mul h_induced_nonvanishing

/-- **RH from the twisted table.** The rows' bound (`rowsUpper`), then the criterion
(`nonvanishing_of_rows`), then the functional equation (`New.zeta_zeros_on_line`). -/
theorem rh_of_twisted_table : RiemannHypothesis :=
  New.zeta_zeros_on_line (nonvanishing_of_rows fun _ _ hq₀ _ hβ => rowsUpper hq₀ hβ)

end TwistedTable

#print axioms TwistedTable.rh_of_twisted_table
