/- B8.2 and B8.3 of `lean_stage3/design/table_side.md`. B8.2: the RH proof's one-sided criterion
`New.LFunction_ne_zero_of_primeRemainder_le`, with its one use of `IsPolar.landau` replaced by the
table's `TablePolar.landau`. B8.3: path 2, RH from the twisted table's rows through that criterion. -/
import New.Main
import New.Reduction.Zeros.Criterion
import Lib.Analytic.QuadraticTwist
import TwistedTable
import TablePolar

open Complex Filter Nat Real Set MeasureTheory Topology New

namespace TableCriterion

/-- **One-sided criterion, closed by the table's Landau lemma.** The statement of
`New.LFunction_ne_zero_of_primeRemainder_le`; the proof is its proof with `TablePolar.landau` in
place of `IsPolar.landau`. -/
theorem LFunction_ne_zero {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ}
    (hd₀_mod : d₀ % 8 = 7) (hd₀_cop : d₀.Coprime q₀) {β : ℝ} (hβ : 1 / 2 < β)
    (h_bound : ∀ d : Primes, (d : ℕ) ≡ d₀ [MOD q₀] →
      ∃ A : ℝ, ∀ᶠ x : ℝ in atTop, primeRemainder d q₀ x ≤ A * x ^ (β - 1))
    (ψ : DirichletCharacter ℂ q₀) {ρ : ℂ} (hρ_ne : ρ ≠ 1) (hρ_re : β < ρ.re) :
    ψ.LFunction ρ ≠ 0 := by
  have h_mod (d : Primes) (hd : ((d : ℕ) : ZMod q₀) = d₀) : (d : ℕ) ≡ d₀ [MOD q₀] :=
    (ZMod.natCast_eq_natCast_iff d d₀ q₀).1 hd
  have h_class (d : Primes) (hd : ((d : ℕ) : ZMod q₀) = d₀) : (d : ℕ) % 8 = 7 ∧ q₀.Coprime d := by
    have h_mod_eight : (d : ℕ) % 8 = d₀ % 8 := (h_mod d hd).of_dvd hq₀
    exact ⟨h_mod_eight.trans hd₀_mod, Coprime.symm ((h_mod d hd).gcd_eq.trans hd₀_cop)⟩
  obtain ⟨d, hd, h_twist⟩ : ∃ d : Primes, ((d : ℕ) : ZMod q₀) = d₀ ∧
      ∀ (χ : DirichletCharacter ℂ q₀) (s : ℂ),
        β ≤ re s → |im s| ≤ |ρ.im| → entireL (quadTwist χ d) s ≠ 0 :=
    exists_entireL_quadTwist_ne_zero |ρ.im| hβ ((ZMod.isUnit_iff_coprime d₀ q₀).2 hd₀_cop) h_class
  obtain ⟨hd_mod, hd_cop⟩ := h_class d hd
  let n (s : ℂ) : ℕ := ∑ χ : DirichletCharacter ℂ q₀, analyticOrderNatAt (entireL χ) s
  obtain ⟨r, h_polar, hr⟩ : ∃ r : ℂ → ℂ, IsPolar (fun v : ℝ ↦ primeRemainder d q₀ v.exp) r ∧
      ∀ s : ℂ, β < s.re → |s.im| ≤ |ρ.im| → r s = n s / φ q₀ / (s * (1 - s)) := by
    refine ⟨_, isPolar_primeRemainder hd_mod hd_cop, fun s h_re h_im ↦ ?_⟩
    have h_twist_order (χ : DirichletCharacter ℂ q₀) :
        analyticOrderNatAt (entireL (quadTwist χ d)) s = 0 :=
      (analyticOrderNatAt_entireL_eq_zero_iff (quadTwist χ d) s).2 (h_twist χ s h_re.le h_im)
    simp [n, h_twist_order]
  have h_nonneg (x : ℝ) (hx : β < x) : 0 ≤ (r x).re := by
    have h_real : r x = (n x / φ q₀ / (x * (1 - x)) : ℝ) := by simpa using hr x hx (by simp)
    rw [h_real, ofReal_re]
    obtain hx_le | hx_ge : x ≤ 1 ∨ 1 ≤ x := le_total x 1
    · have h_denom : 0 ≤ x * (1 - x) := mul_nonneg (by linarith) (sub_nonneg.2 hx_le)
      positivity
    · have hn : n x = 0 := Finset.sum_eq_zero fun χ _ ↦
        (analyticOrderNatAt_entireL_eq_zero_iff χ x).2 (entireL_ne_zero χ hx_ge)
      simp [hn]
  obtain ⟨A, hA⟩ := h_bound d (h_mod d hd)
  have h_exp : ∀ᶠ v : ℝ in atTop, primeRemainder d q₀ v.exp ≤ A * Real.exp ((β - 1) * v) := by
    filter_upwards [tendsto_exp_atTop.eventually hA] with v hv
    rwa [mul_comm (β - 1) v, Real.exp_mul]
  -- The one changed line: the table's Landau lemma in place of `h_polar.landau`.
  have h_landau : r ρ = 0 := TablePolar.landau h_polar (by linarith) h_nonneg h_exp hρ_re
  have hρ_ne_zero : ρ ≠ 0 := ne_zero_of_re_pos (by linarith)
  rw [hr ρ hρ_re le_rfl] at h_landau
  have h_count : n ρ = 0 := by
    simpa [hρ_ne_zero, sub_ne_zero.2 hρ_ne.symm, NeZero.ne] using h_landau
  have h_entire : entireL ψ ρ ≠ 0 := (analyticOrderNatAt_entireL_eq_zero_iff ψ ρ).1
    (Finset.sum_eq_zero_iff.1 h_count ψ (Finset.mem_univ ψ))
  exact (entireL_ne_zero_iff ψ hρ_ne).1 h_entire

/-- **No Dirichlet `L`-function vanishes right of one half, from the twisted table, by the table's
Landau lemma.** `TwistedTable.nonvanishing_of_rows` with `LFunction_ne_zero` as its criterion. -/
theorem nonvanishing_of_rows'
    (hrows : ∀ (q₀ : ℕ) [NeZero q₀], 18480 ∣ q₀ → ∀ β : ℝ, 1 / 2 < β →
      TwistedTable.StmtRowsUpper q₀ (q₀ / 2 - 1) β) :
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
    exact ⟨A, TwistedTable.bound_of_rows hA⟩
  have h_induced_nonvanishing : (χ.changeLevel (dvd_mul_left q 18480)).LFunction ρ ≠ 0 :=
    LFunction_ne_zero (by omega) (by omega) hd₀_cop hβ h_criterion_bound _ hρ_ne hβρ
  rw [DirichletCharacter.LFunction_changeLevel _ χ h_pole] at h_induced_nonvanishing
  exact left_ne_zero_of_mul h_induced_nonvanishing

/-- **Path 2: RH from the twisted table, closed by the table's Landau lemma.** The rows' bound
(`TwistedTable.rowsUpper`), the criterion with the table's Landau lemma
(`nonvanishing_of_rows'`), then the functional equation (`New.zeta_zeros_on_line`). -/
theorem rh_of_twisted_table' : RiemannHypothesis :=
  New.zeta_zeros_on_line
    (nonvanishing_of_rows' fun _ _ hq₀ _ hβ => TwistedTable.rowsUpper hq₀ hβ)

end TableCriterion

#print axioms TableCriterion.rh_of_twisted_table'
