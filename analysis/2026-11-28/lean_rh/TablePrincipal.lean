/- B10 of `lean_stage3/design/table_side.md`: the far rows' prime number theorem with its principal
character taken from the plain π table's `ζ`. The RH proof's far-row theorem
(`eventually_abs_primeRemainder_le`) is a Tauberian step on a transform whose analytic input is a
bound for each `L(s, ψ)`, `ψ` mod `q`, and each twist. The principal `L` is `(s − 1)·ζ(s)` times
finitely many Euler factors; here its bound is a hypothesis, `PrincipalBound`, in place of the RH
proof's `eventually_norm_logDeriv_entireL_le`. -/
import New.Main
import New.Reduction.Zeros.PrimeNumberTheorem
import TableFarRows

open Complex Filter Finset Real New

namespace TablePrincipal

/-- The principal character's `L` (times `s − 1`) is nonzero, with logarithmic derivative at most
`2 l^25`, on `re s ≥ 1 − l^(−25)`, `|s| ≤ e^l`, for all large `l`. -/
def PrincipalBound (N : ℕ) [NeZero N] : Prop :=
  ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
    entireL (1 : DirichletCharacter ℂ N) s ≠ 0 ∧
      ‖logDeriv (entireL (1 : DirichletCharacter ℂ N)) s‖ ≤ 2 * l ^ 25

/-- B10.2, after `New.eventually_norm_logDerivMean_div_le`, with the principal character's bound
as a hypothesis. -/
lemma logDerivMean_div_le (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] (hP : PrincipalBound q) :
    ∀ᶠ l : ℝ in atTop, ∀ s : ℂ,
    1 - 1 / l ^ 26 ≤ s.re → ‖s‖ ≤ rexp l →
      DifferentiableAt ℂ (fun z : ℂ ↦ logDerivMean d q z / z) s ∧
        ‖logDerivMean d q s / s‖ ≤ l ^ 26 := by
  have h_char : ∀ᶠ l : ℝ in atTop, ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ),
      1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
        entireL ψ s ≠ 0 ∧ ‖logDeriv (entireL ψ) s‖ ≤ 2 * l ^ 25 := by
    refine eventually_all.2 fun ψ => ?_
    rcases eq_or_ne ψ 1 with rfl | _
    · exact hP
    · exact eventually_norm_logDeriv_entireL_le ψ
  have h_twist : ∀ᶠ l : ℝ in atTop, ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ),
      1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
        entireL (quadTwist ψ d) s ≠ 0 ∧ ‖logDeriv (entireL (quadTwist ψ d)) s‖ ≤ 2 * l ^ 25 :=
    eventually_all.2 fun ψ ↦ eventually_norm_logDeriv_entireL_le (quadTwist ψ d)
  filter_upwards [h_char, h_twist, eventually_ge_atTop (10 : ℝ)]
    with l hl_char hl_twist hl s h_re h_norm
  have hl_two : 2 ≤ l := by linarith
  have hl_one : 1 ≤ l := one_le_two.trans hl_two
  have h_re' : 1 - 1 / l ^ 25 ≤ s.re := by
    linarith [one_div_pow_le_one_div_pow_of_le hl_one (show 25 ≤ 26 by norm_num)]
  have h_half : 1 / 2 ≤ s.re := by
    have h_pow : 2 ≤ l ^ 25 := hl_two.trans (le_self_pow₀ hl_one (by simp))
    linarith [one_div_le_one_div_of_le two_pos h_pow]
  obtain ⟨h_char_ne, h_char_le⟩ := forall_and.1 fun ψ ↦ hl_char ψ s h_re' h_norm
  obtain ⟨h_twist_ne, h_twist_le⟩ := forall_and.1 fun ψ ↦ hl_twist ψ s h_re' h_norm
  constructor
  · exact (analyticAt_logDerivMean h_char_ne h_twist_ne).differentiableAt.fun_div
      differentiableAt_id (ne_zero_of_re_pos (by linarith))
  · calc ‖logDerivMean d q s / s‖ ≤ (2 * (2 * l ^ 25) + 1) / (1 / 2) := by
          grw [norm_div, norm_logDerivMean_le h_char_le h_twist_le, ← re_le_norm s, ← h_half]
      _ ≤ 10 * l ^ 25 := by linarith [one_le_pow₀ hl_one (n := 25)]
      _ ≤ l ^ 26 := by grw [hl, pow_succ' l 25]

/-- B10.2, after `New.eventually_abs_primeRemainder_le`: the far-row prime number theorem with the
principal character's bound as a hypothesis. -/
theorem abs_primeRemainder_le {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q] (hd : d ≠ 2)
    (h_cop : q.Coprime d) (hP : PrincipalBound q) (B : ℕ) :
    ∀ᶠ y : ℝ in atTop, |primeRemainder d q y| ≤ 1 / y.log ^ B := by
  let F : ℂ → ℂ := fun s ↦ logDerivMean d q s / s
  have h_transform (s : ℂ) (hs : 2 < s.re) : (F s - F 1) / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, (primeRemainder d q (rexp v) : ℂ) * cexp ((1 - s) * v) := by
    simp [F, integral_primeRemainder hd h_cop hs, ofReal_re_logDerivMean_one hd h_cop]
  have h_bound : ∀ᶠ v : ℝ in atTop, |primeRemainder d q (rexp v)| ≤ 1 / v ^ B :=
    eventually_abs_le_inv_pow_of_transform (by fun_prop [primeRemainder, lambdaKSum])
      (fun u v ↦ abs_primeRemainder_exp_sub_le) h_transform (logDerivMean_div_le d q hP) B
  filter_upwards [tendsto_log_atTop.eventually h_bound, eventually_gt_atTop 0] with y hy hy_pos
  rwa [Real.exp_log hy_pos] at hy

/-- The far rows, with the principal character's bound as a hypothesis. -/
lemma far_rows_of_principal (d : Nat.Primes) (q : ℕ) [NeZero q] (hd : (d : ℕ) ≠ 2)
    (h_cop : q.Coprime d) (hP : PrincipalBound q) : TableFarRows.StmtFarRows d q := by
  intro B
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (abs_primeRemainder_le hd h_cop hP B)
  obtain ⟨N, hN'⟩ := pow_unbounded_of_one_lt Y (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop N] with r hr a ha
  apply hY
  calc Y ≤ (2 : ℝ) ^ N := hN'.le
    _ ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
    _ ≤ a * 2 ^ r := le_mul_of_one_le_left (by positivity) ha.1

/-- **RH from the principal characters' bound.** The far rows by the Tauberian step with the
principal characters' `L` bounded by `PrincipalBound`, the near rows by the main inequality, the
criterion by the table's Landau lemma. -/
theorem rh_of_principal (hP : ∀ (N : ℕ) [NeZero N], PrincipalBound N) : RiemannHypothesis := by
  refine TableFarRows.rh_of_far_rows fun q₀ _ hq₀ d hd => ?_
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
  exact ⟨far_rows_of_principal d q₀ hd2 h_cop (hP q₀),
    far_rows_of_principal d 1 hd2 (Nat.coprime_one_left _) (hP 1)⟩

end TablePrincipal

#print axioms TablePrincipal.rh_of_principal
