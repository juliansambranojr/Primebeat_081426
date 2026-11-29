/- B10.1 and B10.3 of `lean_stage3/design/table_side.md`: the principal character's bound, which
`TablePrincipal.rh_of_principal` takes as its hypothesis, proved from PNT+'s `ζ`. The principal
`L` mod `N` times `s − 1` is `(s − 1)·E(s)·ζ(s)` with `E` the Euler factors at `p | N`, so its
logarithmic derivative is `1/(s − 1) + E'/E + ζ'/ζ`. PNT+ bounds `ζ'/ζ` and keeps `ζ` nonzero on
`σ ≥ 1 − A/log^9|t|` for `|t| > 3`; `ZetaNoZerosInBox` and compactness cover `|t| ≤ 3`,
`σ ≤ 2`; the vertical-line bound covers `σ ≥ 2`. -/
import TablePrincipal
import PrimeNumberTheoremAnd.MediumPNT
import PrimeNumberTheoremAnd.ZetaBounds

open Complex Filter Set DirichletCharacter

namespace TableZeta

/-- The Euler factors at the primes dividing `N`. -/
noncomputable def E (N : ℕ) (w : ℂ) : ℂ := ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-w))

lemma factor_hasDerivAt (p : ℕ) (hp : p ≠ 0) (w : ℂ) :
    HasDerivAt (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) ((p : ℂ) ^ (-w) * Complex.log p) w := by
  have h := (hasDerivAt_neg w).const_cpow (c := (p : ℂ)) (Or.inl (by exact_mod_cast hp))
  convert (hasDerivAt_const w (1 : ℂ)).sub h using 1
  ring

lemma norm_cpow_le (p : ℕ) (hp : 2 ≤ p) {w : ℂ} (hw : 1 / 2 ≤ w.re) :
    ‖(p : ℂ) ^ (-w)‖ ≤ 3 / 4 := by
  rw [Complex.norm_natCast_cpow_of_pos (by omega), neg_re]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  calc (p : ℝ) ^ (-w.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp) (by norm_num)
    _ ≤ 3 / 4 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
          inv_le_comm₀ (by positivity) (by norm_num)]
        have h : (3 / 4 : ℝ)⁻¹ = √((4 / 3) ^ 2) := by
          rw [Real.sqrt_sq (by norm_num)]; norm_num
        rw [h]
        exact Real.sqrt_le_sqrt (by norm_num)

/-- The Euler factors are nonzero and differentiable on `re w ≥ 1/2`, with bounded logarithmic
derivative there. -/
lemma E_bound (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, 1 / 2 ≤ w.re →
    E N w ≠ 0 ∧ DifferentiableAt ℂ (E N) w ∧ ‖logDeriv (E N) w‖ ≤ K := by
  refine ⟨∑ p ∈ N.primeFactors, 4 * Real.log p,
    Finset.sum_nonneg fun p _ => mul_nonneg (by norm_num) (Real.log_natCast_nonneg p),
    fun w hw => ?_⟩
  have hp2 : ∀ p ∈ N.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hne : ∀ p ∈ N.primeFactors, (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) w ≠ 0 := by
    intro p hp h
    have h34 := norm_cpow_le p (hp2 p hp) hw
    have h1 : (p : ℂ) ^ (-w) = 1 := by
      have h' : 1 - (p : ℂ) ^ (-w) = 0 := h
      linear_combination -h'
    rw [h1, norm_one] at h34
    norm_num at h34
  have hd : ∀ p ∈ N.primeFactors, DifferentiableAt ℂ (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) w :=
    fun p hp => (factor_hasDerivAt p (by have := hp2 p hp; omega) w).differentiableAt
  have hEq : E N = ∏ p ∈ N.primeFactors, (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) := by
    ext z; simp [E, Finset.prod_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [E]; exact Finset.prod_ne_zero_iff.mpr fun p hp => hne p hp
  · rw [hEq]; exact DifferentiableAt.finsetProd hd
  · rw [hEq, logDeriv_prod hne hd]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hp0 : p ≠ 0 := by have := hp2 p hp; omega
    rw [logDeriv_apply, (factor_hasDerivAt p hp0 w).deriv, norm_div, norm_mul]
    have h34 := norm_cpow_le p (hp2 p hp) hw
    have hlog : ‖Complex.log (p : ℂ)‖ = Real.log p := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p), Complex.norm_real,
        Real.norm_of_nonneg (Real.log_natCast_nonneg p)]
    have hden : 1 / 4 ≤ ‖1 - (p : ℂ) ^ (-w)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-w))
      rw [norm_one] at this
      linarith
    have hL := Real.log_natCast_nonneg p
    rw [hlog, div_le_iff₀ (by linarith)]
    calc ‖(p : ℂ) ^ (-w)‖ * Real.log p ≤ 3 / 4 * Real.log p := by gcongr
      _ ≤ 4 * Real.log p * ‖1 - (p : ℂ) ^ (-w)‖ := by nlinarith

lemma L_eq (N : ℕ) [NeZero N] {w : ℂ} (hw : w ≠ 1) :
    LFunctionTrivChar₁ N w = (w - 1) * (E N w * riemannZeta w) := by
  simp only [LFunctionTrivChar₁, Function.update_of_ne hw]
  rw [LFunctionTrivChar_eq_mul_riemannZeta hw]
  rfl

lemma L_ne (N : ℕ) [NeZero N] {s : ℂ} (hE : E N s ≠ 0) (h : s = 1 ∨ riemannZeta s ≠ 0) :
    LFunctionTrivChar₁ N s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · exact LFunctionTrivChar₁_apply_one_ne_zero N
  · rw [L_eq N hs1]
    exact mul_ne_zero (sub_ne_zero.2 hs1) (mul_ne_zero hE (h.resolve_left hs1))

lemma logDeriv_L_eq (N : ℕ) [NeZero N] {s : ℂ} (hs1 : s ≠ 1) (hE : E N s ≠ 0)
    (hEd : DifferentiableAt ℂ (E N) s) (hζ : riemannZeta s ≠ 0) :
    logDeriv (LFunctionTrivChar₁ N) s =
      1 / (s - 1) + logDeriv (E N) s + logDeriv riemannZeta s := by
  have hev : LFunctionTrivChar₁ N =ᶠ[nhds s]
      (fun w : ℂ => w - 1) * (E N * riemannZeta) := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
    rw [L_eq N hw]
    rfl
  have h1 : logDeriv (LFunctionTrivChar₁ N) s =
      logDeriv ((fun w : ℂ => w - 1) * (E N * riemannZeta)) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hζd := differentiableAt_riemannZeta hs1
  have hprod : (E N * riemannZeta) s ≠ 0 := mul_ne_zero hE hζ
  rw [h1, logDeriv_mul (f := fun w : ℂ => w - 1) (g := E N * riemannZeta) s
      (sub_ne_zero.2 hs1) hprod (by fun_prop) (hEd.mul hζd),
    logDeriv_mul (f := E N) (g := riemannZeta) s hE hζ hEd hζd]
  have h2 : logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
    simp [logDeriv_apply]
  rw [h2]; ring

/-- **B10.1: the principal character's bound from PNT+'s `ζ`.** -/
theorem principal_bound (N : ℕ) [NeZero N] : TablePrincipal.PrincipalBound N := by
  obtain ⟨K, hK0, hK⟩ := E_bound N
  obtain ⟨A₁, hA₁, hzf⟩ := ZetaZeroFree
  obtain ⟨A₂, C, hC, hA₂, hbd, -⟩ := LogDerivZetaBoundedAndHolo
  obtain ⟨σ₂, hσ₂, hbox⟩ := ZetaNoZerosInBox 3
  set A := min A₁ A₂ with hA_def
  have hA : 0 < A := lt_min hA₁.1 hA₂.1
  set σ₃ := max σ₂ (1 / 2) with hσ₃_def
  have hσ₃ : σ₃ < 1 := max_lt hσ₂ (by norm_num)
  let L : ℂ → ℂ := LFunctionTrivChar₁ N
  have hLdiff : Differentiable ℂ L := differentiable_LFunctionTrivChar₁ N
  have hζne_box : ∀ s : ℂ, σ₂ ≤ s.re → |s.im| ≤ 3 → riemannZeta s ≠ 0 := fun s h1 h2 => by
    have := hbox s.im h2 s.re h1
    rwa [Complex.re_add_im] at this
  have hLne : ∀ s : ℂ, 1 / 2 ≤ s.re → (s = 1 ∨ riemannZeta s ≠ 0) → L s ≠ 0 :=
    fun s hs h => L_ne N (hK s hs).1 h
  have hlog_eq : ∀ s : ℂ, s ≠ 1 → 1 / 2 ≤ s.re → riemannZeta s ≠ 0 →
      logDeriv L s = 1 / (s - 1) + logDeriv (E N) s + logDeriv riemannZeta s :=
    fun s hs1 hs hζ => logDeriv_L_eq N hs1 (hK s hs).1 (hK s hs).2.1 hζ
  obtain ⟨M2, hM2⟩ : ∃ M2 : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖logDeriv riemannZeta s‖ ≤ M2 := by
    refine ⟨‖deriv riemannZeta ((2 : ℝ) : ℂ) / riemannZeta ((2 : ℝ) : ℂ)‖, fun s hs => ?_⟩
    have := dlog_riemannZeta_bdd_on_vertical_lines_generalized 2 s.re s.im (by norm_num) hs
    rw [Complex.re_add_im, neg_div, norm_neg] at this
    rw [logDeriv_apply]
    exact this
  let B : Set ℂ := Icc σ₃ 2 ×ℂ Icc (-3) 3
  obtain ⟨MB, hMB⟩ : ∃ MB : ℝ, ∀ s ∈ B, ‖logDeriv L s‖ ≤ MB := by
    have hBc : IsCompact B := isCompact_Icc.reProdIm isCompact_Icc
    have hcont : ContinuousOn (fun s => deriv L s / L s) B := by
      refine (hLdiff.contDiff.continuous_deriv le_rfl).continuousOn.div
        hLdiff.continuous.continuousOn fun s hs => ?_
      rw [Complex.mem_reProdIm] at hs
      obtain ⟨⟨h1, -⟩, ⟨h3, h4⟩⟩ := hs
      exact hLne s (le_trans (le_max_right _ _) h1)
        (Or.inr (hζne_box s (le_trans (le_max_left _ _) h1) (abs_le.2 ⟨h3, h4⟩)))
    obtain ⟨MB, hMB⟩ := hBc.exists_bound_of_continuousOn hcont
    exact ⟨MB, fun s hs => by rw [logDeriv_apply]; exact hMB s hs⟩
  have hentire : New.entireL (1 : DirichletCharacter ℂ N) = L := by simp [New.entireL, L]
  filter_upwards [eventually_ge_atTop (max (max 10 (1 / A))
    (max (max (C + 1) (1 / 3 + K + 1)) (max (1 + K + M2 + 1) (max (MB + 1) (1 / (1 - σ₃))))))]
    with l hl s hre hnorm
  rw [hentire]
  have hl10 : 10 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl
  have hlA : 1 / A ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl
  have hl_rest := le_trans (le_max_right _ _) hl
  have hlC : C + 1 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl_rest
  have hlK : 1 / 3 + K + 1 ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hl_rest
  have hl_rest2 := le_trans (le_max_right _ _) hl_rest
  have hlM2 : 1 + K + M2 + 1 ≤ l := le_trans (le_max_left _ _) hl_rest2
  have hl_rest3 := le_trans (le_max_right _ _) hl_rest2
  have hlMB : MB + 1 ≤ l := le_trans (le_max_left _ _) hl_rest3
  have hlσ : 1 / (1 - σ₃) ≤ l := le_trans (le_max_right _ _) hl_rest3
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hpow : ∀ n : ℕ, n ≠ 0 → l ≤ l ^ n := fun n hn => le_self_pow₀ hl1 hn
  have h25 := hpow 25 (by norm_num)
  have hinv : 1 / l ^ 25 ≤ 1 / l := one_div_le_one_div_of_le hl0 h25
  have hinv10 : 1 / l ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hl10
  have hre_half : 1 / 2 ≤ s.re := by linarith
  by_cases ht : 3 < |s.im|
  · -- `|t| > 3`: PNT+'s region and bound.
    have hs1 : s ≠ 1 := fun h => by rw [h] at ht; norm_num at ht
    have hlogt_pos : 0 < Real.log |s.im| := Real.log_pos (by linarith)
    have hlogt_le : Real.log |s.im| ≤ l := by
      have h' : |s.im| ≤ Real.exp l := (Complex.abs_im_le_norm s).trans hnorm
      calc Real.log |s.im| ≤ Real.log (Real.exp l) := Real.log_le_log (by linarith) h'
        _ = l := Real.log_exp l
    have hlog9 : Real.log |s.im| ^ 9 ≤ l ^ 9 := pow_le_pow_left₀ hlogt_pos.le hlogt_le 9
    have hlog9_pos : 0 < Real.log |s.im| ^ 9 := pow_pos hlogt_pos 9
    have hA_l : 1 / l ^ 25 ≤ A / l ^ 9 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h16 : 1 ≤ A * l ^ 16 := by
        have h1 : 1 ≤ A * l := by rw [div_le_iff₀ hA] at hlA; linarith
        nlinarith [hpow 16 (by norm_num)]
      calc 1 * l ^ 9 = l ^ 9 * 1 := by ring
        _ ≤ l ^ 9 * (A * l ^ 16) := mul_le_mul_of_nonneg_left h16 (by positivity)
        _ = A * l ^ 25 := by ring
    have hAlog : A / l ^ 9 ≤ A / Real.log |s.im| ^ 9 :=
      div_le_div_of_nonneg_left hA.le hlog9_pos hlog9
    have hreg : ∀ A' : ℝ, A ≤ A' → 1 - A' / Real.log |s.im| ^ 9 ≤ s.re := by
      intro A' hA'
      have : A / Real.log |s.im| ^ 9 ≤ A' / Real.log |s.im| ^ 9 :=
        div_le_div_of_nonneg_right hA' hlog9_pos.le
      linarith
    have hζ : riemannZeta s ≠ 0 := by
      rcases lt_or_ge s.re 1 with h | h
      · have := hzf s.re s.im ht ⟨hreg A₁ (min_le_left _ _), h⟩
        rwa [Complex.re_add_im] at this
      · exact riemannZeta_ne_zero_of_one_le_re h
    have hζ' : ‖logDeriv riemannZeta s‖ ≤ C * Real.log |s.im| ^ 9 := by
      have := hbd s.re s.im ht (Set.mem_Ici.2 (hreg A₂ (min_le_right _ _)))
      rw [Complex.re_add_im] at this
      rw [logDeriv_apply]
      exact this
    have hinv3 : ‖1 / (s - 1)‖ ≤ 1 / 3 := by
      rw [norm_div, norm_one]
      have : 3 ≤ ‖s - 1‖ := by
        have h' := Complex.abs_im_le_norm (s - 1)
        simp only [sub_im, one_im, sub_zero] at h'
        linarith
      exact one_div_le_one_div_of_le (by norm_num) this
    refine ⟨hLne s hre_half (Or.inr hζ), ?_⟩
    rw [hlog_eq s hs1 hre_half hζ]
    have hC9 : C * Real.log |s.im| ^ 9 ≤ l ^ 25 := by
      calc C * Real.log |s.im| ^ 9 ≤ C * l ^ 9 := by gcongr
        _ ≤ l ^ 16 * l ^ 9 := by
          gcongr
          linarith [hpow 16 (by norm_num)]
        _ = l ^ 25 := by ring
    calc ‖1 / (s - 1) + logDeriv (E N) s + logDeriv riemannZeta s‖
        ≤ ‖1 / (s - 1)‖ + ‖logDeriv (E N) s‖ + ‖logDeriv riemannZeta s‖ := norm_add₃_le
      _ ≤ 1 / 3 + K + C * Real.log |s.im| ^ 9 := by
          gcongr
          exact (hK s hre_half).2.2
      _ ≤ 2 * l ^ 25 := by linarith
  · push Not at ht
    by_cases hσ : 2 ≤ s.re
    · -- `|t| ≤ 3`, `σ ≥ 2`: the vertical-line bound.
      have hs1 : s ≠ 1 := fun h => by rw [h] at hσ; norm_num at hσ
      have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
      have hinv1 : ‖1 / (s - 1)‖ ≤ 1 := by
        rw [norm_div, norm_one]
        have : 1 ≤ ‖s - 1‖ := by
          have h' := Complex.re_le_norm (s - 1)
          simp only [sub_re, one_re] at h'
          linarith
        exact (one_div_le_one_div_of_le (by norm_num) this).trans (by norm_num)
      refine ⟨hLne s hre_half (Or.inr hζ), ?_⟩
      rw [hlog_eq s hs1 hre_half hζ]
      calc ‖1 / (s - 1) + logDeriv (E N) s + logDeriv riemannZeta s‖
          ≤ ‖1 / (s - 1)‖ + ‖logDeriv (E N) s‖ + ‖logDeriv riemannZeta s‖ := norm_add₃_le
        _ ≤ 1 + K + M2 := by
            gcongr
            · exact (hK s hre_half).2.2
            · exact hM2 s hσ
        _ ≤ 2 * l ^ 25 := by nlinarith
    · -- `|t| ≤ 3`, `σ < 2`: the box, by compactness.
      push Not at hσ
      have h1σ : 1 / l ≤ 1 - σ₃ := by
        have h' := one_div_le_one_div_of_le (by have := sub_pos.2 hσ₃; positivity) hlσ
        rwa [one_div_one_div] at h'
      have hsB : s ∈ B := by
        rw [Complex.mem_reProdIm]
        exact ⟨⟨by linarith, hσ.le⟩, abs_le.1 ht⟩
      refine ⟨hLne s hre_half
        (Or.inr (hζne_box s (by linarith [le_max_left σ₂ (1 / 2)]) ht)), ?_⟩
      calc ‖logDeriv L s‖ ≤ MB := hMB s hsB
        _ ≤ 2 * l ^ 25 := by nlinarith

/-- **B10.3: RH, with the principal characters' input from the plain table's `ζ`.** The far rows
by the Tauberian step with the principal `L` bounded by PNT+'s `ζ` (`principal_bound`), the near
rows by the main inequality, the criterion by the table's Landau lemma. -/
theorem rh_of_plain_table_zeta : RiemannHypothesis :=
  TablePrincipal.rh_of_principal fun N _ => principal_bound N

end TableZeta

#print axioms TableZeta.principal_bound
#print axioms TableZeta.rh_of_plain_table_zeta
