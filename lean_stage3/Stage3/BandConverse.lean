/-
BandConverse — RH with simple zeros gives the band margin. Block T26 of
`lean_stage3/design/table_to_proof.md`, design slug `table_to_proof.md#t26`. 2026-12-03.

  flip                     Re ρ = 1/2, order ρ = 1 ⊢ ∃ ε > 0, lineRe a · lineRe b < 0 across γ within ε
  run_of                   RH, simple, 0 < T, lineRe T ≠ 0 ⊢ Run T (zerosUpTo T).card
  bandMargin_of_rh_simple  RiemannHypothesis, simple ⊢ StmtBandMargin
  bandMargin_iff           StmtBandMargin ↔ RiemannHypothesis ∧ every zero simple

Moved from `analysis/2026-12-03/scratchpad/` into the tree.

Pinned: flip, run_of, bandMargin_of_rh_simple, bandMargin_iff.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.BandMargin
import Stage3.ClosedLoopJoin
import Stage3.ChainHalfZeros

/-!
BandConverse — RH with every zero simple gives the band margin.

With `F = lineRe` the margin is `lineRe ≠ 0` at the run's points. A simple zero on the line flips the
sign of `lineRe` (`flip`). Between zeros the sign holds. So the points just past each zero, read in
order, form a run of sign changes as long as the zero count (`run_of`). With
`ChainHalfZeros.bandMargin_simple` this gives `bandMargin_iff`: `StmtBandMargin ↔ RH ∧ every zero simple`.
-/

namespace BandConverse

open Complex Kadiri LineCount Filter Topology

noncomputable section

local notation "L" => BandMargin.lineRe

/-- The point of the line at height `t`. -/
def zl (t : ℝ) : ℂ := 1/2 + t * I

theorem zl_re (t : ℝ) : (zl t).re = 1/2 := by simp [zl]

theorem zl_im (t : ℝ) : (zl t).im = t := by simp [zl]

/-- `Λ = Γℝ · ζ` on the line. -/
theorem xi_eq (t : ℝ) : completedRiemannZeta (zl t) = Gammaℝ (zl t) * riemannZeta (zl t) := by
  have hre : 0 < (zl t).re := by rw [zl_re]; norm_num
  have h0 : zl t ≠ 0 := fun h => by rw [h] at hre; simp at hre
  rw [riemannZeta_def_of_ne_zero h0]
  field_simp [Gammaℝ_ne_zero_of_re_pos hre]

theorem lineRe_eq_zero {t : ℝ} (h : riemannZeta (zl t) = 0) : L t = 0 := by
  show (completedRiemannZeta (zl t)).re = 0
  rw [xi_eq, h, mul_zero, zero_re]

theorem lineRe_ne_zero {t : ℝ} (h : riemannZeta (zl t) ≠ 0) : L t ≠ 0 := by
  have hre : 0 < (zl t).re := by rw [zl_re]; norm_num
  have hΛ : completedRiemannZeta (zl t) ≠ 0 := by
    rw [xi_eq]; exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hre) h
  intro hL
  apply hΛ
  apply Complex.ext
  · rw [zero_re]; exact hL
  · rw [zero_im]; exact HardyZ.xi_line_real t

theorem mem_of_zero {t : ℝ} (h : riemannZeta (zl t) = 0) : zl t ∈ NontrivialZeros := by
  refine ⟨?_, Set.mem_univ _, h⟩
  rw [zl_re]
  norm_num

theorem eq_zl (hRH : ∀ ρ : NontrivialZeros, (ρ : ℂ).re = 1/2) (ρ : NontrivialZeros) :
    (ρ : ℂ) = zl (ρ : ℂ).im :=
  Complex.ext (by rw [zl_re, hRH ρ]) (by rw [zl_im])

theorem eq_of_im (hRH : ∀ ρ : NontrivialZeros, (ρ : ℂ).re = 1/2) {z w : NontrivialZeros}
    (h : (z : ℂ).im = (w : ℂ).im) : z = w :=
  Subtype.ext (Complex.ext (by rw [hRH z, hRH w]) h)

/-! ## 1. A simple zero on the line flips the sign of `lineRe` -/

/-- **A simple zero flips the sign.** Near a zero `ρ = 1/2 + iγ` of order one, `ζ(s) = (s − ρ) g(s)` with
`g(ρ) ≠ 0`, so `Λ(1/2 + it) = i (t − γ) H(1/2 + it)` with `H = Γℝ·g`. `Λ` is real on the line, so `Re H(ρ) = 0`,
so `Im H(ρ) ≠ 0`, and `lineRe t = −(t − γ) Im H(1/2 + it)` changes sign at `γ`. -/
theorem flip (ρ : NontrivialZeros) (hre : (ρ : ℂ).re = 1/2) (h1 : riemannZeta.order (ρ : ℂ) = 1) :
    ∃ ε > 0, ∀ a b : ℝ, (ρ : ℂ).im - ε < a → a < (ρ : ℂ).im → (ρ : ℂ).im < b →
      b < (ρ : ℂ).im + ε → L a * L b < 0 := by
  set γ := (ρ : ℂ).im with hγ
  have hρ : (ρ : ℂ) = zl γ := Complex.ext (by rw [zl_re, hre]) (by rw [zl_im])
  have han := riemannZeta_analyticAt_nontrivialZero ρ
  have hord : meromorphicOrderAt riemannZeta (ρ : ℂ) = ((1 : ℤ) : WithTop ℤ) := by
    unfold riemannZeta.order at h1
    by_cases ht : meromorphicOrderAt riemannZeta (ρ : ℂ) = ⊤
    · rw [ht] at h1; simp at h1
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ht
      rw [← hn] at h1 ⊢
      simp at h1
      rw [h1]
  obtain ⟨g, hg, hg0, hfac⟩ := (meromorphicOrderAt_eq_int_iff han.meromorphicAt).1 hord
  set H : ℂ → ℂ := fun s => Gammaℝ s * g s with hH
  have hρre : 0 < (ρ : ℂ).re := by rw [hre]; norm_num
  have hΓ : Gammaℝ (ρ : ℂ) ≠ 0 := Gammaℝ_ne_zero_of_re_pos hρre
  have hΓc : ContinuousAt Gammaℝ (ρ : ℂ) := by
    have := (differentiable_Gammaℝ_inv.continuous.continuousAt (x := (ρ : ℂ))).inv₀ (inv_ne_zero hΓ)
    have e : (fun s => (Gammaℝ s)⁻¹)⁻¹ = Gammaℝ := by funext s; simp
    rw [e] at this
    exact this
  have hHc : ContinuousAt H (ρ : ℂ) := hΓc.mul hg.continuousAt
  have hH0 : H (ρ : ℂ) ≠ 0 := mul_ne_zero hΓ hg0
  have hzc : Continuous zl := by unfold zl; fun_prop
  have hzγ : zl γ = (ρ : ℂ) := hρ.symm
  have hHt : ContinuousAt (fun t => H (zl t)) γ := hHc.comp_of_eq hzc.continuousAt hzγ
  -- the factorization, read on the line
  have htend : Tendsto zl (𝓝[≠] γ) (𝓝[≠] (ρ : ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · rw [← hzγ]; exact hzc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun t ht => ?_
      intro he
      apply ht
      have := congrArg Complex.im he
      rw [hρ, zl_im, zl_im] at this
      exact this
  have hfac' := htend.eventually hfac
  have hform : ∀ᶠ t in 𝓝[≠] γ,
      completedRiemannZeta (zl t) = ((t - γ : ℝ) : ℂ) * I * H (zl t) := by
    filter_upwards [hfac'] with t ht
    have hd : zl t - (ρ : ℂ) = ((t - γ : ℝ) : ℂ) * I := by
      rw [hρ]; simp only [zl]; push_cast; ring
    rw [xi_eq, ht, zpow_one, smul_eq_mul, hd, hH]
    ring
  -- `Re H = 0` off γ, hence at γ
  have hreH : ∀ᶠ t in 𝓝[≠] γ, (H (zl t)).re = 0 := by
    filter_upwards [hform, self_mem_nhdsWithin] with t ht htne
    have him := HardyZ.xi_line_real t
    have e : (completedRiemannZeta (zl t)).im = (t - γ) * (H (zl t)).re := by
      rw [ht]; simp [Complex.mul_im, Complex.mul_re]
    change (completedRiemannZeta (zl t)).im = 0 at him
    rw [e] at him
    have hne : t - γ ≠ 0 := sub_ne_zero.mpr htne
    exact (mul_eq_zero.mp him).resolve_left hne
  have hreγ : (H (zl γ)).re = 0 := by
    have hc1 : Tendsto (fun t => (H (zl t)).re) (𝓝[≠] γ) (𝓝 (H (zl γ)).re) :=
      (Complex.continuous_re.continuousAt.comp hHt).tendsto.mono_left nhdsWithin_le_nhds
    have hc2 : Tendsto (fun t => (H (zl t)).re) (𝓝[≠] γ) (𝓝 0) :=
      tendsto_const_nhds.congr' (hreH.mono fun t ht => ht.symm)
    exact tendsto_nhds_unique hc1 hc2
  set c := (H (zl γ)).im with hc
  have hc0 : c ≠ 0 := by
    intro h0
    apply hH0
    rw [← hzγ]
    exact Complex.ext hreγ h0
  have hvc : ContinuousAt (fun t => (H (zl t)).im * c) γ :=
    (Complex.continuous_im.continuousAt.comp hHt).mul continuousAt_const
  have hsign : ∀ᶠ t in 𝓝 γ, 0 < (H (zl t)).im * c :=
    continuousAt_const.eventually_lt hvc (by show (0 : ℝ) < c * c; exact mul_self_pos.mpr hc0)
  have hall : ∀ᶠ t in 𝓝[≠] γ, L t = -((t - γ) * (H (zl t)).im) ∧ 0 < (H (zl t)).im * c := by
    filter_upwards [hform, nhdsWithin_le_nhds hsign] with t ht hs
    refine ⟨?_, hs⟩
    show (completedRiemannZeta (zl t)).re = _
    rw [ht]
    simp [Complex.mul_re, Complex.mul_im]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
  obtain ⟨ε, hε, hε'⟩ := hall
  refine ⟨ε, hε, fun a b ha1 ha2 hb1 hb2 => ?_⟩
  have hda : dist a γ < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hdb : dist b γ < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨hLa, hA⟩ := hε' hda (ne_of_lt ha2)
  obtain ⟨hLb, hB⟩ := hε' hdb (ne_of_gt hb1)
  set va := (H (zl a)).im
  set vb := (H (zl b)).im
  have hvv : 0 < va * vb := by
    by_contra hn
    have hn' : va * vb ≤ 0 := not_lt.mp hn
    have h1 := mul_pos hA hB
    have h2 := mul_nonpos_of_nonpos_of_nonneg hn' (mul_self_nonneg c)
    have e : va * c * (vb * c) = va * vb * (c * c) := by ring
    linarith
  have hab : (a - γ) * (b - γ) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [hLa, hLb]
  have e : -((a - γ) * va) * -((b - γ) * vb) = (a - γ) * (b - γ) * (va * vb) := by ring
  rw [e]
  exact mul_neg_of_neg_of_pos hab hvv

/-! ## 2. Runs of sign changes -/

/-- A run of `k + 1` points ending at `T`, `lineRe` nonzero at each and changing sign between neighbours. -/
def Run (T : ℝ) (k : ℕ) : Prop :=
  ∃ t : Fin (k + 1) → ℝ, StrictMono t ∧ 0 < t 0 ∧ t (Fin.last k) = T ∧
    (∀ i : Fin k, L (t i.castSucc) * L (t i.succ) < 0) ∧ ∀ j, L (t j) ≠ 0

theorem run_zero {T : ℝ} (hT : 0 < T) (hL : L T ≠ 0) : Run T 0 :=
  ⟨fun _ => T, fun i j hij => absurd hij (by have := i.isLt; have := j.isLt; rw [Fin.lt_def]; omega), hT, rfl, fun i => i.elim0, fun _ => hL⟩

theorem run_snoc {T₀ T : ℝ} {k : ℕ} (h : Run T₀ k) (hlt : T₀ < T) (hs : L T₀ * L T < 0) :
    Run T (k + 1) := by
  obtain ⟨t, hmono, h0, hlast, hsc, hnz⟩ := h
  have hT : L T ≠ 0 := by
    intro h; rw [h, mul_zero] at hs; exact lt_irrefl _ hs
  refine ⟨(Fin.snoc t T : Fin (k + 1 + 1) → ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hlast]; exact hlt
    | cast j =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hmono Fin.castSucc_lt_succ
  · show 0 < (Fin.snoc t T : Fin (k + 1 + 1) → ℝ) (Fin.castSucc 0)
    rw [Fin.snoc_castSucc]; exact h0
  · exact Fin.snoc_last _ _
  · intro i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hlast]; exact hs
    | cast j =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hsc j
  · intro j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hT
    | cast j => rw [Fin.snoc_castSucc]; exact hnz j

/-- **RH with simple zeros gives a run as long as the zero count**, ending at any height `T > 0` where
`lineRe T ≠ 0`. Induction on the count: drop the highest zero, take the run to just below it, and add `T`;
the flip at the highest zero and the constant sign above it make the new pair a sign change. -/
theorem run_of (hRH : ∀ ρ : NontrivialZeros, (ρ : ℂ).re = 1/2)
    (hs : ∀ ρ : NontrivialZeros, riemannZeta.order (ρ : ℂ) = 1) :
    ∀ N : ℕ, ∀ T : ℝ, 0 < T → L T ≠ 0 → (zerosUpTo T).card = N → Run T N := by
  intro N
  induction N with
  | zero => intro T hT hL _; exact run_zero hT hL
  | succ N ih =>
    intro T hT hL hcard
    have hne : (zerosUpTo T).Nonempty := by rw [← Finset.card_pos, hcard]; omega
    obtain ⟨ρ, hρmem, hmax⟩ :=
      Finset.exists_max_image (zerosUpTo T) (fun z : NontrivialZeros => (z : ℂ).im) hne
    have hzero_mem : ∀ s : ℝ, 0 < s → s ≤ T → riemannZeta (zl s) = 0 →
        ∃ z ∈ zerosUpTo T, (z : ℂ).im = s := by
      intro s hs0 hsT hz
      refine ⟨⟨zl s, mem_of_zero hz⟩, mem_zerosUpTo.mpr ⟨?_, ?_⟩, zl_im s⟩
      · show 0 < (zl s).im; rw [zl_im]; exact hs0
      · show (zl s).im ≤ T; rw [zl_im]; exact hsT
    set γ := (ρ : ℂ).im with hγ
    obtain ⟨hγ0, hγT⟩ := mem_zerosUpTo.mp hρmem
    have hγlt : γ < T := by
      rcases lt_or_eq_of_le hγT with h | h
      · exact h
      · exfalso
        apply hL
        apply lineRe_eq_zero
        have e : zl T = (ρ : ℂ) := by rw [eq_zl hRH ρ]; congr 1; linarith
        rw [e]
        exact riemannZeta_nontrivialZero_zero ρ
    obtain ⟨ε, hε, hflip⟩ := flip ρ (hRH ρ) (hs ρ)
    set S := (zerosUpTo T).erase ρ with hS
    have hbelow : ∀ z ∈ S, (z : ℂ).im < γ := by
      intro z hz
      obtain ⟨hzρ, hzmem⟩ := Finset.mem_erase.mp hz
      rcases lt_or_eq_of_le (hmax z hzmem) with h | h
      · exact h
      · exact absurd (eq_of_im hRH h) hzρ
    obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ z ∈ S, (z : ℂ).im < γ - δ := by
      rcases S.eq_empty_or_nonempty with he | hne'
      · exact ⟨1, one_pos, by simp [he]⟩
      · obtain ⟨z₀, hz₀, hz₀max⟩ :=
          Finset.exists_max_image S (fun z : NontrivialZeros => (z : ℂ).im) hne'
        have h₀ := hbelow z₀ hz₀
        refine ⟨(γ - (z₀ : ℂ).im) / 2, by linarith, fun z hz => ?_⟩
        have := hz₀max z hz
        linarith
    obtain ⟨m, hm0, hm1, hm2, hm3⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ δ ∧ m ≤ ε / 2 ∧ m ≤ γ / 2 :=
      ⟨min (min δ (ε / 2)) (γ / 2), lt_min (lt_min hδ (by linarith)) (by linarith),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        min_le_right _ _⟩
    have hST₀ : ∀ z ∈ S, (z : ℂ).im < γ - m := fun z hz => by have := hδS z hz; linarith
    have hzT₀ : zerosUpTo (γ - m) = S := by
      ext z
      rw [mem_zerosUpTo, hS, Finset.mem_erase, mem_zerosUpTo]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨fun h => ?_, h0, by linarith⟩
        rw [h] at h1
        linarith
      · rintro ⟨hne, h0, h1⟩
        exact ⟨h0, (hST₀ z (Finset.mem_erase.mpr ⟨hne, mem_zerosUpTo.mpr ⟨h0, h1⟩⟩)).le⟩
    have hcardS : S.card = N := by
      rw [hS, Finset.card_erase_of_mem hρmem, hcard]; rfl
    have hLT₀ : L (γ - m) ≠ 0 := by
      apply lineRe_ne_zero
      intro hz
      obtain ⟨z, hzmem, hzim⟩ := hzero_mem (γ - m) (by linarith) (by linarith) hz
      by_cases hzρ : z = ρ
      · rw [hzρ] at hzim; linarith
      · have := hST₀ z (Finset.mem_erase.mpr ⟨hzρ, hzmem⟩); linarith
    have hrun := ih (γ - m) (by linarith) hLT₀ (by rw [hzT₀, hcardS])
    obtain ⟨b, hbγ, hbε, hbT⟩ : ∃ b : ℝ, γ < b ∧ b < γ + ε ∧ b ≤ T :=
      ⟨min (γ + ε / 2) T, lt_min (by linarith) hγlt, (min_le_left _ _).trans_lt (by linarith),
        min_le_right _ _⟩
    have h1 : L (γ - m) * L b < 0 := hflip _ _ (by linarith) (by linarith) hbγ hbε
    have hnz : ∀ s, γ < s → s ≤ T → L s ≠ 0 := by
      intro s hs1 hs2
      apply lineRe_ne_zero
      intro hz
      obtain ⟨z, hzmem, hzim⟩ := hzero_mem s (by linarith) hs2 hz
      have := hmax z hzmem
      linarith
    have h2 : 0 < L b * L T := by
      rcases lt_or_eq_of_le hbT with hlt | heq
      · rcases lt_or_gt_of_ne (mul_ne_zero (hnz b hbγ hbT) hL) with hneg | hpos
        · exfalso
          obtain ⟨s, hs', hzs⟩ := strictSignChange_zero_on_line hlt hneg
          exact hnz s (by linarith [hs'.1]) hs'.2.le (lineRe_eq_zero hzs)
        · exact hpos
      · rw [heq]; exact mul_self_pos.mpr hL
    have h3 : L (γ - m) * L T < 0 := by
      by_contra hc
      have hc' : 0 ≤ L (γ - m) * L T := not_lt.mp hc
      have e : L (γ - m) * L b * (L b * L T) = L (γ - m) * L T * (L b * L b) := by ring
      have := mul_neg_of_neg_of_pos h1 h2
      have := mul_nonneg hc' (mul_self_nonneg (L b))
      linarith
    exact run_snoc hrun (by linarith) h3

/-! ## 3. The converse -/

/-- **RH with every zero simple gives the band margin**, with `F = lineRe`. -/
theorem bandMargin_of_rh_simple (hRH : RiemannHypothesis)
    (hs : ∀ ρ : NontrivialZeros, riemannZeta.order (ρ : ℂ) = 1) : BandMargin.StmtBandMargin := by
  have hre := ClosedLoopJoin.rh_iff_re_half.mp hRH
  intro T
  obtain ⟨T', hT'mem, hT'not⟩ := (Set.Icc_infinite (show max T 1 < max T 1 + 1 by linarith)).exists_notMem_finset
    ((zerosUpTo (max T 1 + 1)).image (fun z : NontrivialZeros => (z : ℂ).im))
  have hT'1 : 1 ≤ T' := le_trans (le_max_right _ _) hT'mem.1
  have hLT' : L T' ≠ 0 := by
    apply lineRe_ne_zero
    intro hz
    apply hT'not
    rw [Finset.mem_image]
    refine ⟨⟨zl T', mem_of_zero hz⟩, mem_zerosUpTo.mpr ⟨?_, ?_⟩, zl_im T'⟩
    · show 0 < (zl T').im; rw [zl_im]; linarith
    · show (zl T').im ≤ _; rw [zl_im]; exact hT'mem.2
  obtain ⟨t, hmono, h0, hlast, hsc, hnz⟩ := run_of hre hs _ T' (by linarith) hLT' rfl
  refine ⟨T', le_trans (le_max_left _ _) hT'mem.1, _, t, BandMargin.lineRe, hmono, h0, hlast.le,
    hsc, fun j => ?_, ?_⟩
  · rw [sub_self, abs_zero, abs_pos]; exact hnz j
  · unfold allCount
    rw [Finset.sum_congr rfl (fun z _ => hs z)]
    simp

/-- **The band margin is RH with every zero simple.** -/
theorem bandMargin_iff : BandMargin.StmtBandMargin ↔
    RiemannHypothesis ∧ ∀ ρ : NontrivialZeros, riemannZeta.order (ρ : ℂ) = 1 :=
  ⟨fun h => ⟨BandMargin.rh_of_bandMargin h, ChainHalfZeros.bandMargin_simple h⟩,
    fun h => bandMargin_of_rh_simple h.1 h.2⟩

/-- info: 'BandConverse.flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flip
/-- info: 'BandConverse.run_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run_of
/-- info: 'BandConverse.bandMargin_of_rh_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bandMargin_of_rh_simple
/-- info: 'BandConverse.bandMargin_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bandMargin_iff

end

end BandConverse
