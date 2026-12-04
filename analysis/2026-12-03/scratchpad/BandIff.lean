import Stage3.BandMargin
import Stage3.ExplicitLeft
import Stage3.ClosedLoopJoin

namespace ChainHalfZeros

open Complex Kadiri LineCount

noncomputable section

/-! ## 1. The row from its half -/

/-- **The wobble is the residual's change from `√N` to `N`.** -/
theorem wobble_eq {N : ℕ} (hN : 2 ≤ N) :
    HalfSieve.wobble N = HalfSieve.resid (Nat.sqrt N) - HalfSieve.resid N := by
  have h := HalfSieve.resid_step hN
  linarith

/-! ## 2. The half step over the zeros -/

/-- The error of the tree's explicit formula at `y`, height `T` (`ExplicitLeft.explicit_formula_any`). -/
def efErr (y T : ℝ) : ℝ :=
  Glue.c1n * y * Real.log (y*T)^2 / T + Glue.c3n * Real.log y
    + ExplicitLeft.Aleft * (Real.log (T+1))^2 * y ^ (-(1:ℝ)/4)

/-- **The half step, written over the zeros.** The change of `ψ(y) − y` from `√x` to `x` is the
zeros' partial sum at `x` less the same sum at `√x`, up to the explicit formula's error at both
ends. At `x = 2^r` a zero `ρ` enters as `(2^(rρ) − 2^(rρ/2))/ρ`: its mode at row `r` less its
mode at row `r/2`. -/
theorem psi_half_step {x T : ℝ} (hx : 256 ≤ x) (hT : 2 ≤ T) :
    ‖(((Chebyshev.psi (Real.sqrt x) : ℂ) - (Real.sqrt x : ℂ))
        - ((Chebyshev.psi x : ℂ) - (x : ℂ)))
      - (Stage3.zeroPartialSum x T - Stage3.zeroPartialSum (Real.sqrt x) T)‖
      ≤ efErr x T + efErr (Real.sqrt x) T := by
  have hs : (16 : ℝ) ≤ Real.sqrt x := by
    have h256 : Real.sqrt 256 = 16 := by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [← h256]
    exact Real.sqrt_le_sqrt hx
  have hA := ExplicitLeft.explicit_formula_any (x := x) (by linarith) hT
  have hB := ExplicitLeft.explicit_formula_any (x := Real.sqrt x) hs hT
  set A : ℂ := (Chebyshev.psi x : ℂ) - (x : ℂ) + Stage3.zeroPartialSum x T with hAdef
  set B : ℂ := (Chebyshev.psi (Real.sqrt x) : ℂ) - (Real.sqrt x : ℂ)
    + Stage3.zeroPartialSum (Real.sqrt x) T with hBdef
  have e : (((Chebyshev.psi (Real.sqrt x) : ℂ) - (Real.sqrt x : ℂ))
        - ((Chebyshev.psi x : ℂ) - (x : ℂ)))
      - (Stage3.zeroPartialSum x T - Stage3.zeroPartialSum (Real.sqrt x) T) = B - A := by
    rw [hAdef, hBdef]; ring
  rw [e]
  calc ‖B - A‖ ≤ ‖B‖ + ‖A‖ := norm_sub_le B A
    _ ≤ efErr (Real.sqrt x) T + efErr x T := add_le_add hB hA
    _ = efErr x T + efErr (Real.sqrt x) T := by ring

/-! ## 3. The truncation locates the zeros: `k` sign changes are `k` distinct zeros -/

/-- **`k` strict sign changes on the line give a set of `k` zeros up to `T`.** The proof of
`LineCount.signChanges_le_line_count`, stopped at the set. -/
theorem signChanges_set {k : ℕ} {T : ℝ} (t : Fin (k + 1) → ℝ)
    (hmono : StrictMono t) (h0 : 0 < t 0) (hT : t (Fin.last k) ≤ T)
    (hs : ∀ i : Fin k, (completedRiemannZeta (1/2 + t i.castSucc * I)).re *
      (completedRiemannZeta (1/2 + t i.succ * I)).re < 0) :
    ∃ S : Finset NontrivialZeros, S ⊆ zerosUpTo T ∧ S.card = k := by
  have hex : ∀ i : Fin k, ∃ γ ∈ Set.Ioo (t i.castSucc) (t i.succ),
      riemannZeta (1/2 + γ * I) = 0 := fun i =>
    strictSignChange_zero_on_line (hmono (Fin.castSucc_lt_succ (i := i))) (hs i)
  choose γ hγ hζ using hex
  have hre : ∀ i : Fin k, ((1/2 : ℂ) + (γ i : ℂ) * I).re = 1 / 2 := fun i =>
    HardyZ.re_line (γ i)
  have him : ∀ i : Fin k, ((1/2 : ℂ) + (γ i : ℂ) * I).im = γ i := fun i => by simp
  have hmemZ : ∀ i : Fin k, ((1/2 : ℂ) + (γ i : ℂ) * I) ∈ NontrivialZeros := fun i => by
    refine ⟨?_, Set.mem_univ _, hζ i⟩
    rw [hre i]
    norm_num
  let ρ : Fin k → NontrivialZeros := fun i => ⟨(1/2 : ℂ) + (γ i : ℂ) * I, hmemZ i⟩
  have hγmono : StrictMono γ := by
    intro i j hij
    have hle : i.succ ≤ j.castSucc := by
      rw [Fin.le_iff_val_le_val]
      simp only [Fin.val_succ, Fin.val_castSucc]
      exact hij
    calc γ i < t i.succ := (hγ i).2
      _ ≤ t j.castSucc := hmono.monotone hle
      _ < γ j := (hγ j).1
  have hinj : Function.Injective ρ := by
    intro i j hij
    have := congrArg (fun z : NontrivialZeros => (z : ℂ).im) hij
    simp only [ρ, him] at this
    exact hγmono.injective this
  refine ⟨Finset.univ.image ρ, ?_, ?_⟩
  · intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨i, _, rfl⟩ := hz
    rw [mem_zerosUpTo]
    simp only [ρ, him]
    refine ⟨?_, ?_⟩
    · calc (0 : ℝ) < t 0 := h0
        _ ≤ t i.castSucc := hmono.monotone (Fin.zero_le _)
        _ < γ i := (hγ i).1
    · calc γ i ≤ t i.succ := (hγ i).2.le
        _ ≤ t (Fin.last k) := hmono.monotone (Fin.le_last _)
        _ ≤ T := hT
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-! ## 4. The band margin forces equal counts and simple zeros -/

/-- **The band margin makes the line count the whole count**, past every height. -/
theorem bandMargin_counts (h : BandMargin.StmtBandMargin) (T : ℝ) :
    ∃ T' : ℝ, T ≤ T' ∧ lineCount T' = allCount T' := by
  obtain ⟨T', hTT', k, t, F, hmono, h0, hlast, hF, hm, hcount⟩ := h T
  have hs : ∀ i : Fin k, (completedRiemannZeta (1/2 + t i.castSucc * I)).re *
      (completedRiemannZeta (1/2 + t i.succ * I)).re < 0 := fun i =>
    BandMargin.signChange_of_margin (hF i) (hm i.castSucc) (hm i.succ)
  have hk : (k : ℤ) ≤ lineCount T' := signChanges_le_line_count t hmono h0 hlast hs
  have hle := lineCount_le_allCount T'
  exact ⟨T', hTT', by omega⟩

/-- **The band margin makes every zero above the axis simple.** `k` sign changes give `k` distinct
zeros up to `T'`; the whole count, each zero weighted by its order, is at most `k`; so the excess
`order − 1` sums to zero over the zeros up to `T'`, and each order is one. -/
theorem bandMargin_simple_pos (h : BandMargin.StmtBandMargin) (ρ : NontrivialZeros)
    (hpos : 0 < (ρ : ℂ).im) : riemannZeta.order (ρ : ℂ) = 1 := by
  obtain ⟨T', hTT', k, t, F, hmono, h0, hlast, hF, hm, hcount⟩ := h (ρ : ℂ).im
  have hs : ∀ i : Fin k, (completedRiemannZeta (1/2 + t i.castSucc * I)).re *
      (completedRiemannZeta (1/2 + t i.succ * I)).re < 0 := fun i =>
    BandMargin.signChange_of_margin (hF i) (hm i.castSucc) (hm i.succ)
  obtain ⟨S, hS, hcard⟩ := signChanges_set t hmono h0 hlast hs
  have hρmem : ρ ∈ zerosUpTo T' := mem_zerosUpTo.mpr ⟨hpos, hTT'⟩
  have h1 : ∀ z : NontrivialZeros, 1 ≤ riemannZeta.order (z : ℂ) := fun z =>
    riemannZeta_one_le_order_nontrivialZero z
  have hsplit : allCount T'
      = ((zerosUpTo T').card : ℤ) + ∑ z ∈ zerosUpTo T', (riemannZeta.order (z : ℂ) - 1) := by
    unfold allCount
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hcardle : (k : ℤ) ≤ ((zerosUpTo T').card : ℤ) := by
    rw [← hcard]; exact_mod_cast Finset.card_le_card hS
  have hsingle : riemannZeta.order (ρ : ℂ) - 1
      ≤ ∑ z ∈ zerosUpTo T', (riemannZeta.order (z : ℂ) - 1) :=
    Finset.single_le_sum (f := fun z : NontrivialZeros => riemannZeta.order (z : ℂ) - 1)
      (fun z _ => by have := h1 z; omega) hρmem
  have := h1 ρ
  omega

/-- **The band margin makes every nontrivial zero simple.** Below the axis by the conjugate. -/
theorem bandMargin_simple (h : BandMargin.StmtBandMargin) (ρ : NontrivialZeros) :
    riemannZeta.order (ρ : ℂ) = 1 := by
  rcases lt_or_gt_of_ne (CountModes.im_ne_zero ρ) with hneg | hpos
  · let ρc : NontrivialZeros := ⟨(starRingEnd ℂ) (ρ : ℂ), LineCount.conj_mem ρ⟩
    have hc : 0 < (ρc : ℂ).im := by
      show 0 < ((starRingEnd ℂ) (ρ : ℂ)).im
      rw [Complex.conj_im]; linarith
    have h1 := bandMargin_simple_pos h ρc hc
    have hne : (ρ : ℂ) ≠ 1 := by
      intro he
      have := ρ.2.1.2
      rw [he] at this
      simp at this
    rw [← riemannZeta_order_conj hne]
    exact h1
  · exact bandMargin_simple_pos h ρ hpos

/-! ## 5. The chain, joined -/

/-- **The chain.** The band margin gives the Riemann hypothesis, every zero simple, and the open
line of the table route, `WobbleSqrt`. -/
theorem chain (h : BandMargin.StmtBandMargin) :
    RiemannHypothesis ∧ (∀ ρ : NontrivialZeros, riemannZeta.order (ρ : ℂ) = 1)
      ∧ HalfSieve.WobbleSqrt :=
  ⟨BandMargin.rh_of_bandMargin h, bandMargin_simple h, BandMargin.wobbleSqrt_of_bandMargin h⟩


end

end ChainHalfZeros

/-!
BandConverse — RH with every zero simple gives the band margin.

With `F = lineRe` the margin is `lineRe ≠ 0` at the run's points. A simple zero on the line flips the
sign of `lineRe` (`flip`). Between zeros the sign holds. So the points just past each zero, read in
order, form a run of sign changes as long as the zero count (`run_of`). With
`ChainHalfZeros.chain` this makes `StmtBandMargin ↔ RH ∧ every zero simple`.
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


end

end BandConverse

open Kadiri in
theorem bandMargin_iff : BandMargin.StmtBandMargin ↔
    RiemannHypothesis ∧ ∀ ρ : NontrivialZeros, riemannZeta.order (ρ : ℂ) = 1 :=
  ⟨fun h => ⟨BandMargin.rh_of_bandMargin h, ChainHalfZeros.bandMargin_simple h⟩,
    fun h => BandConverse.bandMargin_of_rh_simple h.1 h.2⟩

#print axioms bandMargin_iff
