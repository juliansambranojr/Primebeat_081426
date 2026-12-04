/-
ChainHalfZeros — the band margin gives RH, simple zeros and WobbleSqrt. Block T23 of
`lean_stage3/design/table_to_proof.md`, design slug `table_to_proof.md#t23`. 2026-12-03.

  wobble_eq          2 ≤ N ⊢ wobble N = resid (Nat.sqrt N) − resid N
  psi_half_step      256 ≤ x, 2 ≤ T ⊢ ψ change √x → x = zero sum at x − at √x, within efErr x T + efErr √x T
  signChanges_set    k strict sign changes up to T ⊢ k zeros in zerosUpTo T
  bandMargin_counts  StmtBandMargin ⊢ ∀ T, ∃ T' ≥ T, lineCount T' = allCount T'
  bandMargin_simple  StmtBandMargin ⊢ every nontrivial zero has order 1
  chain              StmtBandMargin ⊢ RiemannHypothesis ∧ every zero simple ∧ WobbleSqrt

Moved from `analysis/2026-12-03/scratchpad/` into the tree.

Pinned: wobble_eq, psi_half_step, signChanges_set, bandMargin_counts, bandMargin_simple, chain.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.BandMargin
import Stage3.ExplicitLeft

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

/-- info: 'ChainHalfZeros.wobble_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wobble_eq
/-- info: 'ChainHalfZeros.psi_half_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms psi_half_step
/-- info: 'ChainHalfZeros.signChanges_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms signChanges_set
/-- info: 'ChainHalfZeros.bandMargin_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bandMargin_counts
/-- info: 'ChainHalfZeros.bandMargin_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bandMargin_simple
/-- info: 'ChainHalfZeros.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chain

end

end ChainHalfZeros
