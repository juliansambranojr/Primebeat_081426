/-
BandAssembly — the margin band by band, and the Riemann–Siegel bound with a run per band. Block T24 of
`lean_stage3/design/table_to_proof.md`, design slug `table_to_proof.md#t24`. 2026-12-03.

  band_good        StmtBandMarginAt M ⊢ every zero of band M's slab is on the line and simple
  all_good         ∀ M, StmtBandMarginAt M ⊢ every nontrivial zero is on the line and simple
  rh_of_bands      ∀ M, StmtBandMarginAt M ⊢ RiemannHypothesis
  chain_bands      ∀ M, StmtBandMarginAt M ⊢ RiemannHypothesis ∧ every zero simple ∧ WobbleSqrt
  marginAt_of_run  StmtRSBound E, StmtBandRun E M ⊢ StmtBandMarginAt M
  chain_floor      StmtRSBound E, ∀ M, StmtBandRun E M ⊢ RiemannHypothesis ∧ every zero simple ∧ WobbleSqrt

Moved from `analysis/2026-12-03/scratchpad/` into the tree.

Pinned: marginAt_of_run, chain_floor, band_good, all_good, rh_of_bands, chain_bands.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.BandTrunc
import Stage3.BandMargin

/-!
BandAssembly — the band margin, one band at a time, closes the chain.

`BandTrunc.StmtBandMarginAt M` is the margin of band `M` alone (T7): a run of points inside
`(bandLo M, bandHi M]` where the named truncation changes sign, the line function stays inside its
margin, and the run has at least as many sign changes as the band has zeros (with multiplicity).
Here: the margin at every band gives every nontrivial zero on the line and simple, the Riemann
hypothesis, and `WobbleSqrt`. Nothing joins runs across bands; each band settles its own zeros.

  mem_slab        the zeros of a band are those with `bandLo < Im ρ ≤ bandHi`
  allCount_sub    the count of a band is the sum of orders over its zeros
  band_set        the margin of a band gives `k` distinct zeros on the line in the band, `k ≥` its count
  band_good       the margin of a band makes each zero of the band on the line and simple
  exists_band     every height above zero lies in a band
  all_good        the margin at every band makes every nontrivial zero on the line and simple
  rh_of_bands     the margin at every band gives the Riemann hypothesis
  chain_bands     the margin at every band gives RH, simple zeros, and `WobbleSqrt`
-/

namespace BandAssembly

open Complex Kadiri LineCount BandTrunc
open scoped Classical

noncomputable section

/-- The zeros of the band from `a` to `b`. -/
abbrev slab (a b : ℝ) : Finset NontrivialZeros := zerosUpTo b \ zerosUpTo a

theorem mem_slab {a b : ℝ} (ha : 0 ≤ a) {ρ : NontrivialZeros} :
    ρ ∈ slab a b ↔ a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ b := by
  simp only [slab, Finset.mem_sdiff, mem_zerosUpTo]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    by_contra h
    push Not at h
    exact h3 ⟨by assumption, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨lt_of_le_of_lt ha h1, h2⟩, fun h => absurd h.2 (not_le.mpr h1)⟩

theorem zerosUpTo_mono {a b : ℝ} (h : a ≤ b) : zerosUpTo a ⊆ zerosUpTo b := by
  intro ρ hρ
  rw [mem_zerosUpTo] at hρ ⊢
  exact ⟨hρ.1, hρ.2.trans h⟩

/-- **The count of a band is the sum of orders over its zeros.** -/
theorem allCount_sub {a b : ℝ} (h : a ≤ b) :
    allCount b - allCount a = ∑ ρ ∈ slab a b, riemannZeta.order (ρ : ℂ) := by
  have e := Finset.sum_sdiff (f := fun ρ : NontrivialZeros => riemannZeta.order (ρ : ℂ))
    (zerosUpTo_mono h)
  unfold allCount slab
  linarith

/-- **The margin of a band gives `k` distinct zeros on the line in the band**, with `k` at least the
band's count. -/
theorem band_set {M : ℕ} (h : StmtBandMarginAt M) :
    ∃ S : Finset NontrivialZeros, S ⊆ slab (bandLo M) (bandHi M) ∧
      (∀ z ∈ S, (z : ℂ).re = 1 / 2) ∧
      allCount (bandHi M) - allCount (bandLo M) ≤ (S.card : ℤ) := by
  obtain ⟨k, t, hmono, h0, hlast, hF, hm, hcount⟩ := h
  have hs : ∀ i : Fin k, (completedRiemannZeta (1/2 + t i.castSucc * I)).re *
      (completedRiemannZeta (1/2 + t i.succ * I)).re < 0 := fun i =>
    BandMargin.signChange_of_margin (hF i) (hm i.castSucc) (hm i.succ)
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
  refine ⟨Finset.univ.image ρ, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [mem_slab (bandLo_nonneg M)]
    simp only [ρ, him]
    refine ⟨?_, ?_⟩
    · calc bandLo M < t 0 := h0
        _ ≤ t i.castSucc := hmono.monotone (Fin.zero_le _)
        _ < γ i := (hγ i).1
    · calc γ i ≤ t i.succ := (hγ i).2.le
        _ ≤ t (Fin.last k) := hmono.monotone (Fin.le_last _)
        _ ≤ bandHi M := hlast
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hre i
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact hcount

/-- **The margin of a band makes each zero of the band on the line and simple.** The band's count,
each zero weighted by its order, is at most the number `k` of distinct zeros the run finds on the
line; an off-line zero or a zero of order two would push the count past `k`. -/
theorem band_good {M : ℕ} (h : StmtBandMarginAt M) {ρ : NontrivialZeros}
    (hρ : ρ ∈ slab (bandLo M) (bandHi M)) :
    (ρ : ℂ).re = 1 / 2 ∧ riemannZeta.order (ρ : ℂ) = 1 := by
  obtain ⟨S, hS, hline, hcount⟩ := band_set h
  rw [allCount_sub (bandLo_le_bandHi M)] at hcount
  set D := slab (bandLo M) (bandHi M) with hD
  have h1 : ∀ z : NontrivialZeros, 1 ≤ riemannZeta.order (z : ℂ) := fun z =>
    riemannZeta_one_le_order_nontrivialZero z
  have hsplit : ∑ z ∈ D, riemannZeta.order (z : ℂ)
      = (D.card : ℤ) + ∑ z ∈ D, (riemannZeta.order (z : ℂ) - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hnn : 0 ≤ ∑ z ∈ D, (riemannZeta.order (z : ℂ) - 1) :=
    Finset.sum_nonneg (fun z _ => by have := h1 z; omega)
  have hsingle : riemannZeta.order (ρ : ℂ) - 1 ≤ ∑ z ∈ D, (riemannZeta.order (z : ℂ) - 1) :=
    Finset.single_le_sum (f := fun z : NontrivialZeros => riemannZeta.order (z : ℂ) - 1)
      (fun z _ => by have := h1 z; omega) hρ
  have hSD : (S.card : ℤ) ≤ D.card := by exact_mod_cast Finset.card_le_card hS
  refine ⟨?_, ?_⟩
  · by_contra hre
    have hnot : ρ ∉ S := fun hm => hre (hline ρ hm)
    have hsub : insert ρ S ⊆ D := Finset.insert_subset hρ hS
    have hc : ((insert ρ S).card : ℤ) ≤ D.card := by exact_mod_cast Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hc
    push_cast at hc
    omega
  · have := h1 ρ
    omega

/-- **Every height above zero lies in a band.** -/
theorem exists_band {x : ℝ} (hx : 0 < x) : ∃ M : ℕ, bandLo M < x ∧ x ≤ bandHi M := by
  have hex : ∃ M : ℕ, x ≤ bandHi M := by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    refine ⟨n, le_of_lt (lt_of_lt_of_le hn ?_)⟩
    unfold bandHi
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg ((n : ℝ) + 1), mul_le_mul_of_nonneg_right hpi (sq_nonneg ((n : ℝ) + 1))]
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    unfold bandLo
    simpa using hx
  · have hlt := Nat.find_min hex (Nat.sub_lt hpos one_pos)
    push Not at hlt
    have e : bandHi (Nat.find hex - 1) = bandLo (Nat.find hex) := by
      rw [bandHi_eq_bandLo_succ, Nat.sub_add_cancel hpos]
    rw [← e]
    exact hlt

/-- **The margin at every band makes every nontrivial zero on the line and simple.** -/
theorem all_good (h : ∀ M, StmtBandMarginAt M) (ρ : NontrivialZeros) :
    (ρ : ℂ).re = 1 / 2 ∧ riemannZeta.order (ρ : ℂ) = 1 := by
  have pos : ∀ ρ : NontrivialZeros, 0 < (ρ : ℂ).im →
      (ρ : ℂ).re = 1 / 2 ∧ riemannZeta.order (ρ : ℂ) = 1 := by
    intro ρ hpos
    obtain ⟨M, hlo, hhi⟩ := exists_band hpos
    exact band_good (h M) ((mem_slab (bandLo_nonneg M)).mpr ⟨hlo, hhi⟩)
  rcases lt_or_gt_of_ne (CountModes.im_ne_zero ρ) with hneg | hpos
  · let ρc : NontrivialZeros := ⟨(starRingEnd ℂ) (ρ : ℂ), LineCount.conj_mem ρ⟩
    have hc : 0 < (ρc : ℂ).im := by
      show 0 < ((starRingEnd ℂ) (ρ : ℂ)).im
      rw [Complex.conj_im]
      linarith
    obtain ⟨hre, hord⟩ := pos ρc hc
    have hne : (ρ : ℂ) ≠ 1 := by
      intro he
      have := ρ.2.1.2
      rw [he] at this
      simp at this
    refine ⟨?_, ?_⟩
    · have h' : ((starRingEnd ℂ) (ρ : ℂ)).re = 1 / 2 := hre
      rwa [Complex.conj_re] at h'
    · rw [← riemannZeta_order_conj hne]
      exact hord
  · exact pos ρ hpos

/-- **The margin at every band gives the Riemann hypothesis.** -/
theorem rh_of_bands (h : ∀ M, StmtBandMarginAt M) : RiemannHypothesis := by
  rw [rh_iff_line_count]
  intro T
  unfold lineCount allCount
  rw [Finset.filter_true_of_mem (fun ρ _ => (all_good h ρ).1)]

/-- **The chain, band by band.** The margin at every band gives the Riemann hypothesis, every
nontrivial zero simple, and the open line of the table route, `WobbleSqrt`. -/
theorem chain_bands (h : ∀ M, StmtBandMarginAt M) :
    RiemannHypothesis ∧ (∀ ρ : NontrivialZeros, riemannZeta.order (ρ : ℂ) = 1)
      ∧ HalfSieve.WobbleSqrt :=
  ⟨rh_of_bands h, fun ρ => (all_good h ρ).2,
    HalfSieve.spiralLink_iff_wobble.mp (SpiralLink.rh_iff_spiralLink.mp (rh_of_bands h))⟩


/-! ## The floor, stated exactly, and what it closes -/

/-- **The Riemann–Siegel bound** after the first correction term, with an explicit `E`, in every band. -/
def StmtRSBound (E : ℝ → ℝ) : Prop :=
  ∀ (M : ℕ) (t : ℝ), bandLo M < t → t ≤ bandHi M → |BandMargin.lineRe t - bandF M t| ≤ E t

/-- **The run of band `M` on the truncation alone**: sign changes of `bandF M` at the points, the floor
`E < |bandF M|` at every point, and at least as many changes as the band has zeros. -/
def StmtBandRun (E : ℝ → ℝ) (M : ℕ) : Prop :=
  ∃ (k : ℕ) (t : Fin (k + 1) → ℝ), StrictMono t ∧ bandLo M < t 0 ∧ t (Fin.last k) ≤ bandHi M ∧
    (∀ i : Fin k, bandF M (t i.castSucc) * bandF M (t i.succ) < 0) ∧
    (∀ j : Fin (k + 1), E (t j) < |bandF M (t j)|) ∧
    allCount (bandHi M) - allCount (bandLo M) ≤ (k : ℤ)

/-- **The floor above the Riemann–Siegel bound is the band's margin.** -/
theorem marginAt_of_run {E : ℝ → ℝ} (hRS : StmtRSBound E) {M : ℕ} (h : StmtBandRun E M) :
    StmtBandMarginAt M := by
  obtain ⟨k, t, hmono, h0, hlast, hF, hfloor, hcount⟩ := h
  refine ⟨k, t, hmono, h0, hlast, hF, fun j => ?_, hcount⟩
  have hlo : bandLo M < t j := lt_of_lt_of_le h0 (hmono.monotone (Fin.zero_le _))
  have hhi : t j ≤ bandHi M := le_trans (hmono.monotone (Fin.le_last _)) hlast
  exact lt_of_le_of_lt (hRS M (t j) hlo hhi) (hfloor j)

/-- **The chain from the floor.** The Riemann–Siegel bound and the run of every band give the Riemann
hypothesis, every nontrivial zero simple, and `WobbleSqrt`. -/
theorem chain_floor {E : ℝ → ℝ} (hRS : StmtRSBound E) (h : ∀ M, StmtBandRun E M) :
    RiemannHypothesis ∧ (∀ ρ : NontrivialZeros, riemannZeta.order (ρ : ℂ) = 1)
      ∧ HalfSieve.WobbleSqrt :=
  chain_bands (fun M => marginAt_of_run hRS (h M))

/-- info: 'BandAssembly.marginAt_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms marginAt_of_run
/-- info: 'BandAssembly.chain_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chain_floor

/-- info: 'BandAssembly.band_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms band_good
/-- info: 'BandAssembly.all_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_good
/-- info: 'BandAssembly.rh_of_bands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rh_of_bands
/-- info: 'BandAssembly.chain_bands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chain_bands

end

end BandAssembly
