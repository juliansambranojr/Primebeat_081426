/-
BandMargin — an approximant that keeps its margin at its sign changes gives the Riemann hypothesis.
Block T6 of `lean_stage3/design/table_to_proof.md`, design slug
`table_to_proof.md#t6`. 2026-12-01.

  lineRe t                  Re Λ(1/2 + t i)
  StmtBandMargin            ∀ T, ∃ T' ≥ T, ∃ k, t : Fin (k+1) → ℝ, F : ℝ → ℝ: t strictly increasing, 0 < t 0,
                              t (last) ≤ T', F changes sign between consecutive points,
                              |lineRe (t j) − F (t j)| < |F (t j)| at every point, allCount T' ≤ k
  sign_of_margin            |x − F| < |F| ⊢ 0 < x · F
  signChange_of_margin      Fa · Fb < 0, |a − Fa| < |Fa|, |b − Fb| < |Fb| ⊢ a · b < 0
  rh_of_bandMargin          StmtBandMargin ⊢ RiemannHypothesis
  wobbleSqrt_of_bandMargin  StmtBandMargin ⊢ HalfSieve.WobbleSqrt
  cellsSqrt_of_bandMargin   StmtBandMargin ⊢ ∃ C r₀, CellResidual.CellsSqrt C r₀

The sizes. No bound is taken; nothing is lost. Inside the margin the line function has the approximant's sign, so
each sign change of `F` is a sign change of the line function and gives a zero on the line
(`LineCount.signChanges_le_line_count`). With `allCount T' ≤ k` the zeros on the line up to `T'` are all of them,
and `Turing.defect_mono` carries that down to every `T ≤ T'`.

`F` is any function. The candidate it was written for is the truncation of band `M` with its first rounding term;
that function, its remainder and the count are not in this module, and `StmtBandMargin` is a hypothesis here.

What the next slice needs: `StmtBandMargin` itself, band by band.

Pinned: signChange_of_margin, rh_of_bandMargin, wobbleSqrt_of_bandMargin, cellsSqrt_of_bandMargin.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.TuringCert
import Stage3.Defect
import Stage3.HalfSieve
import Stage3.CellResidual

namespace BandMargin

open Complex LineCount

noncomputable section

/-- **The line function.** The real part of `Λ(1/2 + t i)`, the function whose sign changes the tree counts
(`LineCount.signChanges_le_line_count`). -/
def lineRe (t : ℝ) : ℝ := (completedRiemannZeta (1/2 + t * I)).re

/-- **The band margin, as a statement.** Past every height there is a height `T'`, a run of `k + 1` points up to
`T'` and a function `F` such that `F` changes sign between consecutive points, the line function differs from `F`
by less than `|F|` at every point, and the zeros up to `T'` number at most `k`. -/
def StmtBandMargin : Prop :=
  ∀ T : ℝ, ∃ T' : ℝ, T ≤ T' ∧ ∃ (k : ℕ) (t : Fin (k + 1) → ℝ) (F : ℝ → ℝ),
    StrictMono t ∧ 0 < t 0 ∧ t (Fin.last k) ≤ T' ∧
    (∀ i : Fin k, F (t i.castSucc) * F (t i.succ) < 0) ∧
    (∀ j : Fin (k + 1), |lineRe (t j) - F (t j)| < |F (t j)|) ∧
    allCount T' ≤ (k : ℤ)

/-- **Inside the margin the sign is the approximant's.** -/
theorem sign_of_margin {x F : ℝ} (h : |x - F| < |F|) : 0 < x * F := by
  have h2 := sq_lt_sq.mpr h
  nlinarith [sq_nonneg x]

/-- **A sign change of the approximant, inside the margin at both ends, is a sign change.** -/
theorem signChange_of_margin {a b Fa Fb : ℝ} (hF : Fa * Fb < 0)
    (ha : |a - Fa| < |Fa|) (hb : |b - Fb| < |Fb|) : a * b < 0 := by
  have hp : 0 < (a * Fa) * (b * Fb) := mul_pos (sign_of_margin ha) (sign_of_margin hb)
  by_contra hcon
  have hab : 0 ≤ a * b := not_lt.mp hcon
  have hle : (a * b) * (Fa * Fb) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hab hF.le
  have e : (a * Fa) * (b * Fb) = (a * b) * (Fa * Fb) := by ring
  linarith

/-- **The band margin gives the Riemann hypothesis.** -/
theorem rh_of_bandMargin (h : StmtBandMargin) : RiemannHypothesis := by
  rw [Defect.rh_iff_defect_zero]
  intro T
  obtain ⟨T', hTT', k, t, F, hmono, h0, hlast, hF, hm, hcount⟩ := h T
  have hs : ∀ i : Fin k, (completedRiemannZeta (1/2 + t i.castSucc * I)).re *
      (completedRiemannZeta (1/2 + t i.succ * I)).re < 0 := fun i =>
    signChange_of_margin (hF i) (hm i.castSucc) (hm i.succ)
  have hk : (k : ℤ) ≤ lineCount T' := signChanges_le_line_count t hmono h0 hlast hs
  have hle := lineCount_le_allCount T'
  have hd' : Defect.defect T' = 0 := by
    unfold Defect.defect
    omega
  have hmn := Turing.defect_mono hTT'
  have hnn := Defect.defect_nonneg T
  omega

/-- **The band margin gives `WobbleSqrt`**, the open line of `table_to_proof.md`. -/
theorem wobbleSqrt_of_bandMargin (h : StmtBandMargin) : HalfSieve.WobbleSqrt :=
  HalfSieve.spiralLink_iff_wobble.mp (SpiralLink.rh_iff_spiralLink.mp (rh_of_bandMargin h))

/-- **The band margin gives the table's cells at square-root size**, the statement `T0` of
`table_to_proof.md` (`CellResidual.RH_iff_cells`). -/
theorem cellsSqrt_of_bandMargin (h : StmtBandMargin) :
    ∃ (C : ℝ) (r₀ : ℤ), CellResidual.CellsSqrt C r₀ :=
  CellResidual.cells_of_RH (rh_of_bandMargin h)

/-- info: 'BandMargin.signChange_of_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms signChange_of_margin

/-- info: 'BandMargin.rh_of_bandMargin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rh_of_bandMargin

/-- info: 'BandMargin.wobbleSqrt_of_bandMargin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wobbleSqrt_of_bandMargin


/-- info: 'BandMargin.cellsSqrt_of_bandMargin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cellsSqrt_of_bandMargin

end

end BandMargin
