import Stage3.TuringCert
import Stage3.Defect
import Stage3.HalfSieve

namespace BandMargin

open Complex LineCount

noncomputable section

def lineRe (t : ℝ) : ℝ := (completedRiemannZeta (1/2 + t * I)).re

def StmtBandMargin : Prop :=
  ∀ T : ℝ, ∃ T' : ℝ, T ≤ T' ∧ ∃ (k : ℕ) (t : Fin (k + 1) → ℝ) (F : ℝ → ℝ),
    StrictMono t ∧ 0 < t 0 ∧ t (Fin.last k) ≤ T' ∧
    (∀ i : Fin k, F (t i.castSucc) * F (t i.succ) < 0) ∧
    (∀ j : Fin (k + 1), |lineRe (t j) - F (t j)| < |F (t j)|) ∧
    allCount T' ≤ (k : ℤ)

theorem sign_of_margin {x F : ℝ} (h : |x - F| < |F|) : 0 < x * F := by
  have h2 := sq_lt_sq.mpr h
  nlinarith [sq_nonneg x]

theorem signChange_of_margin {a b Fa Fb : ℝ} (hF : Fa * Fb < 0)
    (ha : |a - Fa| < |Fa|) (hb : |b - Fb| < |Fb|) : a * b < 0 := by
  have hp : 0 < (a * Fa) * (b * Fb) := mul_pos (sign_of_margin ha) (sign_of_margin hb)
  by_contra hcon
  have hab : 0 ≤ a * b := not_lt.mp hcon
  have hle : (a * b) * (Fa * Fb) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hab hF.le
  have e : (a * Fa) * (b * Fb) = (a * b) * (Fa * Fb) := by ring
  linarith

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

theorem wobbleSqrt_of_bandMargin (h : StmtBandMargin) : HalfSieve.WobbleSqrt :=
  HalfSieve.spiralLink_iff_wobble.mp (SpiralLink.rh_iff_spiralLink.mp (rh_of_bandMargin h))

end

end BandMargin

#print axioms BandMargin.rh_of_bandMargin
#print axioms BandMargin.wobbleSqrt_of_bandMargin
