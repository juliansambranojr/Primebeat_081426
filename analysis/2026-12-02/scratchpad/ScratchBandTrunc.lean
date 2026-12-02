import Stage3.BandMargin

namespace BandTrunc

open Complex LineCount Finset

noncomputable section

def bandLo (M : ℕ) : ℝ := 2 * Real.pi * (M : ℝ) ^ 2

def bandHi (M : ℕ) : ℝ := 2 * Real.pi * ((M : ℝ) + 1) ^ 2

def mainSum (M : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta t - t * Real.log n)

def roundP (M : ℕ) (t : ℝ) : ℝ := Real.sqrt (t / (2 * Real.pi)) - M

def c0 (p : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16)) / Real.cos (2 * Real.pi * p)

def roundTerm (M : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (M + 1) * (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) * c0 (roundP M t)

def zTrunc (M : ℕ) (t : ℝ) : ℝ := mainSum M t + roundTerm M t

def bandF (M : ℕ) (t : ℝ) : ℝ := ‖Gammaℝ (1 / 2 + t * I)‖ * zTrunc M t

def StmtBandMarginAt (M : ℕ) : Prop :=
  ∃ (k : ℕ) (t : Fin (k + 1) → ℝ), StrictMono t ∧ bandLo M < t 0 ∧ t (Fin.last k) ≤ bandHi M ∧
    (∀ i : Fin k, bandF M (t i.castSucc) * bandF M (t i.succ) < 0) ∧
    (∀ j : Fin (k + 1), |BandMargin.lineRe (t j) - bandF M (t j)| < |bandF M (t j)|) ∧
    allCount (bandHi M) - allCount (bandLo M) ≤ (k : ℤ)

theorem bandLo_nonneg (M : ℕ) : 0 ≤ bandLo M := by
  unfold bandLo
  positivity

theorem bandLo_le_bandHi (M : ℕ) : bandLo M ≤ bandHi M := by
  unfold bandLo bandHi
  have h : (M : ℝ) ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem bandHi_eq_bandLo_succ (M : ℕ) : bandHi M = bandLo (M + 1) := by
  unfold bandLo bandHi
  push_cast
  ring

theorem signChanges_of_marginAt {M : ℕ} (h : StmtBandMarginAt M) :
    ∃ (k : ℕ) (t : Fin (k + 1) → ℝ), StrictMono t ∧ bandLo M < t 0 ∧ t (Fin.last k) ≤ bandHi M ∧
      (∀ i : Fin k, (completedRiemannZeta (1 / 2 + t i.castSucc * I)).re *
        (completedRiemannZeta (1 / 2 + t i.succ * I)).re < 0) ∧
      allCount (bandHi M) - allCount (bandLo M) ≤ (k : ℤ) ∧ (k : ℤ) ≤ lineCount (bandHi M) := by
  obtain ⟨k, t, hmono, h0, hlast, hF, hm, hcount⟩ := h
  have hs : ∀ i : Fin k, (completedRiemannZeta (1 / 2 + t i.castSucc * I)).re *
      (completedRiemannZeta (1 / 2 + t i.succ * I)).re < 0 := fun i =>
    BandMargin.signChange_of_margin (hF i) (hm i.castSucc) (hm i.succ)
  exact ⟨k, t, hmono, h0, hlast, hs, hcount,
    signChanges_le_line_count t hmono (lt_of_le_of_lt (bandLo_nonneg M) h0) hlast hs⟩

end

end BandTrunc

#print axioms BandTrunc.signChanges_of_marginAt
