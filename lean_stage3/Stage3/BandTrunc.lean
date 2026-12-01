/-
BandTrunc — the named F: the truncation of band M with its first rounding term, and the margin of one band.
Block T7 of `lean_stage3/design/table_to_proof.md`, design slug
`table_to_proof.md#t7`. 2026-12-01.

  bandLo M, bandHi M        2π·M², 2π·(M+1)²
  mainSum M t               2·Σ_{1 ≤ n ≤ M} n^(−1/2)·cos(phaseTheta t − t·log n)
  roundP M t                √(t/2π) − M
  c0 p                      cos(2π(p² − p − 1/16)) / cos(2π p)
  roundTerm M t             (−1)^(M+1)·(t/2π)^(−1/4)·c0 (roundP M t)
  zTrunc M t                mainSum M t + roundTerm M t
  bandF M t                 ‖Gammaℝ (1/2 + t i)‖ · zTrunc M t
  StmtBandMarginAt M        ∃ k, t : Fin (k+1) → ℝ strictly increasing, bandLo M < t 0, t (last) ≤ bandHi M,
                              bandF M changes sign between consecutive points,
                              |lineRe (t j) − bandF M (t j)| < |bandF M (t j)| at every point,
                              allCount (bandHi M) − allCount (bandLo M) ≤ k
  bandLo_nonneg             ⊢ 0 ≤ bandLo M
  bandLo_le_bandHi          ⊢ bandLo M ≤ bandHi M
  bandHi_eq_bandLo_succ     ⊢ bandHi M = bandLo (M + 1)
  signChanges_of_marginAt   StmtBandMarginAt M ⊢ the run's sign changes of Λ(1/2 + t i), the band's count ≤ k,
                              and k ≤ lineCount (bandHi M)

The sizes. Definitions and one composition; no bound is taken. `Λ(1/2 + t i) = ‖Gammaℝ (1/2 + t i)‖ · Z(t)` with
Hardy's `Z`, so `bandF` is the truncation of `Z` at the scale of `lineRe`. That identity is not proved here.

`StmtBandMarginAt M` is a statement; it is proved for no `M`.

What the next slice needs: the sign changes of one band counted against that band's zeros on the line (zeros with
height above `bandLo M`), so that the bands add up to `BandMargin.StmtBandMargin`; and the margin itself.

Pinned: bandHi_eq_bandLo_succ, signChanges_of_marginAt.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.BandMargin

namespace BandTrunc

open Complex LineCount Finset

noncomputable section

/-- The bottom of band `M`: `2π·M²`. -/
def bandLo (M : ℕ) : ℝ := 2 * Real.pi * (M : ℝ) ^ 2

/-- The top of band `M`: `2π·(M+1)²`. -/
def bandHi (M : ℕ) : ℝ := 2 * Real.pi * ((M : ℝ) + 1) ^ 2

/-- **The truncation of band `M`**: the main sum of `M` terms, with the tree's phase `Stage3.phaseTheta`. -/
def mainSum (M : ℕ) (t : ℝ) : ℝ :=
  2 * ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (Stage3.phaseTheta t - t * Real.log n)

/-- **The rounding**: `√(t/2π) − M`, the fractional part of `√(t/2π)` inside band `M`. -/
def roundP (M : ℕ) (t : ℝ) : ℝ := Real.sqrt (t / (2 * Real.pi)) - M

/-- The first Riemann–Siegel coefficient, as a function of the rounding. Lean's division makes it `0` where
`cos (2π p) = 0`, at `p = 1/4` and `p = 3/4`. -/
def c0 (p : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (p ^ 2 - p - 1 / 16)) / Real.cos (2 * Real.pi * p)

/-- **The first rounding term** of band `M`. -/
def roundTerm (M : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ (M + 1) * (t / (2 * Real.pi)) ^ (-(1 / 4 : ℝ)) * c0 (roundP M t)

/-- The truncation of band `M` with its first rounding term. -/
def zTrunc (M : ℕ) (t : ℝ) : ℝ := mainSum M t + roundTerm M t

/-- **The named `F`**: the truncation with its rounding term, times the size of the Gamma factor, so that it is
compared with `BandMargin.lineRe`. -/
def bandF (M : ℕ) (t : ℝ) : ℝ := ‖Gammaℝ (1 / 2 + t * I)‖ * zTrunc M t

/-- **The margin of band `M`, as a statement.** A run of `k + 1` points inside band `M` at which `bandF M` changes
sign between consecutive points and `BandMargin.lineRe` stays inside the margin `|bandF M|`, with at least as many
sign changes as the band has zeros. -/
def StmtBandMarginAt (M : ℕ) : Prop :=
  ∃ (k : ℕ) (t : Fin (k + 1) → ℝ), StrictMono t ∧ bandLo M < t 0 ∧ t (Fin.last k) ≤ bandHi M ∧
    (∀ i : Fin k, bandF M (t i.castSucc) * bandF M (t i.succ) < 0) ∧
    (∀ j : Fin (k + 1), |BandMargin.lineRe (t j) - bandF M (t j)| < |bandF M (t j)|) ∧
    allCount (bandHi M) - allCount (bandLo M) ≤ (k : ℤ)

/-- The bottom of a band is not negative. -/
theorem bandLo_nonneg (M : ℕ) : 0 ≤ bandLo M := by
  unfold bandLo
  positivity

/-- A band's bottom is at most its top. -/
theorem bandLo_le_bandHi (M : ℕ) : bandLo M ≤ bandHi M := by
  unfold bandLo bandHi
  have h : (M : ℝ) ^ 2 ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **The bands tile the heights.** The top of band `M` is the bottom of band `M + 1`. -/
theorem bandHi_eq_bandLo_succ (M : ℕ) : bandHi M = bandLo (M + 1) := by
  unfold bandLo bandHi
  push_cast
  ring

/-- **The margin of one band gives that band's sign changes of the line function**, and as many zeros on the
line up to the band's top. -/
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

/-- info: 'BandTrunc.bandHi_eq_bandLo_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bandHi_eq_bandLo_succ

/-- info: 'BandTrunc.signChanges_of_marginAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms signChanges_of_marginAt

end

end BandTrunc
