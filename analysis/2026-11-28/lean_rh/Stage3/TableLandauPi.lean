/-
TableLandauPi — the π-form Landau criterion as a statement, and RH from it.
Block B7.2.1 of `lean_stage3/design/table_side.md`, design slug
`table_side.md#b721`. 2026-11-28.

  StmtLandauPi              ∀ θ, 1/2 ≤ θ → θ < 1 → TableLower.StmtPiLower θ →
                              ∀ s, θ < s.re → s ≠ 1 → ζ(s) ≠ 0
  zeroFree_half_of_piLower  hL : StmtLandauPi,
                            hP : ∀ θ, 1/2 < θ → θ < 1 → TableLower.StmtPiLower θ
                              ⊢ ∀ s, 1/2 < s.re → ζ(s) ≠ 0
  rh_of_piLower             hL : StmtLandauPi,
                            hP : ∀ θ, 1/2 < θ → θ < 1 → TableLower.StmtPiLower θ
                              ⊢ RiemannHypothesis
  rh_of_rowsLower           hL : StmtLandauPi,
                            hR : ∀ θ, 1/2 < θ → θ < 1 → TableLower.StmtRowsLower θ
                              ⊢ RiemannHypothesis

The regime is Q1 `1/2 < θ` and Q2 `θ < 1`. There are no sizes: this is a reduction.
For `s` with `1 ≤ s.re` Mathlib's `riemannZeta_ne_zero_of_one_le_re` answers. Else
θ := (1/2 + s.re)/2 sits in `1/2 < θ < s.re < 1`, and `s ≠ 1` from `s.re < 1`; the
criterion at θ answers. RH is `LandauWindow.rh_of_zeroFree_half`. The rows form goes
through `TableLower.piLower_of_rowsLower` at each θ, its `1/2 ≤ θ` from Q1.

`StmtLandauPi` is a named leaf: nothing here proves it.

What the next slice needs: B7.2.2, the Mellin form of the table, toward a proof of
`StmtLandauPi`.

Pinned: zeroFree_half_of_piLower, rh_of_piLower, rh_of_rowsLower.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.TableLower
import Stage3.LandauWindow

namespace TableLandauPi

noncomputable section

/-- **The π-form Landau criterion, as a statement.** A lower bound `π(⌊x⌋) − Li x ≥ −C·x^θ`
at one `θ` in `[1/2, 1)` leaves `ζ` without zeros of real part above `θ`, away from `1`. -/
def StmtLandauPi : Prop :=
  ∀ θ : ℝ, 1 / 2 ≤ θ → θ < 1 → TableLower.StmtPiLower θ →
    ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0

/-- The criterion and π from below at every `θ` above `1/2` give a zero-free half-plane. -/
theorem zeroFree_half_of_piLower (hL : StmtLandauPi)
    (hP : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → TableLower.StmtPiLower θ) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  intro s hs
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  · have h1' : s.re < 1 := lt_of_not_ge h1
    set θ : ℝ := (1 / 2 + s.re) / 2 with hθ
    have hθ1 : 1 / 2 < θ := by rw [hθ]; linarith
    have hθ2 : θ < s.re := by rw [hθ]; linarith
    have hθ3 : θ < 1 := by linarith
    have hs1 : s ≠ 1 := fun h => by rw [h] at h1'; simp at h1'
    exact hL θ (le_of_lt hθ1) hθ3 (hP θ hθ1 hθ3) s hθ2 hs1

/-- **π from below gives the Riemann hypothesis**, given the criterion. -/
theorem rh_of_piLower (hL : StmtLandauPi)
    (hP : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → TableLower.StmtPiLower θ) :
    RiemannHypothesis :=
  LandauWindow.rh_of_zeroFree_half (zeroFree_half_of_piLower hL hP)

/-- **The table's rows from below give the Riemann hypothesis**, given the criterion. -/
theorem rh_of_rowsLower (hL : StmtLandauPi)
    (hR : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → TableLower.StmtRowsLower θ) :
    RiemannHypothesis :=
  rh_of_piLower hL fun θ hθ1 hθ2 =>
    TableLower.piLower_of_rowsLower (le_of_lt hθ1) hθ2 (hR θ hθ1 hθ2)

/-- info: 'TableLandauPi.zeroFree_half_of_piLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zeroFree_half_of_piLower

/-- info: 'TableLandauPi.rh_of_piLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rh_of_piLower

/-- info: 'TableLandauPi.rh_of_rowsLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rh_of_rowsLower

end

end TableLandauPi
