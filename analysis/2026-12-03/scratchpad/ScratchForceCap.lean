import Stage3.SpiralLink
import Stage3.RowsHalfPlane
import Stage3.TableLandauClose

namespace ForceCap

open Kadiri Stage3

/-- **The cap on the restoring force at `θ`.** At base `b`, every nontrivial zero has restoring force at most
`(2θ − 1)·log b`. -/
def StmtForceCap (b θ : ℝ) : Prop :=
  ∀ ρ : NontrivialZeros, StencilWeil.restoringForce b (ρ : ℂ) ≤ (2 * θ - 1) * Real.log b

/-- The cap is a cap on the distance from the line. -/
theorem cap_iff_dist {b θ : ℝ} (hb : 1 < b) :
    StmtForceCap b θ ↔ ∀ ρ : NontrivialZeros, |(ρ : ℂ).re - 1 / 2| ≤ θ - 1 / 2 := by
  have hlb : 0 < Real.log b := Real.log_pos hb
  unfold StmtForceCap
  refine forall_congr' fun ρ => ?_
  rw [StencilWeil.restoringForce_eq hb]
  constructor
  · intro h
    have := le_of_mul_le_mul_right h hlb
    linarith
  · intro h
    exact mul_le_mul_of_nonneg_right (by linarith) hlb.le

/-- **The cap is a zero-free half-plane.** By the mirror of a zero, the cap holds exactly when no nontrivial
zero lies right of `θ`. -/
theorem cap_iff_right {b θ : ℝ} (hb : 1 < b) :
    StmtForceCap b θ ↔ ∀ ρ : NontrivialZeros, (ρ : ℂ).re ≤ θ := by
  rw [cap_iff_dist hb]
  constructor
  · intro h ρ
    have h1 := h ρ
    have h2 := le_abs_self ((ρ : ℂ).re - 1 / 2)
    linarith
  · intro h ρ
    rw [abs_le]
    have hm := h (SpiralLink.mirrorZ ρ)
    rw [SpiralLink.mirrorZ_re] at hm
    constructor
    · linarith
    · linarith [h ρ]

/-- **The cap gives the zero-free half-plane right of `θ`.** -/
theorem zeroFree_of_cap {b θ : ℝ} (hb : 1 < b) (hθ : 1 / 2 ≤ θ) (h : StmtForceCap b θ) :
    StmtZeroFreeRight θ := by
  intro s hs _ hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  · have hmem : s ∈ NontrivialZeros := ⟨⟨by linarith, lt_of_not_ge h1⟩, Set.mem_univ _, hz⟩
    have hre : s.re ≤ θ := (cap_iff_right hb).mp h ⟨s, hmem⟩
    linarith

/-- **The cap at `θ` gives the goal at every `θ' > θ`.** -/
theorem rowsLower_of_cap {b θ θ' : ℝ} (hb : 1 < b) (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (h : StmtForceCap b θ) (h' : θ < θ') : TableLower.StmtRowsLower θ' :=
  RowsHalfPlane.rowsLower_of_zeroFree (zeroFree_of_cap hb hθ h) hθ hθ1 h'

/-- **The goal at `θ` gives the cap at `θ`.** Through π from below and the Landau criterion. -/
theorem cap_of_rowsLower {b θ : ℝ} (hb : 1 < b) (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hR : TableLower.StmtRowsLower θ) : StmtForceCap b θ := by
  rw [cap_iff_right hb]
  intro ρ
  by_contra hc
  rw [not_le] at hc
  have hP := TableLower.piLower_of_rowsLower hθ hθ1 hR
  exact TableLandauClose.stmtLandauPi θ hθ hθ1 hP (ρ : ℂ) hc (nontrivialZero_ne_one ρ) ρ.2.2.2

/-- **The cap at one half is the Riemann hypothesis.** -/
theorem cap_half_iff_rh {b : ℝ} (hb : 1 < b) : StmtForceCap b (1 / 2) ↔ RiemannHypothesis := by
  rw [cap_iff_dist hb, ClosedLoopJoin.rh_iff_re_half]
  refine forall_congr' fun ρ => ?_
  constructor
  · intro h
    have := abs_nonneg ((ρ : ℂ).re - 1 / 2)
    have h0 : |(ρ : ℂ).re - 1 / 2| = 0 := by linarith
    have := abs_eq_zero.mp h0
    linarith
  · intro h
    rw [h]
    norm_num

/-- **The 7/8 statement gives the cap at `7/8`**, a force of at most `(3/4)·log b` at every zero. -/
theorem cap_sevenEighths {b : ℝ} (hb : 1 < b)
    (hOAI : ∀ {s : ℂ}, (7 / 8 : ℝ) < s.re → riemannZeta s ≠ 0) : StmtForceCap b (7 / 8) := by
  rw [cap_iff_right hb]
  intro ρ
  by_contra hc
  rw [not_le] at hc
  exact hOAI hc ρ.2.2.2

end ForceCap

#print axioms ForceCap.cap_iff_right
#print axioms ForceCap.rowsLower_of_cap
#print axioms ForceCap.cap_of_rowsLower
#print axioms ForceCap.cap_half_iff_rh
#print axioms ForceCap.cap_sevenEighths
