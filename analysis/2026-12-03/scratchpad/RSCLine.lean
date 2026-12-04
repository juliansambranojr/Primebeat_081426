import Mathlib
import PrimeNumberTheoremAnd.ResidueCalcOnRectangles

/-!
RSCLine — shared tools for the Riemann–Siegel correction term (`lean_stage3/design/rs_correction.md`).

* `rect_one_pole`: the integral round a rectangle of `φ/ψ`, where `ψ` has one simple zero `p` inside and no
  other zero on the rectangle, is `φ p / ψ'(p)` (normalised by `1/(2πi)`, PNT+'s `RectangleIntegral'`).
-/

namespace RSCLine

open Complex Set Filter Topology

noncomputable section

/-- **One simple pole in a rectangle.** -/
theorem rect_one_pole {φ ψ : ℂ → ℂ} {z w p : ℂ}
    (hzw : z.re ≤ w.re) (hzw' : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p)
    (hφ : DifferentiableOn ℂ φ (Rectangle z w))
    (hψ : DifferentiableOn ℂ ψ (Rectangle z w))
    (hψp : ψ p = 0) (hψ' : deriv ψ p ≠ 0)
    (hne : ∀ s ∈ Rectangle z w, s ≠ p → ψ s ≠ 0) :
    RectangleIntegral' (fun s => φ s / ψ s) z w = φ p / deriv ψ p := by
  set D := dslope ψ p with hDdef
  have hD : DifferentiableOn ℂ D (Rectangle z w) := (differentiableOn_dslope hp).mpr hψ
  have hDs : ∀ s, s ≠ p → D s = (s - p)⁻¹ * ψ s := by
    intro s hs
    rw [hDdef, dslope_of_ne _ hs, slope_def_field, hψp, sub_zero, div_eq_inv_mul]
  have hDp : D p = deriv ψ p := by rw [hDdef, dslope_same]
  have hDne : ∀ s ∈ Rectangle z w, D s ≠ 0 := by
    intro s hs
    by_cases h : s = p
    · rw [h, hDp]; exact hψ'
    · rw [hDs s h]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h)) (hne s hs h)
  set g := dslope (fun s => φ s / D s) p with hgdef
  have hg : DifferentiableOn ℂ g (Rectangle z w) :=
    (differentiableOn_dslope hp).mpr (hφ.div hD hDne)
  apply ResidueTheoremOnRectangleWithSimplePole hzw hzw' hp hg
  intro s hs
  have hsp : s ≠ p := hs.2
  have hsR : s ∈ Rectangle z w := hs.1
  have hsp' : s - p ≠ 0 := sub_ne_zero.mpr hsp
  have hDs' : D s ≠ 0 := hDne s hsR
  have hψs : ψ s = (s - p) * D s := by rw [hDs s hsp]; field_simp
  simp only [Pi.sub_apply]
  rw [hgdef, dslope_of_ne _ hsp, slope_def_field, hψs, ← hDp]
  field_simp

#print axioms rect_one_pole

end

end RSCLine
