/-
TableLandauClose — the sign, the extension, and `StmtLandauPi`.
Block B7.2.11 of `lean_stage3/design/table_side.md`, design slug
`table_side.md#b7211`. 2026-11-28.

Steps 5–7 of the re-pricing. With `I σ` for `IntegrableOn (fun y => TableHMellin.H C θ y *
y ^ (-σ - 1)) (Set.Ioi X)`: let σc be the infimum of `{σ | θ ≤ σ ∧ I σ}`. If σc > θ, the sign
of H gives `Z σc ≠ 0`, a logarithm of Z extends M across σc, and Landau's lemma (B7.2.9) puts a
point of integrability left of σc, against the infimum. So `I σ` for every σ > θ, and B7.2.10
gives `StmtLandauPi`. With B7.2.1, RH follows from the table's rows from below.
`g s = −R s + Eent s`, so `Phi s = s·M(s) + g s`.

Regime. G1 2 ≤ X. G2 θ < 1. G3 0 ≤ θ. G4 ∀ y ∈ Ioi X, 0 ≤ H C θ y. G5 θ < σc.
G6 ∀ σ, σc < σ → I σ. G7 Z σc ≠ 0.

  integrable_mono   1 ≤ X, G4, σ ≤ σ', I σ ⊢ I σ'
  integrable_two    G1, G2, G4 ⊢ I 2
  Z_ne_zero_at      G1, G2, G3, G4, G5, G6 ⊢ Z σc ≠ 0
  extend            G1, G2, G3, G5, G6, G7 ⊢ ∃ r > 0, ∃ F, DifferentiableOn ℂ F (ball σc r) ∧
                      ∀ s ∈ ball σc r, σc < s.re → F s = Mk (H C θ) X 0 s
  integrable_all    G1, G2, G3, G4 ⊢ ∀ σ, θ < σ → I σ
  stmtLandauPi      (none) ⊢ TableLandauPi.StmtLandauPi
  rh_of_table       ∀ θ, 1/2 < θ → θ < 1 → StmtRowsLower θ ⊢ RiemannHypothesis

The sizes. The sign: at real σ > σc, `M σ = ∫ H·y^(−σ−1) ≥ 0`, so `re Phi σ ≥ −(‖g σc‖ + 1)`
once `‖g σ − g σc‖ < 1`, and `‖Z σ‖ ≥ exp(−(‖g σc‖ + 1))`; `Z σc = 0` and continuity contradict
it. The radius `r = min r₁ (σc − θ)` keeps the ball in `re > θ`, off 0 and off the zeros of Z.
No factor is lost: only signs and continuity, no size of a moment. By hand: θ = 0.6, σc = 0.8,
r₁ = 0.5 give r = 0.2 and σ₁ = 0.9.

What the next slice needs: B7.3, the rows' bound `StmtRowsLower θ` for θ ∈ (1/2, 1);
`rh_of_table` then closes RH.

Pinned: Z_ne_zero_at, extend, integrable_all, stmtLandauPi, rh_of_table.

Axioms: every pinned statement pins to [propext, Classical.choice, Quot.sound].
-/
import Stage3.TablePhi
import Stage3.TableLandauLemma
import Stage3.TableLandauPi

namespace TableLandauClose

open Complex MeasureTheory Set Filter Topology

/-- `I σ` implies `I σ'` for `σ ≤ σ'`, for `H ≥ 0` on `(X, ∞)` and `X ≥ 1`. -/
theorem integrable_mono {C θ X : ℝ} (hX : 1 ≤ X)
    (hH : ∀ y ∈ Set.Ioi X, 0 ≤ TableHMellin.H C θ y) {σ σ' : ℝ} (hσ : σ ≤ σ')
    (h : IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X)) :
    IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ' - 1)) (Set.Ioi X) := by
  refine Integrable.mono' h ((TablePhi.H_aesm hX).mul
    (measurable_id.pow_const (-σ' - 1)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
  have hy1 : 1 ≤ y := by
    have : X < y := hy
    linarith
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hH y hy) (Real.rpow_nonneg (by linarith) _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)) (hH y hy)

/-- `I 2`, from B7.2.7's complex integrability at `s = 2`. -/
theorem integrable_two {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1)
    (hH : ∀ y ∈ Set.Ioi X, 0 ≤ TableHMellin.H C θ y) :
    IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-(2 : ℝ) - 1)) (Set.Ioi X) := by
  have hI := TableHMellin.H_mellin_integrable (C := C) hX hθ (s := 2) (by norm_num)
  refine IntegrableOn.congr_fun hI.norm (fun y hy => ?_) measurableSet_Ioi
  have hy0 : 0 < y := by
    have : X < y := hy
    linarith
  have he : (-(2 : ℂ) - 1).re = -(2 : ℝ) - 1 := by norm_num
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hH y hy),
    Complex.norm_cpow_eq_rpow_re_of_pos hy0, he]

/-- The sign: `Z σc ≠ 0` when H's Mellin integral converges right of `σc > θ ≥ 0`. -/
theorem Z_ne_zero_at {C θ X σc : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hθ0 : 0 ≤ θ)
    (hH : ∀ y ∈ Set.Ioi X, 0 ≤ TableHMellin.H C θ y) (hσc : θ < σc)
    (hint : ∀ σ : ℝ, σc < σ →
      IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X)) :
    TablePhi.Z σc ≠ 0 := by
  have hE : ∀ {s : ℂ}, σc < s.re → Complex.exp (TablePhi.Phi C θ X s) = TablePhi.Z s :=
    fun hs => TablePhi.exp_Phi_of_integrable hX hθ hσc.le hint hs
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ,
      g = fun s => -TableHMellin.R C θ X s + TableLiMellin.Eent s := ⟨_, rfl⟩
  have hUθ : IsOpen {z : ℂ | θ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hσcθ : (σc : ℂ) ∈ {z : ℂ | θ < z.re} := by
    show θ < (σc : ℂ).re
    rw [Complex.ofReal_re]
    exact hσc
  have hgc : ContinuousAt g σc := by
    rw [hg]
    exact (((TablePhi.R_differentiableOn hX).differentiableAt (hUθ.mem_nhds hσcθ)).neg.add
      (TablePhi.Eent_differentiable σc)).continuousAt
  obtain ⟨δ₂, hδ₂, hg2⟩ := Metric.continuousAt_iff.mp hgc 1 one_pos
  intro hZ0
  have hZc : ContinuousAt TablePhi.Z σc := TablePhi.Z_differentiable.continuous.continuousAt
  obtain ⟨δ₁, hδ₁, hZ1⟩ :=
    Metric.continuousAt_iff.mp hZc (Real.exp (-(‖g σc‖ + 1))) (Real.exp_pos _)
  have hd : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = σc + min δ₁ δ₂ / 2 := ⟨_, rfl⟩
  have hσgt : σc < σ := by
    rw [hσ]
    linarith
  have hdist : dist (σ : ℂ) (σc : ℂ) = min δ₁ δ₂ / 2 := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < σ - σc), hσ]
    ring
  have hd1 : dist (σ : ℂ) (σc : ℂ) < δ₁ := by
    rw [hdist]
    linarith [min_le_left δ₁ δ₂]
  have hd2 : dist (σ : ℂ) (σc : ℂ) < δ₂ := by
    rw [hdist]
    linarith [min_le_right δ₁ δ₂]
  have hZs : ‖TablePhi.Z σ‖ < Real.exp (-(‖g σc‖ + 1)) := by
    have h := hZ1 hd1
    rwa [hZ0, dist_zero_right] at h
  have hσre : σc < (σ : ℂ).re := by
    rw [Complex.ofReal_re]
    exact hσgt
  have hnorm : ‖TablePhi.Z σ‖ = Real.exp (TablePhi.Phi C θ X σ).re := by
    rw [← hE hσre, Complex.norm_exp]
  have hPhi : TablePhi.Phi C θ X σ = (σ : ℂ) * TableHMellin.M C θ X σ + g σ := by
    rw [hg]
    simp only [TablePhi.Phi]
    ring
  have hM : TableHMellin.M C θ X σ =
      ((∫ y in Set.Ioi X, TableHMellin.H C θ y * y ^ (-σ - 1) : ℝ) : ℂ) := by
    rw [TablePhi.M_eq_Mk, TableMellinHolo.Mk_real _ X (by linarith) σ 0]
    simp only [pow_zero, one_mul, mul_one]
  have hint0 : 0 ≤ ∫ y in Set.Ioi X, TableHMellin.H C θ y * y ^ (-σ - 1) :=
    setIntegral_nonneg measurableSet_Ioi (fun y hy =>
      mul_nonneg (hH y hy) (Real.rpow_nonneg (by have : X < y := hy; linarith) _))
  have hσ0 : 0 ≤ σ := by linarith
  have hre1 : 0 ≤ ((σ : ℂ) * TableHMellin.M C θ X σ).re := by
    rw [hM, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg hσ0 hint0
  have hre2 : -(‖g σc‖ + 1) ≤ (g σ).re := by
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (g σ))).1
    have h2 := norm_sub_norm_le (g σ) (g σc)
    have h3 : ‖g σ - g σc‖ < 1 := by
      have h := hg2 hd2
      rwa [Complex.dist_eq] at h
    linarith
  have hle : Real.exp (-(‖g σc‖ + 1)) ≤ ‖TablePhi.Z σ‖ := by
    rw [hnorm, hPhi, Complex.add_re]
    exact Real.exp_le_exp.2 (by linarith)
  linarith

/-- The extension: a logarithm of `Z` continues `M = Mk H X 0` to a disc around `σc`. -/
theorem extend {C θ X σc : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hθ0 : 0 ≤ θ) (hσc : θ < σc)
    (hint : ∀ σ : ℝ, σc < σ →
      IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X))
    (hZ : TablePhi.Z σc ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (σc : ℂ) r) ∧
      ∀ s ∈ Metric.ball (σc : ℂ) r, σc < s.re →
        F s = TableMellinHolo.Mk (TableHMellin.H C θ) X 0 s := by
  have hE : ∀ {s : ℂ}, σc < s.re → Complex.exp (TablePhi.Phi C θ X s) = TablePhi.Z s :=
    fun hs => TablePhi.exp_Phi_of_integrable hX hθ hσc.le hint hs
  have hZc : ContinuousAt TablePhi.Z σc := TablePhi.Z_differentiable.continuous.continuousAt
  obtain ⟨r₁, hr₁, hZ1⟩ := Metric.continuousAt_iff.mp hZc ‖TablePhi.Z σc‖ (norm_pos_iff.2 hZ)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min r₁ (σc - θ) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact lt_min hr₁ (by linarith)
  have hrr₁ : r ≤ r₁ := by
    rw [hr]
    exact min_le_left _ _
  have hrθ : r ≤ σc - θ := by
    rw [hr]
    exact min_le_right _ _
  have hBZ : ∀ s ∈ Metric.ball (σc : ℂ) r, TablePhi.Z s ≠ 0 := by
    intro s hs h0
    have hd : dist s σc < r₁ := lt_of_lt_of_le (Metric.mem_ball.mp hs) hrr₁
    have h := hZ1 hd
    rw [h0, dist_comm, dist_zero_right] at h
    exact lt_irrefl _ h
  have hBre : ∀ s ∈ Metric.ball (σc : ℂ) r, θ < s.re := by
    intro s hs
    have h1 : ‖s - σc‖ < r := by
      rw [← Complex.dist_eq]
      exact Metric.mem_ball.mp hs
    have h2 := (abs_lt.mp ((Complex.abs_re_le_norm (s - σc)).trans_lt h1)).1
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    linarith
  have hB0 : ∀ s ∈ Metric.ball (σc : ℂ) r, s ≠ 0 := by
    intro s hs h0
    have h := hBre s hs
    rw [h0, Complex.zero_re] at h
    linarith
  have hq : DifferentiableOn ℂ (fun s => deriv TablePhi.Z s / TablePhi.Z s)
      (Metric.ball (σc : ℂ) r) :=
    (TablePhi.Z_differentiable.deriv.differentiableOn).div
      TablePhi.Z_differentiable.differentiableOn hBZ
  obtain ⟨Lg, hLg⟩ := hq.isExactOn_ball
  have hLgd : ∀ z ∈ Metric.ball (σc : ℂ) r,
      HasDerivAt Lg (deriv TablePhi.Z z / TablePhi.Z z) z := fun z hz => hLg z hz
  have hV : IsOpen (Metric.ball (σc : ℂ) r ∩ {s : ℂ | σc < s.re}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hV' : IsPreconnected (Metric.ball (σc : ℂ) r ∩ {s : ℂ | σc < s.re}) :=
    ((convex_ball _ _).inter (convex_halfSpace_re_gt σc)).isPreconnected
  have hP := TablePhi.Phi_differentiableOn hX hσc.le hint
  have hUσ : IsOpen {s : ℂ | σc < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdPhi : ∀ s ∈ Metric.ball (σc : ℂ) r ∩ {s : ℂ | σc < s.re},
      deriv (TablePhi.Phi C θ X) s = deriv TablePhi.Z s / TablePhi.Z s := by
    intro s hs
    have hsU : {z : ℂ | σc < z.re} ∈ 𝓝 s := hUσ.mem_nhds hs.2
    have heq : (fun z => Complex.exp (TablePhi.Phi C θ X z)) =ᶠ[𝓝 s] TablePhi.Z := by
      filter_upwards [hsU] with z hz
      exact hE hz
    have h1 := ((hP s hs.2).differentiableAt hsU).hasDerivAt.cexp
    have h2 : deriv TablePhi.Z s =
        Complex.exp (TablePhi.Phi C θ X s) * deriv (TablePhi.Phi C θ X) s := by
      rw [← heq.deriv_eq, h1.deriv]
    rw [h2, hE hs.2, mul_div_cancel_left₀ _ (hBZ s hs.1)]
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁ : ℂ, σ₁ = ((σc + r / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hσ₁V : σ₁ ∈ Metric.ball (σc : ℂ) r ∩ {s : ℂ | σc < s.re} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, hσ₁, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith : 0 < σc + r / 2 - σc)]
      linarith
    · show σc < σ₁.re
      rw [hσ₁, Complex.ofReal_re]
      linarith
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = Lg σ₁ - TablePhi.Phi C θ X σ₁ := ⟨_, rfl⟩
  have hEq : (Metric.ball (σc : ℂ) r ∩ {s : ℂ | σc < s.re}).EqOn Lg
      (fun z => TablePhi.Phi C θ X z + c) := by
    refine IsOpen.eqOn_of_deriv_eq hV hV' ?_ ?_ ?_ hσ₁V ?_
    · exact fun z hz => (hLgd z hz.1).differentiableAt.differentiableWithinAt
    · exact (hP.mono inter_subset_right).add_const c
    · intro z hz
      show deriv Lg z = deriv (fun z => TablePhi.Phi C θ X z + c) z
      rw [(hLgd z hz.1).deriv, deriv_add_const, hdPhi z hz]
    · show Lg σ₁ = TablePhi.Phi C θ X σ₁ + c
      rw [hc]
      ring
  refine ⟨r, hr0, fun s => (Lg s - c + TableHMellin.R C θ X s - TableLiMellin.Eent s) / s,
    ?_, ?_⟩
  · intro s hs
    have hUθ : IsOpen {z : ℂ | θ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hR : DifferentiableAt ℂ (TableHMellin.R C θ X) s :=
      (TablePhi.R_differentiableOn hX).differentiableAt (hUθ.mem_nhds (hBre s hs))
    exact ((((hLgd s hs).differentiableAt.sub_const c).add hR).sub
      (TablePhi.Eent_differentiable s)).div differentiableAt_id (hB0 s hs)
      |>.differentiableWithinAt
  · intro s hs hsre
    have hsV : s ∈ Metric.ball (σc : ℂ) r ∩ {s : ℂ | σc < s.re} := ⟨hs, hsre⟩
    have h : Lg s = TablePhi.Phi C θ X s + c := hEq hsV
    show (Lg s - c + TableHMellin.R C θ X s - TableLiMellin.Eent s) / s = _
    have h2 : Lg s - c + TableHMellin.R C θ X s - TableLiMellin.Eent s =
        s * TableHMellin.M C θ X s := by
      rw [h]
      simp only [TablePhi.Phi]
      ring
    rw [h2, mul_div_cancel_left₀ _ (hB0 s hs), TablePhi.M_eq_Mk]

/-- H's Mellin integral converges for every σ > θ, for `H ≥ 0` on `(X, ∞)`. -/
theorem integrable_all {C θ X : ℝ} (hX : 2 ≤ X) (hθ : θ < 1) (hθ0 : 0 ≤ θ)
    (hH : ∀ y ∈ Set.Ioi X, 0 ≤ TableHMellin.H C θ y) :
    ∀ σ : ℝ, θ < σ →
      IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X) := by
  have hX1 : (1 : ℝ) ≤ X := by linarith
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {σ : ℝ | θ ≤ σ ∧
      IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X)} := ⟨_, rfl⟩
  have h2 : (2 : ℝ) ∈ S := by
    rw [hS, Set.mem_setOf_eq]
    exact ⟨by linarith, integrable_two hX hθ hH⟩
  have hS1 : ∀ b ∈ S, θ ≤ b := by
    intro b hb
    rw [hS, Set.mem_setOf_eq] at hb
    exact hb.1
  have hbdd : BddBelow S := ⟨θ, hS1⟩
  obtain ⟨σc, hσc⟩ : ∃ σc : ℝ, σc = sInf S := ⟨_, rfl⟩
  have hθσc : θ ≤ σc := by
    rw [hσc]
    exact le_csInf ⟨2, h2⟩ hS1
  have hup : ∀ σ : ℝ, σc < σ →
      IntegrableOn (fun y => TableHMellin.H C θ y * y ^ (-σ - 1)) (Set.Ioi X) := by
    intro σ hσ
    rw [hσc] at hσ
    obtain ⟨a, ha, hlt⟩ := exists_lt_of_csInf_lt ⟨2, h2⟩ hσ
    rw [hS, Set.mem_setOf_eq] at ha
    exact integrable_mono hX1 hH hlt.le ha.2
  intro σ hσ
  rcases lt_or_ge σc σ with h | h
  · exact hup σ h
  · exfalso
    have hθσc' : θ < σc := lt_of_lt_of_le hσ h
    have hZ := Z_ne_zero_at hX hθ hθ0 hH hθσc' hup
    obtain ⟨r, hr, F, hF, hFM⟩ := extend hX hθ hθ0 hθσc' hup hZ
    obtain ⟨σ', hσ', hI'⟩ := TableLandauLemma.landau_extend (H := TableHMellin.H C θ) hX1
      (TablePhi.H_aesm_ofReal hX1) hH hup hr hF hFM
    have hI'' := integrable_mono hX1 hH (le_max_left σ' θ) hI'
    have hmem : max σ' θ ∈ S := by
      rw [hS, Set.mem_setOf_eq]
      exact ⟨le_max_right _ _, hI''⟩
    have hle : σc ≤ max σ' θ := by
      rw [hσc]
      exact csInf_le hbdd hmem
    have hlt : max σ' θ < σc := max_lt hσ' hθσc'
    linarith

/-- The π-form Landau criterion `StmtLandauPi` (B7.2.1) holds. -/
theorem stmtLandauPi : TableLandauPi.StmtLandauPi := by
  unfold TableLandauPi.StmtLandauPi
  intro θ hθ1 hθ2 hP s hs hs1
  obtain ⟨C, x₀, hC⟩ := TablePiR.piRLower_of_piLower hP
  have hH : ∀ y ∈ Set.Ioi (max x₀ 2), 0 ≤ TableHMellin.H C θ y := fun y hy =>
    TableHMellin.H_nonneg hC ((le_max_left x₀ 2).trans (show max x₀ 2 < y from hy).le)
  exact TablePhi.zeta_ne_zero_of_integrable (le_max_right x₀ 2) hθ2 le_rfl
    (integrable_all (le_max_right x₀ 2) hθ2 (by linarith) hH) hs hs1

/-- RH from the table's rows from below. -/
theorem rh_of_table (hR : ∀ θ : ℝ, 1 / 2 < θ → θ < 1 → TableLower.StmtRowsLower θ) :
    RiemannHypothesis :=
  TableLandauPi.rh_of_rowsLower stmtLandauPi hR

/-- info: 'TableLandauClose.Z_ne_zero_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Z_ne_zero_at

/-- info: 'TableLandauClose.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extend

/-- info: 'TableLandauClose.integrable_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integrable_all

/-- info: 'TableLandauClose.stmtLandauPi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stmtLandauPi

/-- info: 'TableLandauClose.rh_of_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rh_of_table

end TableLandauClose
