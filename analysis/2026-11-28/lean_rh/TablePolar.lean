/- B8.1 of `lean_stage3/design/table_side.md`: the RH proof's `IsPolar.landau`, rebuilt on the
table's own Landau lemma. The measure on the line becomes the density `H(y) = K·y^β − E(log y)·y`
on `y > 1`, its Laplace transform becomes the Mellin transform `TableMellinHolo.Mk H 1 0`, and the
core step is `TableLandauLemma.landau_extend` in place of the RH proof's
`exists_Ioi_subset_integrableExpSet_of_analyticAt`. -/
import New.Main
import Lib.Analytic.Landau
import Stage3.TableLandauLemma

open Complex Set Filter MeasureTheory Metric Topology
open scoped ComplexOrder

namespace TablePolar

noncomputable section

/-- The density in the Mellin variable `y = e^v`. -/
def dens (E : ℝ → ℝ) (K β : ℝ) (y : ℝ) : ℝ := K * y ^ β - E (Real.log y) * y

lemma dens_exp (E : ℝ → ℝ) (K β x : ℝ) :
    dens E K β (Real.exp x) = K * Real.exp (β * x) - E x * Real.exp x := by
  rw [dens, Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, mul_comm x β]

lemma cpow_exp (x : ℝ) (w : ℂ) : ((Real.exp x : ℝ) : ℂ) ^ w = cexp (x * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]

/-- Far to the right the density's Mellin integral converges. -/
lemma int_far {E : ℝ → ℝ} (hE : Measurable E) {C K β σ : ℝ}
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hβ : 0 < β) (hσ : β + 2 < σ) :
    IntegrableOn (fun y => dens E K β y * y ^ (-σ - 1)) (Ioi 1) := by
  have key := integrableOn_comp_exp_Ioi (fun y => dens E K β y * y ^ (-σ - 1)) 0
  rw [Real.exp_zero] at key
  refine key.1 ?_
  have hexp : IntegrableOn (fun x : ℝ => Real.exp ((β - σ) * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hexp2 : IntegrableOn (fun x : ℝ => Real.exp ((2 - σ) * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hEpart : IntegrableOn (fun x : ℝ => E x * Real.exp ((1 - σ) * x)) (Ioi 0) := by
    refine Integrable.mono' (hexp2.const_mul |C|)
      (hE.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc |E x| * Real.exp ((1 - σ) * x)
        ≤ C * Real.exp x * Real.exp ((1 - σ) * x) :=
          mul_le_mul_of_nonneg_right (hE_growth x hx.le) (Real.exp_pos _).le
      _ ≤ |C| * Real.exp x * Real.exp ((1 - σ) * x) := by gcongr; exact le_abs_self C
      _ = |C| * Real.exp ((2 - σ) * x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  refine (show IntegrableOn (fun x : ℝ => K * Real.exp ((β - σ) * x) - E x * Real.exp ((1 - σ) * x))
    (Ioi 0) volume from (hexp.const_mul K).sub hEpart).congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [dens_exp, ← Real.exp_mul]
  have h1 : Real.exp ((β - σ) * x) =
      Real.exp x * Real.exp (β * x) * Real.exp (x * (-σ - 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp ((1 - σ) * x) = Real.exp x * Real.exp x * Real.exp (x * (-σ - 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [h1, h2]; ring

/-- Far to the right the density's Mellin transform is `K/(s − β)` minus the transform of `E`. -/
lemma mellin_eq {E : ℝ → ℝ} (hE : Measurable E) {C K β : ℝ}
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) {s : ℂ} (hβ : 0 < β)
    (hs : β + 2 < s.re) :
    TableMellinHolo.Mk (dens E K β) 1 0 s =
      K / (s - β) - ∫ v : ℝ in Ioi 0, E v * cexp ((1 - s) * v) := by
  have hsβ : ((β : ℂ) - s).re < 0 := by simp; linarith
  have int_exp : Integrable (fun v : ℝ ↦ (K : ℂ) * cexp ((β - s) * v)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_complex_Ioi hsβ 0).const_mul K
  have int_E := New.integrableOn_laplace_of_abs_le hE hE_growth (s := s) (by linarith)
  have key := integral_comp_exp_Ioi
    (fun y : ℝ => (dens E K β y : ℂ) * (-(Real.log y : ℂ)) ^ 0 * (y : ℂ) ^ (-s - 1)) 0
  rw [Real.exp_zero] at key
  rw [TableMellinHolo.Mk, ← key]
  have h_eq : (fun x : ℝ => (Real.exp x : ℝ) • ((dens E K β (Real.exp x) : ℂ) *
      (-(Real.log (Real.exp x) : ℂ)) ^ 0 * ((Real.exp x : ℝ) : ℂ) ^ (-s - 1))) =
      fun x : ℝ => (K : ℂ) * cexp ((β - s) * x) - E x * cexp ((1 - s) * x) := by
    funext x
    rw [pow_zero, mul_one, cpow_exp, dens_exp, Complex.real_smul]
    push_cast
    have h1 : cexp ((β - s) * x) = cexp x * cexp (β * x) * cexp (x * (-s - 1)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have h2 : cexp ((1 - s) * x) = cexp x * cexp x * cexp (x * (-s - 1)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [h1, h2]; ring
  rw [h_eq, integral_sub int_exp int_E, integral_const_mul, integral_exp_mul_complex_Ioi hsβ,
    ← neg_sub s, neg_div_neg_eq]
  simp [div_eq_mul_inv]

/-- **No pole to the right of `β`, by the table's Landau lemma.** The statement of the RH proof's
`New.IsPolar.landau`, proved with `TableLandauLemma.landau_extend` as its core step. -/
theorem landau {E : ℝ → ℝ} {r : ℂ → ℂ} (h : New.IsPolar E r) {A β : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re)
    (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ A * Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ : β < ρ.re) :
    r ρ = 0 := by
  obtain ⟨hE, C, Φ, hΦ, hE_growth, Φ_eq, Φ_res⟩ := h
  obtain ⟨K, hK⟩ := New.exists_mul_exp_le hE_growth hβ hE_le
  set H : ℝ → ℝ := dens E K β with hH_def
  have hm : AEStronglyMeasurable (fun y => (H y : ℂ)) (volume.restrict (Ioi 1)) := by
    refine (Complex.measurable_ofReal.comp ?_).aestronglyMeasurable
    exact (measurable_const.mul (measurable_id.pow_const β)).sub
      ((hE.comp Real.measurable_log).mul measurable_id)
  have hH : ∀ y ∈ Ioi (1 : ℝ), 0 ≤ H y := by
    intro y hy
    have hy0 : 0 < y := lt_trans one_pos hy
    have h1 := hK (Real.log y) (Real.log_pos hy)
    have h2 : H y = dens E K β (Real.exp (Real.log y)) := by rw [Real.exp_log hy0]
    rw [h2, dens_exp]; linarith
  -- `S`: the real points where the density's Mellin integral converges.
  let S : Set ℝ := {σ | IntegrableOn (fun y => H y * y ^ (-σ - 1)) (Ioi 1)}
  have far_int (σ : ℝ) (hσ : β + 2 < σ) : σ ∈ S := int_far hE hE_growth hβ hσ
  have mono {σ σ' : ℝ} (hσ : σ ∈ S) (hσσ' : σ < σ') : σ' ∈ S := by
    have := TableLandauLemma.moment_integrable le_rfl hm hH hσ 0 hσσ'
    show IntegrableOn (fun y => H y * y ^ (-σ' - 1)) (Ioi 1)
    simpa using this
  let M : ℂ → ℂ := TableMellinHolo.Mk H 1 0
  let Ψ : ℂ → ℂ := fun s => K / (s - β) - Φ s
  have far_right (s : ℂ) (hs : β + 2 < s.re) : Ψ s = M s := by
    simp only [Ψ, M, hH_def, mellin_eq hE hE_growth hβ hs, Φ_eq s (by linarith)]
  have Ψ_res (ρ : ℂ) (hρ : β < ρ.re) :
      Tendsto (fun z ↦ (z - ρ) * Ψ z) (𝓝[≠] ρ) (𝓝 (-r ρ)) := by
    have hK : ContinuousAt (fun s : ℂ ↦ K / (s - β)) ρ := by
      fun_prop (disch := exact sub_ne_zero.2 fun h_eq ↦ by simp [h_eq] at hρ)
    simpa [Ψ, mul_sub] using (New.tendsto_sub_mul_of_continuousAt hK).sub (Φ_res ρ (hβ.trans hρ))
  -- `a`: the larger of `β` and the abscissa of convergence.
  have bdd : BddAbove Sᶜ := ⟨β + 2, fun x hx => le_of_not_gt fun hlt => hx (far_int x hlt)⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, IsLUB (insert β Sᶜ) a := Real.exists_isLUB (by simp) (bdd.insert β)
  have Ioi_subset (x : ℝ) (hx : a < x) : x ∈ S :=
    of_not_not fun hxS => hx.not_ge (ha.1 (mem_insert_of_mem β hxS))
  have isOpen_half : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have M_diff : DifferentiableOn ℂ M {s : ℂ | a < s.re} := by
    intro s hs
    obtain ⟨σ₀, h1, h2⟩ := exists_between (show a < s.re from hs)
    exact (TableMellinHolo.Mk_hasDerivAt le_rfl hm (Ioi_subset σ₀ h1) 0 h2).differentiableAt
      |>.differentiableWithinAt
  have M_analytic {s : ℂ} (hs : a < s.re) : AnalyticAt ℂ M s :=
    M_diff.analyticAt (isOpen_half.mem_nhds hs)
  have Ψ_eq {s : ℂ} (hs : a < s.re) : Ψ =ᶠ[𝓝[≠] s] M := New.eventuallyEq_of_eq_far_right
    (fun z _ ↦ by fun_prop) (fun z hz ↦ (M_analytic hz).meromorphicAt) far_right hs
  obtain rfl | hβa : β = a ∨ β < a := (ha.1 (mem_insert β Sᶜ)).eq_or_lt
  · -- The residue `-r ρ` of `Ψ` is that of the analytic function `M`.
    simpa using tendsto_nhds_unique ((Ψ_res ρ hρ).congr' (Ψ_eq hρ).mul_left)
      (New.tendsto_sub_mul_of_continuousAt (M_analytic hρ).continuousAt)
  · exfalso
    have tendsto_real : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] a) (𝓝[≠] (a : ℂ)) :=
      ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
    have hΨ : MeromorphicAt Ψ a := by fun_prop
    have eq_near : ∀ᶠ x : ℝ in 𝓝[>] a, Ψ =ᶠ[𝓝 (x : ℂ)] M := by
      filter_upwards [tendsto_real.eventually hΨ.eventually_analyticAt, self_mem_nhdsWithin]
        with x hΨx (hx : a < x)
      exact (hΨx.frequently_eq_iff_eventually_eq (M_analytic (by simpa using hx))).mp
        (Ψ_eq (by simpa using hx)).frequently
    -- The residue at `a` has real part `≥ 0` from the density's sign, `≤ 0` from `hr`.
    have c_nonneg : (0 : ℂ) ≤ -r a := by
      refine ge_of_tendsto ((Ψ_res (a : ℂ) (by simpa using hβa)).comp tendsto_real) ?_
      filter_upwards [eq_near, self_mem_nhdsWithin] with x hΨx (hx : a < x)
      show (0 : ℂ) ≤ ((x : ℂ) - a) * Ψ x
      rw [hΨx.self_of_nhds]
      simp only [M]
      rw [TableMellinHolo.Mk_real H 1 zero_le_one x 0]
      set I : ℝ := ∫ y in Ioi 1, H y * Real.log y ^ 0 * y ^ (-x - 1)
      have hI : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun y hy =>
        mul_nonneg (mul_nonneg (hH y hy) (by simp))
          (Real.rpow_nonneg (by linarith [mem_Ioi.mp hy]) _)
      have e : ((x : ℂ) - a) * ((-1) ^ 0 * (I : ℂ)) = (((x - a) * I : ℝ) : ℂ) := by
        push_cast; ring
      rw [e]
      exact Complex.zero_le_real.mpr (mul_nonneg (by linarith) hI)
    have hra : -r a = 0 := by
      have h1 : (-r a).re ≤ 0 := by simpa using hr a hβa
      exact Complex.ext (le_antisymm h1 c_nonneg.1) c_nonneg.2.symm
    have hres : Tendsto (fun z ↦ (z - a) * Ψ z) (𝓝[≠] (a : ℂ)) (𝓝 0) := by
      have := Ψ_res (a : ℂ) (by simpa using hβa)
      rwa [hra] at this
    -- No pole at `a`: `g = dslope G a` is analytic at `a` and is `M` right of `a`.
    let G (z : ℂ) : ℂ := (z - a) * Ψ z
    obtain ⟨p, hp⟩ : AnalyticAt ℂ G a :=
      MeromorphicAt.analyticAt (by fun_prop) (by simpa [continuousAt_iff_punctured_nhds, G])
    obtain ⟨ε, hε, hg_ball⟩ := hp.dslope_fslope.analyticAt.exists_ball_analyticOnNhd
    have hFM : ∀ s ∈ ball (a : ℂ) ε, a < s.re → dslope G a s = M s := by
      intro s hs has
      have hsa : s ≠ (a : ℂ) := fun h => by rw [h] at has; simp at has
      have h1 : dslope G a =ᶠ[𝓝[≠] s] M :=
        (((eqOn_dslope_sub_smul Ψ a).eventuallyEq_of_mem
          (isOpen_ne.mem_nhds hsa)).filter_mono nhdsWithin_le_nhds).trans (Ψ_eq has)
      exact tendsto_nhds_unique
        (((hg_ball s hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h1)
        ((M_analytic has).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    obtain ⟨σ, hσa, hσS⟩ := TableLandauLemma.landau_extend (X := 1) (σc := a)
      (F := dslope G a) le_rfl hm hH (fun σ hσ => Ioi_subset σ hσ) hε
      hg_ball.differentiableOn hFM
    -- By the choice of `a`, some `τ ∉ S` lies right of `β` and `σ`.
    obtain ⟨τ, hτ, hτ_gt, -⟩ : ∃ τ ∈ insert β Sᶜ, max β σ < τ ∧ τ ≤ a :=
      ha.exists_between (max_lt hβa hσa)
    obtain ⟨hβτ, hστ⟩ : β < τ ∧ σ < τ := max_lt_iff.mp hτ_gt
    exact hτ.resolve_left hβτ.ne' (mono hσS hστ)

end

end TablePolar

#print axioms TablePolar.landau
