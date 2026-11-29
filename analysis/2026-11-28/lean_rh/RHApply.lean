/- RH applied in one kernel. `riemannHypothesis` is the RH proof's theorem (grh-lean, `src/Main.lean`,
unit 0622); `RouteSharp.weakWindow13_of_RH` is ours (`lean_stage3/Stage3/RouteTight.lean`, ported here
unchanged). The window `WeakDepths.StmtRoute13` names, with no RH hypothesis. -/
import Main
import Stage3.RouteTight

theorem route13 (r : ℤ) (n : ℕ) (hn : (76 : ℝ) ≤ (r : ℝ) - n) :
    Stage3.StmtWeakWindow 13 1
        (fun m : ℤ => (Nat.primeCounting ⌊(2 : ℝ) ^ (m : ℝ)⌋₊ : ℝ))
        (fun m : ℤ => 2 / Real.log 2
          + ∫ t in (1 : ℝ)..(m : ℝ), Real.exp (Real.log 2 * t) / t) r n :=
  RouteSharp.weakWindow13_of_RH riemannHypothesis hn

#print axioms route13
