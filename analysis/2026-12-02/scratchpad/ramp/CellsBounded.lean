import TwistedTable
import Stage3.CellResidual

/-- The cells of the dyadic π table, at every depth, are at square-root size: from the RH proof's
bound on the twisted remainder. -/
theorem cells_bounded : ∃ (C : ℝ) (r₀ : ℤ), CellResidual.CellsSqrt C r₀ :=
  CellResidual.cells_of_RH TwistedTable.rh_of_twisted_table

#print axioms cells_bounded
