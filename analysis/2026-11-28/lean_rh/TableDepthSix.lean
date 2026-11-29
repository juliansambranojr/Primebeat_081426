/- B12b of `lean_stage3/design/table_side.md`: the (20,6) zero from the chain. With RH from B12a's
`TableCells.rh_through_depth_six`, `TableRoute.cell_ne_zero_of_RH` gives no zero in depth 6 from row
80 on, with no hypothesis. The rows from 7 to 79 are one named finite statement: rows 7 to 25 are
proved in `lean/` (`Census25`) on another toolchain, and rows 26 to 79 read `π(2^n)` past `n = 25`. -/
import TableCells
import Stage3.TableRoute

namespace TableDepthSix

/-- **B12b.1: depth 6 has no zero from row 80 on.** No hypothesis. -/
theorem ne_zero_from_80 {r : ℤ} (hr : 80 ≤ r) :
    Construction.tableFrom TableRoute.rowN r 6 ≠ 0 :=
  TableRoute.cell_ne_zero_of_RH TableCells.rh_through_depth_six hr

/-- B12b.2: the rows from 7 to 79 at depth 6, the (20,6) zero the only one. -/
def StmtDepthSixLow : Prop :=
  ∀ r : ℤ, 7 ≤ r → r < 80 → (Construction.tableFrom TableRoute.rowN r 6 = 0 ↔ r = 20)

/-- **B12b.3: the (20,6) zero is the only zero of depth 6**, given the rows below 80. -/
theorem only_zero_20 (hlow : StmtDepthSixLow) {r : ℤ} (hr : 7 ≤ r) :
    Construction.tableFrom TableRoute.rowN r 6 = 0 ↔ r = 20 := by
  rcases lt_or_ge r 80 with h | h
  · exact hlow r hr h
  · exact ⟨fun hz => absurd hz (ne_zero_from_80 h), fun h20 => by omega⟩

end TableDepthSix

#print axioms TableDepthSix.ne_zero_from_80
#print axioms TableDepthSix.only_zero_20
