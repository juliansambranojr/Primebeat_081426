theorem t1 (r : Int) (d : Nat) :
    (r - 1) - (d : Int) = r - ((d + 1 : Nat) : Int) := by
  omega
theorem t2 (r : Int) (d : Nat) :
    (r - 1) - (d : Int) = r - ((d + 1 : Nat) : Int) := by
  rw [Int.sub_sub, Int.natCast_add, Int.add_comm]
  rfl
theorem t3 (r : Int) (d : Nat) :
    (r - 1) - (d : Int) = r - ((d + 1 : Nat) : Int) := by
  rw [Int.sub_sub, Int.add_comm]
  rfl
#print axioms t1
#print axioms t2
#print axioms t3
