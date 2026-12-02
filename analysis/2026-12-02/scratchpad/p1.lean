import Mathlib
#check @Finset.mem_filter
def smallPrimes (N : ℕ) : Finset ℕ := (Finset.range (Nat.sqrt N + 1)).filter Nat.Prime
def survivors (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ∀ p ∈ smallPrimes N, ¬ p ∣ n)
example (N n : ℕ) : n ∈ survivors N ↔ False := by
  unfold survivors
  rw [Finset.mem_filter]
  trace_state
  sorry
example (N n : ℕ) : n ∈ survivors N ↔ False := by
  simp only [survivors, Finset.mem_filter]
  trace_state
  sorry
example (N n : ℕ) : n ∈ survivors N ↔ False := by
  rw [survivors, Finset.mem_filter]
  simp only [smallPrimes, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  trace_state
  sorry
