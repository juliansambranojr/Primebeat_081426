import New.Reduction.Zeros.PrimeError

open New Finset ArithmeticFunction

/-- The numbers above 1 up to `2 ^ M`, block by block: block `m` is `(2 ^ (m-1), 2 ^ m]`. -/
theorem sum_blocks (g : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Ioc 1 (2 ^ M), g n = ∑ m ∈ Icc 1 M, ∑ n ∈ Ioc (2 ^ (m - 1)) (2 ^ m), g n := by
  induction M with
  | zero => simp [Finset.Ioc_self]
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, Nat.add_sub_cancel,
      Finset.sum_Ioc_consecutive g Nat.one_le_two_pow (Nat.pow_le_pow_right (by norm_num) (by omega))]

/-- **One array, two sums.** Label every number by a cell `κ n`. Summed over the cells, block `m`
gives the whole block (the dyadic row). Summed over the blocks up to `M`, a cell gives the cell up
to `2 ^ M` (the cell of a table cut at `2 ^ M`). -/
theorem two_marginals {ι : Type*} [DecidableEq ι] (κ : ℕ → ι) (I : Finset ι) (hI : ∀ n, κ n ∈ I)
    (g : ℕ → ℝ) (M : ℕ) :
    (∀ m, ∑ i ∈ I, ∑ n ∈ (Ioc (2 ^ (m - 1)) (2 ^ m)).filter (fun n => κ n = i), g n
        = ∑ n ∈ Ioc (2 ^ (m - 1)) (2 ^ m), g n) ∧
    (∀ i, ∑ m ∈ Icc 1 M, ∑ n ∈ (Ioc (2 ^ (m - 1)) (2 ^ m)).filter (fun n => κ n = i), g n
        = ∑ n ∈ (Ioc 1 (2 ^ M)).filter (fun n => κ n = i), g n) := by
  refine ⟨fun m => Finset.sum_fiberwise_of_maps_to (fun n _ => hI n) g, fun i => ?_⟩
  simp only [Finset.sum_filter]
  exact (sum_blocks (fun n => if κ n = i then g n else 0) M).symm

/-- The dyadic row of the table: the primes in block `m` number `π(2^m) − π(2^(m−1))`. -/
theorem row_count (m : ℕ) :
    (((Ioc (2 ^ (m - 1)) (2 ^ m)).filter Nat.Prime).card : ℤ)
      = (Nat.primeCounting (2 ^ m) : ℤ) - (Nat.primeCounting (2 ^ (m - 1)) : ℤ) := by
  have hle : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsplit : (range (2 ^ m + 1)).filter Nat.Prime
      = (range (2 ^ (m - 1) + 1)).filter Nat.Prime ∪ (Ioc (2 ^ (m - 1)) (2 ^ m)).filter Nat.Prime := by
    ext n; simp only [mem_filter, mem_range, mem_union, mem_Ioc]
    constructor
    · rintro ⟨h, hp⟩
      by_cases hn : n ≤ 2 ^ (m - 1)
      · exact Or.inl ⟨by omega, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (⟨h, hp⟩ | ⟨⟨_, h⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, hp⟩
  have hdisj : Disjoint ((range (2 ^ (m - 1) + 1)).filter Nat.Prime)
      ((Ioc (2 ^ (m - 1)) (2 ^ m)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [mem_filter, mem_range, mem_Ioc] at ha hb
    omega
  have h1 : Nat.primeCounting (2 ^ m) = ((range (2 ^ m + 1)).filter Nat.Prime).card := by
    simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have h2 : Nat.primeCounting (2 ^ (m - 1)) = ((range (2 ^ (m - 1) + 1)).filter Nat.Prime).card := by
    simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [h1, h2, hsplit, Finset.card_union_of_disjoint hdisj]
  push_cast; ring

/-- The columns add to the full weight: over the classes modulo `q`, the class weights of `n` add
to von Mangoldt's `Λ n`. -/
theorem columns_sum (q : ℕ) [NeZero q] (n : ℕ) :
    ∑ a : ZMod q, vonMangoldt.residueClass a n = vonMangoldt n := by
  rw [Finset.sum_eq_single (n : ZMod q)]
  · simp [vonMangoldt.residueClass]
  · intro b _ hb
    simp [vonMangoldt.residueClass, Set.indicator, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The remainder of step 4, row by row.** Alpöge's `primeRemainder d q z` is the sum over the
dyadic rows `m ≤ M` of the row's weights in the class `1` modulo `q`, less the main term and the
constant. -/
theorem primeRemainder_by_rows (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] (M : ℕ) {z : ℝ}
    (hz : 0 < z) (hzM : ⌊z⌋₊ ≤ 2 ^ M) :
    primeRemainder d q z
      = ∑ m ∈ Icc 1 M, ∑ n ∈ Ioc (2 ^ (m - 1)) (2 ^ m),
          lambdaKResidueClass d q n * (1 / (n : ℝ) - 1 / z)⁺
        - z.log / (Nat.totient q) - (logDerivMean d q 1).re := by
  rw [primeRemainder_eq_sum_posPart hz hzM, ← sum_blocks]
  have hI : Icc 1 (2 ^ M) = insert 1 (Ioc 1 (2 ^ M)) := by
    ext n; simp only [mem_Icc, mem_insert, mem_Ioc]
    have := Nat.one_le_two_pow (n := M)
    omega
  rw [hI, Finset.sum_insert (by simp)]
  have h1 : lambdaKResidueClass d q 1 = 0 := by
    simp [lambdaKResidueClass, vonMangoldt.residueClass, Set.indicator]
  rw [h1]; ring

#print axioms two_marginals
#print axioms row_count
#print axioms columns_sum
#print axioms primeRemainder_by_rows
