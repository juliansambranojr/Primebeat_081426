import Mathlib
import Stage3.TablePort.Construction

open Finset Construction

/-- The difference table is additive over a finite family of rows. -/
theorem tableFrom_sum {ι : Type*} (I : Finset ι) (R : ι → ℤ → ℤ) (d : ℕ) :
    ∀ r : ℤ, tableFrom (fun r => ∑ i ∈ I, R i r) r d = ∑ i ∈ I, tableFrom (R i) r d := by
  induction d with
  | zero => intro r; rfl
  | succ d ih =>
    intro r
    show tableFrom (fun r => ∑ i ∈ I, R i r) r d - tableFrom (fun r => ∑ i ∈ I, R i r) (r - 1) d
      = ∑ i ∈ I, (tableFrom (R i) r d - tableFrom (R i) (r - 1) d)
    rw [ih r, ih (r - 1), Finset.sum_sub_distrib]

/-- The table's depth-0 row: the primes in the block `(2^(r-1), 2^r]`. -/
def primeRow (r : ℤ) : ℤ :=
  if 1 ≤ r then (((Ioc (2 ^ (r.toNat - 1)) (2 ^ r.toNat)).filter Nat.Prime).card : ℤ) else 0

/-- The same row for one cell: the primes of the block that the labelling `κ` puts in cell `i`. -/
def cellRow {ι : Type*} [DecidableEq ι] (κ : ℕ → ι) (i : ι) (r : ℤ) : ℤ :=
  if 1 ≤ r then
    ((((Ioc (2 ^ (r.toNat - 1)) (2 ^ r.toNat)).filter Nat.Prime).filter (fun n => κ n = i)).card : ℤ)
  else 0

/-- **The table is the sum of the cells' tables, at every depth.** -/
theorem table_is_sum_of_cells {ι : Type*} [DecidableEq ι] (κ : ℕ → ι) (I : Finset ι)
    (hI : ∀ n, κ n ∈ I) (r : ℤ) (d : ℕ) :
    tableFrom primeRow r d = ∑ i ∈ I, tableFrom (cellRow κ i) r d := by
  have hrow : primeRow = fun r => ∑ i ∈ I, cellRow κ i r := by
    funext r
    unfold primeRow cellRow
    by_cases h : 1 ≤ r
    · simp only [h, ite_true]
      rw [Finset.card_eq_sum_card_fiberwise (f := κ) (t := I) (fun n _ => hI n)]
      push_cast; rfl
    · simp [h]
  rw [hrow]
  exact tableFrom_sum I (fun i => cellRow κ i) d r

/-- Alpöge's cell of a number: its quadratic symbol modulo `q` (the row) and its class modulo `Q`
up to sign (the column). -/
def alpCell (q : ℕ) [Fact q.Prime] (Q : ℕ) (n : ℕ) : ℤ × ℕ :=
  (legendreSym q n, min (n % Q) (Q - n % Q))

theorem alpCell_mem (q : ℕ) [Fact q.Prime] (Q : ℕ) (n : ℕ) :
    alpCell q Q n ∈ ({-1, 0, 1} : Finset ℤ) ×ˢ range (Q + 1) := by
  unfold alpCell
  rw [Finset.mem_product]
  refine ⟨?_, ?_⟩
  · have h := quadraticChar_isQuadratic (ZMod q) (((n : ℕ) : ℤ) : ZMod q)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    show quadraticChar (ZMod q) (((n : ℕ) : ℤ) : ZMod q) = -1 ∨
      quadraticChar (ZMod q) (((n : ℕ) : ℤ) : ZMod q) = 0 ∨
      quadraticChar (ZMod q) (((n : ℕ) : ℤ) : ZMod q) = 1
    tauto
  · rw [mem_range]
    have : min (n % Q) (Q - n % Q) ≤ Q - n % Q := min_le_right _ _
    omega

/-- **Julian's table from Alpöge's cells.** Every cell of the dyadic prime table, at every depth, is
the sum over Alpöge's cells (symbol modulo `q`, class modulo `Q` up to sign) of the same difference
table built on the primes of that cell. -/
theorem julian_table_from_alpoge_cells (q : ℕ) [Fact q.Prime] (Q : ℕ) (r : ℤ) (d : ℕ) :
    tableFrom primeRow r d
      = ∑ i ∈ ({-1, 0, 1} : Finset ℤ) ×ˢ range (Q + 1), tableFrom (cellRow (alpCell q Q) i) r d :=
  table_is_sum_of_cells (alpCell q Q) _ (alpCell_mem q Q) r d

/-- The row of an odd number is its number of binary digits. -/
theorem row_eq_size (n m : ℕ) (hn : n % 2 = 1) (h3 : 3 ≤ n) (hm : 1 ≤ m) :
    (2 ^ (m - 1) < n ∧ n ≤ 2 ^ m) ↔ Nat.size n = m := by
  have hne : ∀ k, n ≠ 2 ^ k := by
    intro k h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at h; omega
    · have : 2 ∣ n := h ▸ dvd_pow_self 2 (by omega)
      omega
  have h1 : Nat.size n ≤ m ↔ n < 2 ^ m := Nat.size_le
  have h2 : m - 1 < Nat.size n ↔ 2 ^ (m - 1) ≤ n := Nat.lt_size
  have a := hne m
  have b := hne (m - 1)
  constructor
  · rintro ⟨hlo, hhi⟩
    have := h1.mpr (by omega)
    have := h2.mpr (by omega)
    omega
  · intro hs
    have := h1.mp (by omega)
    have := h2.mp (by omega)
    omega

#print axioms julian_table_from_alpoge_cells
#print axioms row_eq_size
