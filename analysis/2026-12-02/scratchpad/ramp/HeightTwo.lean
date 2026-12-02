import Mathlib

open PowerSeries Finset

namespace HeightTwo

variable (p : ℕ) [hp : Fact p.Prime]

/-- The radius `p^(1/(p²−1))`. -/
noncomputable def r : ℝ := (p : ℝ) ^ (1 / ((p : ℝ) ^ 2 - 1))

theorem r_pos : 0 < r p := Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _

/-- Weight `k`: the coefficient of `X^a` has `p`-adic size at most `r^(a − k)`. -/
def W (f : PowerSeries ℚ_[p]) (k : ℕ) : Prop :=
  ∀ a : ℕ, ‖PowerSeries.coeff a f‖ ≤ r p ^ ((a : ℝ) - k)

theorem norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p]) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact le_trans (Padic.nonarchimedean _ _)
      (max_le (h i (mem_insert_self i s)) (ih fun j hj => h j (mem_insert_of_mem hj)))

theorem W_mul {f g : PowerSeries ℚ_[p]} {k l : ℕ} (hf : W p f k) (hg : W p g l) :
    W p (f * g) (k + l) := by
  intro a
  rw [PowerSeries.coeff_mul]
  refine norm_sum_le p _ _ _ (Real.rpow_nonneg (r_pos p).le _) fun x hx => ?_
  have hx' : x.1 + x.2 = a := mem_antidiagonal.mp hx
  rw [norm_mul]
  calc ‖PowerSeries.coeff x.1 f‖ * ‖PowerSeries.coeff x.2 g‖
      ≤ r p ^ ((x.1 : ℝ) - k) * r p ^ ((x.2 : ℝ) - l) :=
        mul_le_mul (hf x.1) (hg x.2) (norm_nonneg _) (Real.rpow_nonneg (r_pos p).le _)
    _ = r p ^ ((a : ℝ) - ((k + l : ℕ) : ℝ)) := by
        rw [← Real.rpow_add (r_pos p)]; congr 1; rw [← hx']; push_cast; ring

theorem W_one : W p (1 : PowerSeries ℚ_[p]) 0 := by
  intro a
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp only [norm_zero]; exact Real.rpow_nonneg (r_pos p).le _

theorem W_X : W p (PowerSeries.X : PowerSeries ℚ_[p]) 1 := by
  intro a
  rw [PowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp only [norm_zero]; exact Real.rpow_nonneg (r_pos p).le _

theorem W_pow {f : PowerSeries ℚ_[p]} (hf : W p f 1) (N : ℕ) : W p (f ^ N) N := by
  induction N with
  | zero => simpa using W_one p
  | succ N ih => rw [pow_succ]; exact W_mul p ih hf

theorem W_const_mul {f : PowerSeries ℚ_[p]} {k : ℕ} (c : ℚ_[p])
    (hc : ‖c‖ ≤ r p ^ ((k : ℝ) - 1)) (hf : W p f k) : W p (PowerSeries.C c * f) 1 := by
  intro a
  rw [PowerSeries.coeff_C_mul, norm_mul]
  calc ‖c‖ * ‖PowerSeries.coeff a f‖ ≤ r p ^ ((k : ℝ) - 1) * r p ^ ((a : ℝ) - k) :=
        mul_le_mul hc (hf a) (norm_nonneg _) (Real.rpow_nonneg (r_pos p).le _)
    _ = r p ^ ((a : ℝ) - ((1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add (r_pos p)]; congr 1; push_cast; ring

theorem W_sub {f g : PowerSeries ℚ_[p]} {k : ℕ} (hf : W p f k) (hg : W p g k) :
    W p (f - g) k := by
  intro a
  rw [map_sub, sub_eq_add_neg]
  refine le_trans (Padic.nonarchimedean _ _) (max_le (hf a) ?_)
  rw [norm_neg]; exact hg a

theorem W_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ_[p]) {k : ℕ}
    (h : ∀ i ∈ s, W p (f i) k) : W p (∑ i ∈ s, f i) k := by
  intro a
  rw [map_sum]
  exact norm_sum_le p _ _ _ (Real.rpow_nonneg (r_pos p).le _) fun i hi => h i hi a

/-- The cost of dividing by `p^j` is covered by the weight of a `p^(2j)`-th power. -/
theorem norm_step (j : ℕ) :
    ‖((p : ℚ_[p])⁻¹) ^ j‖ ≤ r p ^ ((((p ^ 2) ^ j : ℕ) : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hq : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
  have hb : 1 + (j : ℝ) * ((p : ℝ) ^ 2 - 1) ≤ ((p : ℝ) ^ 2) ^ j := by
    have := one_add_mul_le_pow (a := (p : ℝ) ^ 2 - 1) (by linarith) j
    rwa [add_sub_cancel] at this
  rw [norm_pow, norm_inv, Padic.norm_p, inv_inv, r, ← Real.rpow_mul hp0.le,
    ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hq]
  push_cast
  linarith

/-- The terms of the logarithm past the first, through `p^(-n)`, at `Y`. -/
noncomputable def T (n : ℕ) (Y : PowerSeries ℚ_[p]) : PowerSeries ℚ_[p] :=
  ∑ j ∈ range n, PowerSeries.C (((p : ℚ_[p])⁻¹) ^ (j + 1)) * Y ^ ((p ^ 2) ^ (j + 1))

/-- **Forward.** The logarithm `X + X^(p²)/p + X^(p⁴)/p² + …` through `p^(-n)`, at `Y`. -/
noncomputable def L (n : ℕ) (Y : PowerSeries ℚ_[p]) : PowerSeries ℚ_[p] :=
  ∑ j ∈ range (n + 1), PowerSeries.C (((p : ℚ_[p])⁻¹) ^ j) * Y ^ ((p ^ 2) ^ j)

/-- **Backward.** The inverse of the logarithm by its fixed-point steps:
`E₀ = X`, `E_{n+1} = X − ∑_{1 ≤ j ≤ n+1} p^(−j) · E_n^(p^(2j))`. -/
noncomputable def E : ℕ → PowerSeries ℚ_[p]
  | 0 => PowerSeries.X
  | n + 1 => PowerSeries.X - T p (n + 1) (E n)

theorem T_succ (n : ℕ) (Y : PowerSeries ℚ_[p]) :
    T p (n + 1) Y = T p n Y
      + PowerSeries.C (((p : ℚ_[p])⁻¹) ^ (n + 1)) * Y ^ ((p ^ 2) ^ (n + 1)) :=
  Finset.sum_range_succ _ _

theorem W_E (n : ℕ) : W p (E p n) 1 := by
  induction n with
  | zero => exact W_X p
  | succ n ih =>
    rw [E, T]
    exact W_sub p (W_X p) (W_sum p _ _ fun j _ =>
      W_const_mul p _ (norm_step p (j + 1)) (W_pow p ih _))

theorem X_dvd_E (n : ℕ) : (PowerSeries.X : PowerSeries ℚ_[p]) ∣ E p n := by
  induction n with
  | zero => exact dvd_refl _
  | succ n ih =>
    rw [E, T]
    exact dvd_sub (dvd_refl _) (Finset.dvd_sum fun j _ =>
      Dvd.dvd.mul_left (dvd_pow ih (pow_pos (pow_pos hp.out.pos 2) _).ne') _)

theorem dvd_pow_sub_pow {a b : PowerSeries ℚ_[p]} {k N : ℕ}
    (hab : (PowerSeries.X : PowerSeries ℚ_[p]) ^ k ∣ a - b)
    (ha : (PowerSeries.X : PowerSeries ℚ_[p]) ∣ a) (hb : (PowerSeries.X : PowerSeries ℚ_[p]) ∣ b)
    (hN : 2 ≤ N) : (PowerSeries.X : PowerSeries ℚ_[p]) ^ (k + 1) ∣ a ^ N - b ^ N := by
  rw [← geom_sum₂_mul, pow_succ']
  refine mul_dvd_mul (Finset.dvd_sum fun i hi => ?_) hab
  rw [mem_range] at hi
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; exact Dvd.dvd.mul_left (dvd_pow hb (by omega)) _
  · exact Dvd.dvd.mul_right (dvd_pow ha (by omega)) _

theorem two_le_q (j : ℕ) : 2 ≤ (p ^ 2) ^ (j + 1) := by
  have h2 : 2 ≤ p := hp.out.two_le
  have h4 : 2 ≤ p ^ 2 := by nlinarith
  calc 2 ≤ p ^ 2 := h4
    _ = (p ^ 2) ^ 1 := (pow_one _).symm
    _ ≤ (p ^ 2) ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem le_q (n : ℕ) : n ≤ (p ^ 2) ^ n := by
  have h2 : 2 ≤ p := hp.out.two_le
  have h4 : 1 < p ^ 2 := by nlinarith
  exact (Nat.lt_pow_self h4).le

/-- The steps agree to higher and higher degree. -/
theorem X_pow_dvd_E_sub (n : ℕ) :
    (PowerSeries.X : PowerSeries ℚ_[p]) ^ (n + 1) ∣ E p (n + 1) - E p n := by
  induction n with
  | zero =>
    have h : E p 1 - E p 0 = -(T p 1 (PowerSeries.X)) := by
      show (PowerSeries.X - T p 1 (PowerSeries.X)) - PowerSeries.X = _
      ring
    rw [h, pow_one, dvd_neg, T]
    exact Finset.dvd_sum fun j _ =>
      Dvd.dvd.mul_left (dvd_pow_self _ (pow_pos (pow_pos hp.out.pos 2) _).ne') _
  | succ n ih =>
    have key : E p (n + 1 + 1) - E p (n + 1)
        = -(T p (n + 1) (E p (n + 1)) - T p (n + 1) (E p n))
          - PowerSeries.C (((p : ℚ_[p])⁻¹) ^ (n + 1 + 1))
            * (E p (n + 1)) ^ ((p ^ 2) ^ (n + 1 + 1)) := by
      show (PowerSeries.X - T p (n + 1 + 1) (E p (n + 1)))
          - (PowerSeries.X - T p (n + 1) (E p n)) = _
      rw [T_succ p (n + 1) (E p (n + 1))]; ring
    rw [key]
    refine dvd_sub (dvd_neg.mpr ?_) ?_
    · rw [T, T, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun j _ => ?_
      rw [← mul_sub]
      exact Dvd.dvd.mul_left
        (dvd_pow_sub_pow p ih (X_dvd_E p (n + 1)) (X_dvd_E p n) (two_le_q p j)) _
    · exact Dvd.dvd.mul_left (dvd_trans (pow_dvd_pow _ (le_q p (n + 1 + 1)))
        (pow_dvd_pow_of_dvd (X_dvd_E p (n + 1)) _)) _

/-- **Backward undoes forward.** The logarithm through `p^(-n)`, at the `n`-th step of its
inverse, is `X` up to degree `n`. -/
theorem X_pow_dvd_L_E_sub (n : ℕ) :
    (PowerSeries.X : PowerSeries ℚ_[p]) ^ (n + 1) ∣ L p n (E p n) - PowerSeries.X := by
  have hL : L p n (E p n) = T p n (E p n) + E p n := by
    rw [L, Finset.sum_range_succ', T]; simp
  have key : L p n (E p n) - PowerSeries.X = (E p n - E p (n + 1))
      - PowerSeries.C (((p : ℚ_[p])⁻¹) ^ (n + 1)) * (E p n) ^ ((p ^ 2) ^ (n + 1)) := by
    show _ = (E p n - (PowerSeries.X - T p (n + 1) (E p n))) - _
    rw [hL, T_succ]; ring
  rw [key]
  refine dvd_sub ?_ ?_
  · rw [← dvd_neg, neg_sub]; exact X_pow_dvd_E_sub p n
  · exact Dvd.dvd.mul_left (dvd_trans (pow_dvd_pow _ (le_q p (n + 1)))
      (pow_dvd_pow_of_dvd (X_dvd_E p n) _)) _

/-- The same, coefficient by coefficient. -/
theorem coeff_L_E (n a : ℕ) (ha : a ≤ n) :
    PowerSeries.coeff a (L p n (E p n)) = PowerSeries.coeff a (PowerSeries.X : PowerSeries ℚ_[p]) := by
  have h := (PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_L_E_sub p n)) a (by omega)
  rw [map_sub, sub_eq_zero] at h
  exact h

/-- **The inverse of the height-two logarithm.** Every coefficient of every step has `p`-adic
size at most `p^((a − 1)/(p² − 1))`. -/
theorem norm_coeff_E_le (n a : ℕ) :
    ‖PowerSeries.coeff a (E p n)‖ ≤ (p : ℝ) ^ (((a : ℝ) - 1) / ((p : ℝ) ^ 2 - 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h := W_E p n a
  rw [r, ← Real.rpow_mul hp0.le] at h
  convert h using 2
  push_cast; ring

/-- **The gain at the prime.** `a!` times the coefficient of `X^a`: its `p`-adic size is at most
`p^((a − 1)/(p² − 1) − v_p(a!))`. -/
theorem norm_factorial_mul_coeff_E_le (n a : ℕ) :
    ‖((a.factorial : ℕ) : ℚ_[p]) * PowerSeries.coeff a (E p n)‖
      ≤ (p : ℝ) ^ (((a : ℝ) - 1) / ((p : ℝ) ^ 2 - 1) - (padicValNat p a.factorial : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hfac : ‖((a.factorial : ℕ) : ℚ_[p])‖ = ((p : ℝ) ^ (padicValNat p a.factorial : ℝ))⁻¹ := by
    have h1 : ((a.factorial : ℕ) : ℚ_[p]) = (((a.factorial : ℕ) : ℚ) : ℚ_[p]) := by push_cast; rfl
    have hv : padicValRat p ((a.factorial : ℕ) : ℚ) = ((padicValNat p a.factorial : ℕ) : ℤ) :=
      padicValRat.of_nat
    rw [h1, Padic.eq_padicNorm,
      padicNorm.eq_zpow_of_nonzero (by exact_mod_cast a.factorial_ne_zero)]
    push_cast
    rw [zpow_neg, hv, zpow_natCast, Real.rpow_natCast]
  rw [norm_mul, hfac, Real.rpow_sub hp0, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_coeff_E_le p n a) (Real.rpow_nonneg hp0.le _)

/-- Rows `1 … 2K` of a table, taken in pairs: odd depth, then even depth. -/
theorem sum_Ico_pairs (f : ℕ → ℕ) (K : ℕ) :
    ∑ i ∈ Ico 1 (2 * K + 1), f i = ∑ j ∈ range K, (f (2 * j + 1) + f (2 * j + 2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 1 + 1 by ring,
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih,
      Finset.sum_range_succ]
    ring_nf

theorem even_rows_split (q K a : ℕ) :
    ∑ j ∈ range (K + 1), a / q ^ (j + 1) = a / q + ∑ j ∈ range K, (a / q) / q ^ (j + 1) := by
  rw [Finset.sum_range_succ', zero_add, pow_one, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.div_div_eq_div_mul, pow_succ' q (j + 1)]

/-- **The integers' part, from above.** The rows at even depth, `a / q + a / q² + …`, times
`q − 1`, stay at least one below `a`. -/
theorem even_rows_le (q : ℕ) (hq : 2 ≤ q) (K a : ℕ) (ha : 1 ≤ a) :
    (q - 1) * ∑ j ∈ range K, a / q ^ (j + 1) + 1 ≤ a := by
  induction K generalizing a with
  | zero => simpa using ha
  | succ K ih =>
    rw [even_rows_split]
    have hmul : q * (a / q) ≤ a := Nat.mul_div_le a q
    rcases Nat.eq_zero_or_pos (a / q) with h0 | hpos
    · simpa [h0] using ha
    · have := ih (a / q) hpos
      obtain ⟨c, rfl⟩ : ∃ c, q = c + 2 := ⟨q - 2, by omega⟩
      have e : (c + 2 - 1) = c + 1 := by omega
      rw [e] at this ⊢
      nlinarith

/-- **The integers' part, from below.** With `a < q^K`, the same rows times `q − 1` fall short
of `a` by at most `(q − 1) K + 1`: one digit of `a` in base `q` for each depth. -/
theorem even_rows_ge (q : ℕ) (hq : 2 ≤ q) (K a : ℕ) (hK : a < q ^ K) :
    a ≤ (q - 1) * ∑ j ∈ range K, a / q ^ (j + 1) + (q - 1) * K + 1 := by
  induction K generalizing a with
  | zero => simp at hK; omega
  | succ K ih =>
    rw [even_rows_split]
    have hlt : a / q < q ^ K := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hK)
    have := ih (a / q) hlt
    have h1 := Nat.div_add_mod a q
    have h2 := Nat.mod_lt a (by omega : q > 0)
    obtain ⟨c, rfl⟩ : ∃ c, q = c + 2 := ⟨q - 2, by omega⟩
    have e : (c + 2 - 1) = c + 1 := by omega
    rw [e] at this ⊢
    nlinarith

/-- The rows at odd depth of the table of `a`: `a / p + a / p³ + a / p⁵ + …`. -/
def oddRows (a : ℕ) : ℕ := ∑ j ∈ range a, a / p ^ (2 * j + 1)

/-- The exponent of `p` in `a!` is the odd rows plus the even rows. -/
theorem padicValNat_factorial_split (a : ℕ) :
    padicValNat p a.factorial = oddRows p a + ∑ j ∈ range a, a / (p ^ 2) ^ (j + 1) := by
  have hlog : Nat.log p a < 2 * a + 1 := by
    have := Nat.log_le_self p a; omega
  rw [padicValNat_factorial hlog, sum_Ico_pairs, Finset.sum_add_distrib, oddRows]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul]; congr 2

/-- **The gain is the odd rows, up to the digits of `a`.** `a!` times the coefficient of `X^a`
in the inverse of the logarithm is divisible by `p` to the sum of the odd rows of `a`, less
the number of digits of `a` in base `p²`. -/
theorem norm_factorial_mul_coeff_E_le_oddRows (n a : ℕ) (ha : 1 ≤ a) :
    ‖((a.factorial : ℕ) : ℚ_[p]) * PowerSeries.coeff a (E p n)‖
      ≤ (p : ℝ) ^ (((Nat.log (p ^ 2) a + 1 : ℕ) : ℝ) - (oddRows p a : ℝ)) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have h2 : 2 ≤ p := hp.out.two_le
  have hq : 2 ≤ p ^ 2 := by nlinarith
  refine le_trans (norm_factorial_mul_coeff_E_le p n a)
    (Real.rpow_le_rpow_of_exponent_le hp1 ?_)
  set K := Nat.log (p ^ 2) a + 1 with hKdef
  have hKa : K ≤ a := by
    have := Nat.log_lt_self (p ^ 2) (by omega : a ≠ 0); omega
  have hlow := even_rows_ge (p ^ 2) hq K a (Nat.lt_pow_succ_log_self (by omega) a)
  have hmono : ∑ j ∈ range K, a / (p ^ 2) ^ (j + 1) ≤ ∑ j ∈ range a, a / (p ^ 2) ^ (j + 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hKa)
  have hsplit := padicValNat_factorial_split p a
  set Ev := ∑ j ∈ range a, a / (p ^ 2) ^ (j + 1) with hEv
  have hnat : a ≤ (p ^ 2 - 1) * Ev + (p ^ 2 - 1) * K + 1 :=
    le_trans hlow (by gcongr)
  have hR : (a : ℝ) ≤ ((p : ℝ) ^ 2 - 1) * (Ev : ℝ) + ((p : ℝ) ^ 2 - 1) * (K : ℝ) + 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ p ^ 2)] at h
    exact h
  have hden : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hq
    linarith
  have hdiv : ((a : ℝ) - 1) / ((p : ℝ) ^ 2 - 1) ≤ (Ev : ℝ) + (K : ℝ) := by
    rw [div_le_iff₀ hden]; linarith
  have hvR : (padicValNat p a.factorial : ℝ) = (oddRows p a : ℝ) + (Ev : ℝ) := by
    exact_mod_cast hsplit
  rw [hvR]; linarith

/-- **The inverse of the height-two logarithm.** Every coefficient of every step has `p`-adic
size at most `p^((a − 1)/(p² − 1))`. -/
theorem norm_coeff_le_of_W {f : PowerSeries ℚ_[p]} (hf : W p f 1) (a : ℕ) :
    ‖PowerSeries.coeff a f‖ ≤ (p : ℝ) ^ (((a : ℝ) - 1) / ((p : ℝ) ^ 2 - 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h := hf a
  rw [r, ← Real.rpow_mul hp0.le] at h
  convert h using 2
  push_cast; ring

/-- **The gain at the prime.** `a!` times the coefficient of `X^a`: its `p`-adic size is at most
`p^((a − 1)/(p² − 1) − v_p(a!))`. -/
theorem norm_factorial_mul_coeff_le_of_W {f : PowerSeries ℚ_[p]} (hf : W p f 1) (a : ℕ) :
    ‖((a.factorial : ℕ) : ℚ_[p]) * PowerSeries.coeff a f‖
      ≤ (p : ℝ) ^ (((a : ℝ) - 1) / ((p : ℝ) ^ 2 - 1) - (padicValNat p a.factorial : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hfac : ‖((a.factorial : ℕ) : ℚ_[p])‖ = ((p : ℝ) ^ (padicValNat p a.factorial : ℝ))⁻¹ := by
    have h1 : ((a.factorial : ℕ) : ℚ_[p]) = (((a.factorial : ℕ) : ℚ) : ℚ_[p]) := by push_cast; rfl
    have hv : padicValRat p ((a.factorial : ℕ) : ℚ) = ((padicValNat p a.factorial : ℕ) : ℤ) :=
      padicValRat.of_nat
    rw [h1, Padic.eq_padicNorm,
      padicNorm.eq_zpow_of_nonzero (by exact_mod_cast a.factorial_ne_zero)]
    push_cast
    rw [zpow_neg, hv, zpow_natCast, Real.rpow_natCast]
  rw [norm_mul, hfac, Real.rpow_sub hp0, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_coeff_le_of_W p hf a) (Real.rpow_nonneg hp0.le _)

/-- **The gain is the odd rows, up to the digits of `a`.** `a!` times the coefficient of `X^a`
in the inverse of the logarithm is divisible by `p` to the sum of the odd rows of `a`, less
the number of digits of `a` in base `p²`. -/
theorem norm_factorial_mul_coeff_le_oddRows_of_W {f : PowerSeries ℚ_[p]} (hf : W p f 1) (a : ℕ) (ha : 1 ≤ a) :
    ‖((a.factorial : ℕ) : ℚ_[p]) * PowerSeries.coeff a f‖
      ≤ (p : ℝ) ^ (((Nat.log (p ^ 2) a + 1 : ℕ) : ℝ) - (oddRows p a : ℝ)) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have h2 : 2 ≤ p := hp.out.two_le
  have hq : 2 ≤ p ^ 2 := by nlinarith
  refine le_trans (norm_factorial_mul_coeff_le_of_W p hf a)
    (Real.rpow_le_rpow_of_exponent_le hp1 ?_)
  set K := Nat.log (p ^ 2) a + 1 with hKdef
  have hKa : K ≤ a := by
    have := Nat.log_lt_self (p ^ 2) (by omega : a ≠ 0); omega
  have hlow := even_rows_ge (p ^ 2) hq K a (Nat.lt_pow_succ_log_self (by omega) a)
  have hmono : ∑ j ∈ range K, a / (p ^ 2) ^ (j + 1) ≤ ∑ j ∈ range a, a / (p ^ 2) ^ (j + 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hKa)
  have hsplit := padicValNat_factorial_split p a
  set Ev := ∑ j ∈ range a, a / (p ^ 2) ^ (j + 1) with hEv
  have hnat : a ≤ (p ^ 2 - 1) * Ev + (p ^ 2 - 1) * K + 1 :=
    le_trans hlow (by gcongr)
  have hR : (a : ℝ) ≤ ((p : ℝ) ^ 2 - 1) * (Ev : ℝ) + ((p : ℝ) ^ 2 - 1) * (K : ℝ) + 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ p ^ 2)] at h
    exact h
  have hden : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hq
    linarith
  have hdiv : ((a : ℝ) - 1) / ((p : ℝ) ^ 2 - 1) ≤ (Ev : ℝ) + (K : ℝ) := by
    rw [div_le_iff₀ hden]; linarith
  have hvR : (padicValNat p a.factorial : ℝ) = (oddRows p a : ℝ) + (Ev : ℝ) := by
    exact_mod_cast hsplit
  rw [hvR]; linarith

theorem one_le_r : 1 ≤ r p := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  exact Real.one_le_rpow hp1 (by apply div_nonneg zero_le_one; nlinarith)

/-- Any series with `p`-integral coefficients and no constant term, written in the backward
coordinate `E`, has the weights of `E` itself. -/
theorem W_comp (n N : ℕ) (c : ℕ → ℚ_[p]) (hc : ∀ k, ‖c k‖ ≤ 1) :
    W p (∑ k ∈ range N, PowerSeries.C (c k) * (E p n) ^ (k + 1)) 1 := by
  refine W_sum p _ _ fun k _ => W_const_mul p _ ?_ (W_pow p (W_E p n) (k + 1))
  have e : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
  rw [e]
  exact le_trans (hc k) (Real.one_le_rpow (one_le_r p) (Nat.cast_nonneg k))

/-- **Every integral function, differentiated in the logarithm's coordinate, carries the odd
rows.** Let `F = ∑ c_k t^(k+1)` have `p`-integral coefficients. Its `a`-th derivative at `0` in
the coordinate `u`, where `t = E(u)`, is divisible by `p` to the odd rows of `a`, less the
number of digits of `a` in base `p²`. -/
theorem norm_factorial_mul_coeff_comp_le_oddRows (n N : ℕ) (c : ℕ → ℚ_[p]) (hc : ∀ k, ‖c k‖ ≤ 1)
    (a : ℕ) (ha : 1 ≤ a) :
    ‖((a.factorial : ℕ) : ℚ_[p])
        * PowerSeries.coeff a (∑ k ∈ range N, PowerSeries.C (c k) * (E p n) ^ (k + 1))‖
      ≤ (p : ℝ) ^ (((Nat.log (p ^ 2) a + 1 : ℕ) : ℝ) - (oddRows p a : ℝ)) :=
  norm_factorial_mul_coeff_le_oddRows_of_W p (W_comp p n N c hc) a ha

end HeightTwo

#print axioms HeightTwo.norm_coeff_E_le
#print axioms HeightTwo.norm_factorial_mul_coeff_E_le
#print axioms HeightTwo.coeff_L_E
#print axioms HeightTwo.norm_factorial_mul_coeff_E_le_oddRows
#print axioms HeightTwo.norm_factorial_mul_coeff_comp_le_oddRows
