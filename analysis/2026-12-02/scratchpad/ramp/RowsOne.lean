import New.Reduction.Zeros.PrimeNumberTheorem
import New.Reduction.Zeros.Criterion

open New Finset ArithmeticFunction Filter

namespace RowsBound

variable (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]

/-- The weighted count of the cell `1` modulo `q`, up to `N`: the sum of the dyadic rows' weights. -/
noncomputable def Psi (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, lambdaKResidueClass d q n

/-- The remainder at a natural number, with no positive parts. -/
theorem at_nat (N : ℕ) (hN : 1 ≤ N) :
    primeRemainder d q (N : ℝ)
      = ∑ n ∈ Icc 1 N, lambdaKResidueClass d q n * (1 / (n : ℝ) - 1 / (N : ℝ))
        - Real.log N / (Nat.totient q) - (logDerivMean d q 1).re := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [primeRemainder_eq_sum_posPart hNpos (le_of_eq (Nat.floor_natCast N))]
  congr 2
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [mem_Icc] at hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
  have hle : (n : ℝ) ≤ N := by exact_mod_cast hn.2
  rw [posPart_eq_self.mpr (sub_nonneg.mpr (one_div_le_one_div_of_le hn0 hle))]

/-- One step along the integers: the remainder moves by the count at `N` over `N (N + 1)`, less
the step of the logarithm. -/
theorem step (N : ℕ) (hN : 1 ≤ N) :
    primeRemainder d q ((N + 1 : ℕ) : ℝ) - primeRemainder d q (N : ℝ)
      = Psi d q N * (1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ))
        - (Real.log ((N + 1 : ℕ) : ℝ) - Real.log N) / (Nat.totient q) := by
  rw [at_nat d q (N + 1) (by omega), at_nat d q N hN, Finset.sum_Icc_succ_top (by omega)]
  have htop : lambdaKResidueClass d q (N + 1)
      * (1 / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) = 0 := by rw [sub_self, mul_zero]
  rw [htop, add_zero]
  have hsum : ∑ n ∈ Icc 1 N, lambdaKResidueClass d q n * (1 / (n : ℝ) - 1 / ((N + 1 : ℕ) : ℝ))
      - ∑ n ∈ Icc 1 N, lambdaKResidueClass d q n * (1 / (n : ℝ) - 1 / (N : ℝ))
      = Psi d q N * (1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) := by
    rw [← Finset.sum_sub_distrib, Psi, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [sub_div]; linarith [hsum]

/-- The size of one step, from the count's bound at `N`. -/
theorem abs_step_le (C s : ℝ) (hC : 0 ≤ C) (hs0 : 0 < s) (hs1 : s ≤ 1) (N : ℕ) (hN : 1 ≤ N)
    (hE : |Psi d q N - (N : ℝ) / (Nat.totient q)| ≤ C * (N : ℝ) ^ (1 - s)) :
    |primeRemainder d q ((N + 1 : ℕ) : ℝ) - primeRemainder d q (N : ℝ)|
      ≤ (C + 1) / s * (((N : ℝ) ^ s)⁻¹ - ((((N + 1 : ℕ) : ℝ)) ^ s)⁻¹) := by
  set a : ℝ := (N : ℝ) with ha
  set b : ℝ := ((N + 1 : ℕ) : ℝ) with hb
  have hab : b = a + 1 := by rw [hb, ha]; push_cast; ring
  have ha1 : (1 : ℝ) ≤ a := by rw [ha]; exact_mod_cast hN
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  set φ : ℝ := (Nat.totient q : ℝ) with hφ
  have hφ1 : (1 : ℝ) ≤ φ := by
    rw [hφ]; exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφ0 : 0 < φ := by linarith
  set E : ℝ := Psi d q N - a / φ with hEdef
  -- the logarithm's step lies between 1/b and 1/a
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb0.ne' ha0.ne').symm
  have hL1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have hL2 : 1 - (b / a)⁻¹ ≤ Real.log (b / a) := Real.one_sub_inv_le_log_of_pos (div_pos hb0 ha0)
  have hba : b / a - 1 = 1 / a := by rw [hab]; field_simp; ring
  have hab' : 1 - (b / a)⁻¹ = 1 / b := by rw [hab]; field_simp; ring
  have hgap : 1 / a - 1 / b = 1 / (a * b) := by rw [hab]; field_simp; ring
  rw [step d q N hN]
  have hrew : Psi d q N * (1 / a - 1 / b) - (Real.log b - Real.log a) / φ
      = E * (1 / (a * b)) + (1 / φ) * (1 / b - Real.log (b / a)) := by
    rw [hlog, hEdef, ← hgap]
    have : a * (1 / a - 1 / b) = 1 / b := by rw [hab]; field_simp; ring
    field_simp
    rw [hab]; field_simp; ring
  rw [hrew]
  have habs2 : |1 / b - Real.log (b / a)| ≤ 1 / (a * b) := by
    rw [abs_le]; constructor <;> linarith
  have hpow1 : (1 : ℝ) ≤ a ^ (1 - s) := Real.one_le_rpow ha1 (by linarith)
  have hABpos : 0 < 1 / (a * b) := by positivity
  have h1 : |E * (1 / (a * b)) + (1 / φ) * (1 / b - Real.log (b / a))|
      ≤ (C + 1) * a ^ (1 - s) * (1 / (a * b)) := by
    have t1 : |E * (1 / (a * b))| ≤ C * a ^ (1 - s) * (1 / (a * b)) := by
      rw [abs_mul, abs_of_pos hABpos]
      exact mul_le_mul_of_nonneg_right hE hABpos.le
    have t2 : |(1 / φ) * (1 / b - Real.log (b / a))| ≤ a ^ (1 - s) * (1 / (a * b)) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / φ)]
      have : 1 / φ ≤ 1 := by rw [div_le_one hφ0]; exact hφ1
      calc 1 / φ * |1 / b - Real.log (b / a)| ≤ 1 * (1 / (a * b)) :=
            mul_le_mul this habs2 (abs_nonneg _) zero_le_one
        _ ≤ a ^ (1 - s) * (1 / (a * b)) := mul_le_mul_of_nonneg_right hpow1 hABpos.le
    calc _ ≤ |E * (1 / (a * b))| + |(1 / φ) * (1 / b - Real.log (b / a))| := abs_add_le _ _
      _ ≤ _ := by linarith
  -- Bernoulli: (a/b)^s ≤ 1 - s/b
  have has : 0 < a ^ s := Real.rpow_pos_of_pos ha0 s
  have hbs : 0 < b ^ s := Real.rpow_pos_of_pos hb0 s
  have hbern : (a / b) ^ s ≤ 1 - s / b := by
    have h := rpow_one_add_le_one_add_mul_self (s := -(1 / b)) (by
      have : 1 / b ≤ 1 := by rw [div_le_one hb0]; linarith
      linarith) hs0.le hs1
    have e : 1 + -(1 / b) = a / b := by rw [hab]; field_simp; ring
    rw [e] at h
    have e2 : 1 + s * -(1 / b) = 1 - s / b := by ring
    linarith [e2 ▸ h]
  have hdiv : (a / b) ^ s = a ^ s / b ^ s := Real.div_rpow ha0.le hb0.le s
  have hkey : s * ((a ^ s)⁻¹ / b) ≤ (a ^ s)⁻¹ - (b ^ s)⁻¹ := by
    rw [hdiv] at hbern
    have h2 : (b ^ s)⁻¹ ≤ (a ^ s)⁻¹ * (1 - s / b) := by
      have := div_le_div_of_nonneg_right hbern has.le
      have e3 : a ^ s / b ^ s / a ^ s = (b ^ s)⁻¹ := by field_simp
      have e4 : (1 - s / b) / a ^ s = (a ^ s)⁻¹ * (1 - s / b) := by ring
      rw [e3, e4] at this; exact this
    have e5 : (a ^ s)⁻¹ * (1 - s / b) = (a ^ s)⁻¹ - s * ((a ^ s)⁻¹ / b) := by ring
    linarith
  have hsplit : a ^ (1 - s) * (1 / (a * b)) = (a ^ s)⁻¹ / b := by
    rw [Real.rpow_sub ha0, Real.rpow_one]; field_simp
  calc _ ≤ (C + 1) * a ^ (1 - s) * (1 / (a * b)) := h1
    _ = (C + 1) * ((a ^ s)⁻¹ / b) := by rw [mul_assoc, hsplit]
    _ = (C + 1) / s * (s * ((a ^ s)⁻¹ / b)) := by field_simp
    _ ≤ (C + 1) / s * ((a ^ s)⁻¹ - (b ^ s)⁻¹) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)

/-- The steps add up: from `N` to `N + k`. -/
theorem abs_telescope_le (C s : ℝ) (hC : 0 ≤ C) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hE : ∀ n : ℕ, 1 ≤ n → |Psi d q n - (n : ℝ) / (Nat.totient q)| ≤ C * (n : ℝ) ^ (1 - s))
    (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    |primeRemainder d q ((N + k : ℕ) : ℝ) - primeRemainder d q (N : ℝ)|
      ≤ (C + 1) / s * (((N : ℝ) ^ s)⁻¹ - ((((N + k : ℕ) : ℝ)) ^ s)⁻¹) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := abs_step_le d q C s hC hs0 hs1 (N + k) (by omega) (hE (N + k) (by omega))
    have htri : |primeRemainder d q ((N + (k + 1) : ℕ) : ℝ) - primeRemainder d q (N : ℝ)|
        ≤ |primeRemainder d q ((N + k + 1 : ℕ) : ℝ) - primeRemainder d q ((N + k : ℕ) : ℝ)|
          + |primeRemainder d q ((N + k : ℕ) : ℝ) - primeRemainder d q (N : ℝ)| := by
      have : primeRemainder d q ((N + (k + 1) : ℕ) : ℝ) - primeRemainder d q (N : ℝ)
          = (primeRemainder d q ((N + k + 1 : ℕ) : ℝ) - primeRemainder d q ((N + k : ℕ) : ℝ))
            + (primeRemainder d q ((N + k : ℕ) : ℝ) - primeRemainder d q (N : ℝ)) := by
        rw [show N + (k + 1) = N + k + 1 by ring]; ring
      rw [this]; exact abs_add_le _ _
    have e : (N + (k + 1) : ℕ) = N + k + 1 := by ring
    rw [e] at htri ⊢
    have hK : 0 ≤ (C + 1) / s := by positivity
    nlinarith [hstep, ih, htri, hK]

/-- **From the count's bound to the remainder's bound.** Let `d` be an odd prime and `q` prime to
`d`. If the weighted count of the cell `1` modulo `q` stays within `C · n^(1-s)` of `n / φ(q)` at
every `n ≥ 1`, with `0 < s ≤ 1`, then the remainder at every natural `N ≥ 1` is at most
`(C + 1) / s · N^(-s)` in size. -/
theorem abs_primeRemainder_nat_le (hd : d ≠ 2) (h_cop : q.Coprime d) (C s : ℝ) (hC : 0 ≤ C)
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hE : ∀ n : ℕ, 1 ≤ n → |Psi d q n - (n : ℝ) / (Nat.totient q)| ≤ C * (n : ℝ) ^ (1 - s))
    (N : ℕ) (hN : 1 ≤ N) :
    |primeRemainder d q (N : ℝ)| ≤ (C + 1) / s * ((N : ℝ) ^ s)⁻¹ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev := eventually_abs_primeRemainder_le (d := d) (q := q) hd h_cop 1
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp hev
  set T : ℝ := max y₀ (Real.exp (1 / ε)) with hT
  obtain ⟨k, hk⟩ := exists_nat_ge T
  have hbig : T ≤ ((N + k : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have h1 := hy₀ _ (le_trans (le_max_left _ _) hbig)
  have hexp : Real.exp (1 / ε) ≤ ((N + k : ℕ) : ℝ) := le_trans (le_max_right _ _) hbig
  have hlog : 1 / ε ≤ Real.log ((N + k : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hexp)]; exact hexp
  have hsmall : 1 / Real.log ((N + k : ℕ) : ℝ) ^ 1 ≤ ε := by
    rw [pow_one]
    have hpos : 0 < 1 / ε := by positivity
    calc 1 / Real.log ((N + k : ℕ) : ℝ) ≤ 1 / (1 / ε) := one_div_le_one_div_of_le hpos hlog
      _ = ε := by field_simp
  have htel := abs_telescope_le d q C s hC hs0 hs1 hE N hN k
  have hposk : 0 ≤ ((((N + k : ℕ) : ℝ)) ^ s)⁻¹ := by positivity
  have hK : 0 ≤ (C + 1) / s := by positivity
  have htri : |primeRemainder d q (N : ℝ)|
      ≤ |primeRemainder d q ((N + k : ℕ) : ℝ) - primeRemainder d q (N : ℝ)|
        + |primeRemainder d q ((N + k : ℕ) : ℝ)| := by
    have : primeRemainder d q (N : ℝ)
        = -(primeRemainder d q ((N + k : ℕ) : ℝ) - primeRemainder d q (N : ℝ))
          + primeRemainder d q ((N + k : ℕ) : ℝ) := by ring
    calc |primeRemainder d q (N : ℝ)| = |-(primeRemainder d q ((N + k : ℕ) : ℝ)
            - primeRemainder d q (N : ℝ)) + primeRemainder d q ((N + k : ℕ) : ℝ)| := by rw [← this]
      _ ≤ |-(primeRemainder d q ((N + k : ℕ) : ℝ) - primeRemainder d q (N : ℝ))|
            + |primeRemainder d q ((N + k : ℕ) : ℝ)| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  nlinarith [htel, h1, hsmall, htri, hposk, hK,
    mul_nonneg hK hposk]

/-- **The same bound at every real `z ≥ 1`.** -/
theorem abs_primeRemainder_le (hd : d ≠ 2) (h_cop : q.Coprime d) (C s : ℝ) (hC : 0 ≤ C)
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hE : ∀ n : ℕ, 1 ≤ n → |Psi d q n - (n : ℝ) / (Nat.totient q)| ≤ C * (n : ℝ) ^ (1 - s))
    (z : ℝ) (hz : 1 ≤ z) :
    |primeRemainder d q z| ≤ 2 * ((C + 1) * (1 / s + 1)) * (z ^ s)⁻¹ := by
  have hz0 : 0 < z := by linarith
  set N : ℕ := ⌊z⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.le_floor (by simpa using hz)
  set a : ℝ := (N : ℝ) with ha
  have ha1 : (1 : ℝ) ≤ a := by rw [ha]; exact_mod_cast hN
  have ha0 : 0 < a := by linarith
  have haz : a ≤ z := Nat.floor_le hz0.le
  have hza : z < a + 1 := Nat.lt_floor_add_one z
  set φ : ℝ := (Nat.totient q : ℝ) with hφ
  have hφ1 : (1 : ℝ) ≤ φ := by
    rw [hφ]; exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφ0 : 0 < φ := by linarith
  -- the remainder at `z`, with no positive parts
  have hRz : primeRemainder d q z
      = ∑ n ∈ Icc 1 N, lambdaKResidueClass d q n * (1 / (n : ℝ) - 1 / z)
        - Real.log z / φ - (logDerivMean d q 1).re := by
    rw [primeRemainder_eq_sum_posPart hz0 (le_refl ⌊z⌋₊)]
    congr 2
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
    have hle : (n : ℝ) ≤ z := le_trans hnN haz
    rw [posPart_eq_self.mpr (sub_nonneg.mpr (one_div_le_one_div_of_le hn0 hle))]
  have hdiff : primeRemainder d q z - primeRemainder d q a
      = Psi d q N * (1 / a - 1 / z) - (Real.log z - Real.log a) / φ := by
    rw [hRz, at_nat d q N hN]
    have hsum : ∑ n ∈ Icc 1 N, lambdaKResidueClass d q n * (1 / (n : ℝ) - 1 / z)
        - ∑ n ∈ Icc 1 N, lambdaKResidueClass d q n * (1 / (n : ℝ) - 1 / (N : ℝ))
        = Psi d q N * (1 / a - 1 / z) := by
      rw [← Finset.sum_sub_distrib, Psi, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [sub_div]; linarith [hsum]
  set E : ℝ := Psi d q N - a / φ with hEdef
  have hEN : |E| ≤ C * a ^ (1 - s) := hE N hN
  have hlog : Real.log z - Real.log a = Real.log (z / a) := (Real.log_div hz0.ne' ha0.ne').symm
  have hL1 : Real.log (z / a) ≤ z / a - 1 := Real.log_le_sub_one_of_pos (div_pos hz0 ha0)
  have hL2 : 1 - (z / a)⁻¹ ≤ Real.log (z / a) := Real.one_sub_inv_le_log_of_pos (div_pos hz0 ha0)
  have hinv : (z / a)⁻¹ = a / z := inv_div z a
  have hg0 : 0 ≤ 1 / a - 1 / z := sub_nonneg.mpr (one_div_le_one_div_of_le ha0 haz)
  have haa : 0 < a * a := by positivity
  have hg1 : 1 / a - 1 / z ≤ 1 / (a * a) := by
    have e : 1 / a - 1 / z = (z - a) / (a * z) := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) haa]
    nlinarith
  have hh : (z / a - 1) - (1 - a / z) ≤ 1 / (a * a) := by
    have e : (z / a - 1) - (1 - a / z) = (z - a) ^ 2 / (a * z) := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) haa]
    have h1 : (z - a) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hrew : Psi d q N * (1 / a - 1 / z) - (Real.log z - Real.log a) / φ
      = E * (1 / a - 1 / z) + (1 / φ) * ((1 - a / z) - Real.log (z / a)) := by
    rw [hlog, hEdef]; field_simp; ring
  have hpow1 : (1 : ℝ) ≤ a ^ (1 - s) := Real.one_le_rpow ha1 (by linarith)
  have has : 0 < a ^ s := Real.rpow_pos_of_pos ha0 s
  have hdiffle : |primeRemainder d q z - primeRemainder d q a| ≤ (C + 1) * (a ^ s)⁻¹ := by
    rw [hdiff, hrew]
    have t1 : |E * (1 / a - 1 / z)| ≤ C * a ^ (1 - s) * (1 / (a * a)) := by
      rw [abs_mul, abs_of_nonneg hg0]
      exact mul_le_mul hEN hg1 hg0 (by positivity)
    have t2 : |(1 / φ) * ((1 - a / z) - Real.log (z / a))| ≤ a ^ (1 - s) * (1 / (a * a)) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / φ)]
      have h1 : 1 / φ ≤ 1 := by rw [div_le_one hφ0]; exact hφ1
      have h2 : |(1 - a / z) - Real.log (z / a)| ≤ 1 / (a * a) := by
        rw [abs_le]; rw [hinv] at hL2; constructor <;> linarith
      calc 1 / φ * |(1 - a / z) - Real.log (z / a)| ≤ 1 * (1 / (a * a)) :=
            mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ ≤ a ^ (1 - s) * (1 / (a * a)) := mul_le_mul_of_nonneg_right hpow1 (by positivity)
    have hsplit : a ^ (1 - s) * (1 / (a * a)) = (a ^ s)⁻¹ / a := by
      rw [Real.rpow_sub ha0, Real.rpow_one]; field_simp
    have hle : (a ^ s)⁻¹ / a ≤ (a ^ s)⁻¹ := div_le_self (by positivity) ha1
    calc _ ≤ |E * (1 / a - 1 / z)| + |(1 / φ) * ((1 - a / z) - Real.log (z / a))| := abs_add_le _ _
      _ ≤ (C + 1) * (a ^ (1 - s) * (1 / (a * a))) := by linarith
      _ = (C + 1) * ((a ^ s)⁻¹ / a) := by rw [hsplit]
      _ ≤ (C + 1) * (a ^ s)⁻¹ := mul_le_mul_of_nonneg_left hle (by linarith)
  have hnat := abs_primeRemainder_nat_le d q hd h_cop C s hC hs0 hs1 hE N hN
  have hzs : 0 < z ^ s := Real.rpow_pos_of_pos hz0 s
  have hcomp : (a ^ s)⁻¹ ≤ 2 * (z ^ s)⁻¹ := by
    have h1 : z ^ s ≤ (2 * a) ^ s := Real.rpow_le_rpow hz0.le (by linarith) hs0.le
    have h2 : (2 * a) ^ s = 2 ^ s * a ^ s := Real.mul_rpow (by norm_num) ha0.le
    have h3 : (2 : ℝ) ^ s ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1
      rwa [Real.rpow_one] at this
    have h4 : z ^ s ≤ 2 * a ^ s := by rw [h2] at h1; nlinarith
    rw [inv_le_comm₀ has (by positivity)]
    rw [mul_inv, inv_inv]
    have : (2 : ℝ)⁻¹ * z ^ s ≤ a ^ s := by linarith
    exact this
  have htri : |primeRemainder d q z| ≤ |primeRemainder d q z - primeRemainder d q a|
      + |primeRemainder d q a| := by
    have : primeRemainder d q z = (primeRemainder d q z - primeRemainder d q a)
        + primeRemainder d q a := by ring
    calc |primeRemainder d q z| = |(primeRemainder d q z - primeRemainder d q a)
          + primeRemainder d q a| := by rw [← this]
      _ ≤ _ := abs_add_le _ _
  have hK : 0 ≤ (C + 1) * (1 / s + 1) := by positivity
  calc |primeRemainder d q z| ≤ (C + 1) * (a ^ s)⁻¹ + (C + 1) / s * (a ^ s)⁻¹ := by linarith
    _ = (C + 1) * (1 / s + 1) * (a ^ s)⁻¹ := by field_simp; ring
    _ ≤ (C + 1) * (1 / s + 1) * (2 * (z ^ s)⁻¹) := mul_le_mul_of_nonneg_left hcomp hK
    _ = 2 * ((C + 1) * (1 / s + 1)) * (z ^ s)⁻¹ := by ring

/-! ## One side only: the count never falls far below `n / φ(q)` -/

theorem step_ge (C s : ℝ) (hC : 0 ≤ C) (hs0 : 0 < s) (hs1 : s ≤ 1) (N : ℕ) (hN : 1 ≤ N)
    (hE : -(C * (N : ℝ) ^ (1 - s)) ≤ Psi d q N - (N : ℝ) / (Nat.totient q)) :
    -((C + 1) / s * (((N : ℝ) ^ s)⁻¹ - ((((N + 1 : ℕ) : ℝ)) ^ s)⁻¹))
      ≤ primeRemainder d q ((N + 1 : ℕ) : ℝ) - primeRemainder d q (N : ℝ) := by
  set a : ℝ := (N : ℝ) with ha
  set b : ℝ := ((N + 1 : ℕ) : ℝ) with hb
  have hab : b = a + 1 := by rw [hb, ha]; push_cast; ring
  have ha1 : (1 : ℝ) ≤ a := by rw [ha]; exact_mod_cast hN
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  set φ : ℝ := (Nat.totient q : ℝ) with hφ
  have hφ1 : (1 : ℝ) ≤ φ := by
    rw [hφ]; exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφ0 : 0 < φ := by linarith
  set E : ℝ := Psi d q N - a / φ with hEdef
  -- the logarithm's step lies between 1/b and 1/a
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb0.ne' ha0.ne').symm
  have hL1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have hL2 : 1 - (b / a)⁻¹ ≤ Real.log (b / a) := Real.one_sub_inv_le_log_of_pos (div_pos hb0 ha0)
  have hba : b / a - 1 = 1 / a := by rw [hab]; field_simp; ring
  have hab' : 1 - (b / a)⁻¹ = 1 / b := by rw [hab]; field_simp; ring
  have hgap : 1 / a - 1 / b = 1 / (a * b) := by rw [hab]; field_simp; ring
  rw [step d q N hN]
  have hrew : Psi d q N * (1 / a - 1 / b) - (Real.log b - Real.log a) / φ
      = E * (1 / (a * b)) + (1 / φ) * (1 / b - Real.log (b / a)) := by
    rw [hlog, hEdef, ← hgap]
    have : a * (1 / a - 1 / b) = 1 / b := by rw [hab]; field_simp; ring
    field_simp
    rw [hab]; field_simp; ring
  rw [hrew]
  have habs2 : |1 / b - Real.log (b / a)| ≤ 1 / (a * b) := by
    rw [abs_le]; constructor <;> linarith
  have hpow1 : (1 : ℝ) ≤ a ^ (1 - s) := Real.one_le_rpow ha1 (by linarith)
  have hABpos : 0 < 1 / (a * b) := by positivity
  have t1 : -(C * a ^ (1 - s)) * (1 / (a * b)) ≤ E * (1 / (a * b)) :=
    mul_le_mul_of_nonneg_right hE hABpos.le
  have t2 : -(a ^ (1 - s) * (1 / (a * b))) ≤ (1 / φ) * (1 / b - Real.log (b / a)) := by
    have t2' : |(1 / φ) * (1 / b - Real.log (b / a))| ≤ a ^ (1 - s) * (1 / (a * b)) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / φ)]
      have : 1 / φ ≤ 1 := by rw [div_le_one hφ0]; exact hφ1
      calc 1 / φ * |1 / b - Real.log (b / a)| ≤ 1 * (1 / (a * b)) :=
            mul_le_mul this habs2 (abs_nonneg _) zero_le_one
        _ ≤ a ^ (1 - s) * (1 / (a * b)) := mul_le_mul_of_nonneg_right hpow1 hABpos.le
    exact (abs_le.mp t2').1
  -- Bernoulli: (a/b)^s ≤ 1 - s/b
  have has : 0 < a ^ s := Real.rpow_pos_of_pos ha0 s
  have hbs : 0 < b ^ s := Real.rpow_pos_of_pos hb0 s
  have hbern : (a / b) ^ s ≤ 1 - s / b := by
    have h := rpow_one_add_le_one_add_mul_self (s := -(1 / b)) (by
      have : 1 / b ≤ 1 := by rw [div_le_one hb0]; linarith
      linarith) hs0.le hs1
    have e : 1 + -(1 / b) = a / b := by rw [hab]; field_simp; ring
    rw [e] at h
    have e2 : 1 + s * -(1 / b) = 1 - s / b := by ring
    linarith [e2 ▸ h]
  have hdiv : (a / b) ^ s = a ^ s / b ^ s := Real.div_rpow ha0.le hb0.le s
  have hkey : s * ((a ^ s)⁻¹ / b) ≤ (a ^ s)⁻¹ - (b ^ s)⁻¹ := by
    rw [hdiv] at hbern
    have h2 : (b ^ s)⁻¹ ≤ (a ^ s)⁻¹ * (1 - s / b) := by
      have := div_le_div_of_nonneg_right hbern has.le
      have e3 : a ^ s / b ^ s / a ^ s = (b ^ s)⁻¹ := by field_simp
      have e4 : (1 - s / b) / a ^ s = (a ^ s)⁻¹ * (1 - s / b) := by ring
      rw [e3, e4] at this; exact this
    have e5 : (a ^ s)⁻¹ * (1 - s / b) = (a ^ s)⁻¹ - s * ((a ^ s)⁻¹ / b) := by ring
    linarith
  have hsplit : a ^ (1 - s) * (1 / (a * b)) = (a ^ s)⁻¹ / b := by
    rw [Real.rpow_sub ha0, Real.rpow_one]; field_simp
  have hfin : (C + 1) * (a ^ (1 - s) * (1 / (a * b))) ≤ (C + 1) / s * ((a ^ s)⁻¹ - (b ^ s)⁻¹) := by
    calc (C + 1) * (a ^ (1 - s) * (1 / (a * b))) = (C + 1) * ((a ^ s)⁻¹ / b) := by rw [hsplit]
      _ = (C + 1) / s * (s * ((a ^ s)⁻¹ / b)) := by field_simp
      _ ≤ (C + 1) / s * ((a ^ s)⁻¹ - (b ^ s)⁻¹) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
  have hexpand : (C + 1) * (a ^ (1 - s) * (1 / (a * b)))
      = (C * a ^ (1 - s)) * (1 / (a * b)) + a ^ (1 - s) * (1 / (a * b)) := by ring
  have t1' : -((C * a ^ (1 - s)) * (1 / (a * b))) ≤ E * (1 / (a * b)) := by
    have : -(C * a ^ (1 - s)) * (1 / (a * b)) = -((C * a ^ (1 - s)) * (1 / (a * b))) := by ring
    linarith
  linarith

theorem telescope_ge (C s : ℝ) (hC : 0 ≤ C) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hE : ∀ n : ℕ, 1 ≤ n → -(C * (n : ℝ) ^ (1 - s)) ≤ Psi d q n - (n : ℝ) / (Nat.totient q))
    (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    -((C + 1) / s * (((N : ℝ) ^ s)⁻¹ - ((((N + k : ℕ) : ℝ)) ^ s)⁻¹))
      ≤ primeRemainder d q ((N + k : ℕ) : ℝ) - primeRemainder d q (N : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := step_ge d q C s hC hs0 hs1 (N + k) (by omega) (hE (N + k) (by omega))
    rw [show N + (k + 1) = N + k + 1 by ring]
    have e1 : (C + 1) / s * (((N : ℝ) ^ s)⁻¹ - ((((N + k + 1 : ℕ) : ℝ)) ^ s)⁻¹)
        = (C + 1) / s * (((N : ℝ) ^ s)⁻¹ - ((((N + k : ℕ) : ℝ)) ^ s)⁻¹)
          + (C + 1) / s * (((((N + k : ℕ) : ℝ)) ^ s)⁻¹ - ((((N + k + 1 : ℕ) : ℝ)) ^ s)⁻¹) := by ring
    rw [e1]; linarith

/-- One side at the integers: if the count is at least `n / φ(q) - C n^(1-s)` at every `n ≥ 1`, the
remainder at every natural `N ≥ 1` is at most `(C + 1) / s · N^(-s)`. -/
theorem primeRemainder_nat_le (hd : d ≠ 2) (h_cop : q.Coprime d) (C s : ℝ) (hC : 0 ≤ C)
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hE : ∀ n : ℕ, 1 ≤ n → -(C * (n : ℝ) ^ (1 - s)) ≤ Psi d q n - (n : ℝ) / (Nat.totient q))
    (N : ℕ) (hN : 1 ≤ N) :
    primeRemainder d q (N : ℝ) ≤ (C + 1) / s * ((N : ℝ) ^ s)⁻¹ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev := eventually_abs_primeRemainder_le (d := d) (q := q) hd h_cop 1
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp hev
  set T : ℝ := max y₀ (Real.exp (1 / ε)) with hT
  obtain ⟨k, hk⟩ := exists_nat_ge T
  have hbig : T ≤ ((N + k : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have h1 := hy₀ _ (le_trans (le_max_left _ _) hbig)
  have hexp : Real.exp (1 / ε) ≤ ((N + k : ℕ) : ℝ) := le_trans (le_max_right _ _) hbig
  have hlog : 1 / ε ≤ Real.log ((N + k : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hexp)]; exact hexp
  have hsmall : 1 / Real.log ((N + k : ℕ) : ℝ) ^ 1 ≤ ε := by
    rw [pow_one]
    have hpos : 0 < 1 / ε := by positivity
    calc 1 / Real.log ((N + k : ℕ) : ℝ) ≤ 1 / (1 / ε) := one_div_le_one_div_of_le hpos hlog
      _ = ε := by field_simp
  have htel := telescope_ge d q C s hC hs0 hs1 hE N hN k
  have hposk : 0 ≤ ((((N + k : ℕ) : ℝ)) ^ s)⁻¹ := by positivity
  have hK : 0 ≤ (C + 1) / s := by positivity
  have hm := mul_nonneg hK hposk
  have e1 : (C + 1) / s * (((N : ℝ) ^ s)⁻¹ - ((((N + k : ℕ) : ℝ)) ^ s)⁻¹)
      = (C + 1) / s * ((N : ℝ) ^ s)⁻¹ - (C + 1) / s * ((((N + k : ℕ) : ℝ)) ^ s)⁻¹ := by ring
  rw [e1] at htel
  have habs := le_abs_self (primeRemainder d q ((N + k : ℕ) : ℝ))
  linarith

set_option maxHeartbeats 800000 in
/-- **One side at every real `z ≥ 1`.** -/
theorem primeRemainder_le_of_count_ge (hd : d ≠ 2) (h_cop : q.Coprime d) (C s : ℝ) (hC : 0 ≤ C)
    (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hE : ∀ n : ℕ, 1 ≤ n → -(C * (n : ℝ) ^ (1 - s)) ≤ Psi d q n - (n : ℝ) / (Nat.totient q))
    (z : ℝ) (hz : 1 ≤ z) :
    primeRemainder d q z ≤ 2 * ((C + 1) * (1 / s + 1)) * (z ^ s)⁻¹ := by
  have hz0 : 0 < z := by linarith
  set N : ℕ := ⌊z⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.le_floor (by simpa using hz)
  have hRz : primeRemainder d q z
      = ∑ n ∈ Icc 1 N, lambdaKResidueClass d q n * (1 / (n : ℝ) - 1 / z)
        - Real.log z / (Nat.totient q) - (logDerivMean d q 1).re := by
    rw [primeRemainder_eq_sum_posPart hz0 (le_refl ⌊z⌋₊)]
    congr 2
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn.2
    have hle : (n : ℝ) ≤ z := le_trans hnN (Nat.floor_le hz0.le)
    rw [posPart_eq_self.mpr (sub_nonneg.mpr (one_div_le_one_div_of_le hn0 hle))]
  have hdiff : primeRemainder d q ((N + 1 : ℕ) : ℝ) - primeRemainder d q z
      = Psi d q N * (1 / z - 1 / ((N + 1 : ℕ) : ℝ))
        - (Real.log ((N + 1 : ℕ) : ℝ) - Real.log z) / (Nat.totient q) := by
    rw [hRz, at_nat d q (N + 1) (by omega), Finset.sum_Icc_succ_top (by omega)]
    have htop : lambdaKResidueClass d q (N + 1)
        * (1 / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) = 0 := by rw [sub_self, mul_zero]
    rw [htop, add_zero]
    have hsum : ∑ n ∈ Icc 1 N, lambdaKResidueClass d q n * (1 / (n : ℝ) - 1 / ((N + 1 : ℕ) : ℝ))
        - ∑ n ∈ Icc 1 N, lambdaKResidueClass d q n * (1 / (n : ℝ) - 1 / z)
        = Psi d q N * (1 / z - 1 / ((N + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_sub_distrib, Psi, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [sub_div]; linarith [hsum]
  have hnatb := primeRemainder_nat_le d q hd h_cop C s hC hs0 hs1 hE (N + 1) (by omega)
  have hEN := hE N hN
  set a : ℝ := (N : ℝ) with ha
  set b : ℝ := ((N + 1 : ℕ) : ℝ) with hb
  have hab : b = a + 1 := by rw [hb, ha]; push_cast; ring
  have ha1 : (1 : ℝ) ≤ a := by rw [ha]; exact_mod_cast hN
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have haz : a ≤ z := Nat.floor_le hz0.le
  have hzb : z < b := by rw [hab]; exact Nat.lt_floor_add_one z
  set φ : ℝ := (Nat.totient q : ℝ) with hφ
  have hφ1 : (1 : ℝ) ≤ φ := by
    rw [hφ]; exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφ0 : 0 < φ := by linarith
  set E : ℝ := Psi d q N - a / φ with hEdef
  set g : ℝ := 1 / z - 1 / b with hg
  set L : ℝ := Real.log (b / z) with hLdef
  have hlog : Real.log b - Real.log z = L := (Real.log_div hb0.ne' hz0.ne').symm
  have hL1 : L ≤ b / z - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 hz0)
  have hg0 : 0 ≤ g := sub_nonneg.mpr (one_div_le_one_div_of_le hz0 hzb.le)
  have haa : 0 < a * a := by positivity
  have hg1 : g ≤ 1 / (a * a) := by
    have e : g = (b - z) / (z * b) := by rw [hg]; field_simp
    rw [e, div_le_div_iff₀ (by positivity) haa]
    have h1 : a * a ≤ z * b := by nlinarith
    have h2 : (b - z) * (a * a) ≤ 1 * (a * a) := mul_le_mul_of_nonneg_right (by linarith) haa.le
    linarith
  have hid : a * g - (b / z - 1) = -g := by rw [hg, hab]; field_simp; ring
  have hx : -(1 / (a * a)) ≤ a * g - L := by linarith
  have hrew : Psi d q N * g - (Real.log b - Real.log z) / φ
      = E * g + (1 / φ) * (a * g - L) := by
    rw [hlog, hEdef]; field_simp; ring
  have hpow1 : (1 : ℝ) ≤ a ^ (1 - s) := Real.one_le_rpow ha1 (by linarith)
  have has : 0 < a ^ s := Real.rpow_pos_of_pos ha0 s
  have hbs : 0 < b ^ s := Real.rpow_pos_of_pos hb0 s
  have hY : 0 < 1 / (a * a) := by positivity
  have hφinv : 1 / φ ≤ 1 := by rw [div_le_one hφ0]; exact hφ1
  have hφpos : 0 < 1 / φ := by positivity
  have s1 : -(C * a ^ (1 - s)) * g ≤ E * g := mul_le_mul_of_nonneg_right hEN hg0
  have s2 : (C * a ^ (1 - s)) * g ≤ (C * a ^ (1 - s)) * (1 / (a * a)) :=
    mul_le_mul_of_nonneg_left hg1 (by positivity)
  have s3 : (1 / φ) * (-(1 / (a * a))) ≤ (1 / φ) * (a * g - L) :=
    mul_le_mul_of_nonneg_left hx hφpos.le
  have s4 : 0 ≤ (1 - 1 / φ) * (1 / (a * a)) := mul_nonneg (by linarith) hY.le
  have s5 : 1 / (a * a) ≤ a ^ (1 - s) * (1 / (a * a)) := le_mul_of_one_le_left hY.le hpow1
  have hsplit : a ^ (1 - s) * (1 / (a * a)) = (a ^ s)⁻¹ / a := by
    rw [Real.rpow_sub ha0, Real.rpow_one]; field_simp
  have hle : (a ^ s)⁻¹ / a ≤ (a ^ s)⁻¹ := div_le_self (by positivity) ha1
  have hmain : primeRemainder d q z ≤ primeRemainder d q b + (C + 1) * (a ^ s)⁻¹ := by
    have h0 : primeRemainder d q b - primeRemainder d q z = E * g + (1 / φ) * (a * g - L) := by
      rw [← hrew]; exact hdiff
    have h5 : (C + 1) * (a ^ (1 - s) * (1 / (a * a))) ≤ (C + 1) * (a ^ s)⁻¹ := by
      rw [hsplit]; exact mul_le_mul_of_nonneg_left hle (by linarith)
    linarith [s1, s2, s3, s4, s5, h0, h5]
  have hba : (b ^ s)⁻¹ ≤ (a ^ s)⁻¹ :=
    inv_anti₀ has (Real.rpow_le_rpow ha0.le (by linarith) hs0.le)
  have hcomp : (a ^ s)⁻¹ ≤ 2 * (z ^ s)⁻¹ := by
    have hzs : 0 < z ^ s := Real.rpow_pos_of_pos hz0 s
    have h1 : z ^ s ≤ (2 * a) ^ s := Real.rpow_le_rpow hz0.le (by linarith) hs0.le
    have h2 : (2 * a) ^ s = 2 ^ s * a ^ s := Real.mul_rpow (by norm_num) ha0.le
    have h3 : (2 : ℝ) ^ s ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1
      rwa [Real.rpow_one] at this
    have h4 : z ^ s ≤ 2 * a ^ s := by
      rw [h2] at h1
      have := mul_le_mul_of_nonneg_right h3 has.le
      linarith
    rw [inv_le_comm₀ has (by positivity)]
    rw [mul_inv, inv_inv]
    have : (2 : ℝ)⁻¹ * z ^ s ≤ a ^ s := by linarith
    exact this
  have hKs : 0 ≤ (C + 1) / s := by positivity
  have hK : 0 ≤ (C + 1) * (1 / s + 1) := by positivity
  calc primeRemainder d q z ≤ (C + 1) / s * (b ^ s)⁻¹ + (C + 1) * (a ^ s)⁻¹ := by linarith
    _ ≤ (C + 1) / s * (a ^ s)⁻¹ + (C + 1) * (a ^ s)⁻¹ := by
        linarith [mul_le_mul_of_nonneg_left hba hKs]
    _ = (C + 1) * (1 / s + 1) * (a ^ s)⁻¹ := by field_simp
    _ ≤ (C + 1) * (1 / s + 1) * (2 * (z ^ s)⁻¹) := mul_le_mul_of_nonneg_left hcomp hK
    _ = 2 * ((C + 1) * (1 / s + 1)) * (z ^ s)⁻¹ := by ring

end RowsBound

open Complex in
/-- **One side is enough.** Let `q₀` be a positive multiple of `8`, `d₀ ≡ 7` mod `8` prime to `q₀`,
and `1/2 < β < 1`. Suppose that for each prime `d ≡ d₀` mod `q₀` the weighted count of the cell `1`
modulo `q₀` is at least `n / φ(q₀) - C · n^β` at every `n ≥ 1`. Then `L(ρ, ψ) ≠ 0` for every
character `ψ` modulo `q₀` and every `ρ ≠ 1` with `re ρ > β`. -/
theorem LFunction_ne_zero_of_cell_count_ge {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ}
    (hd₀_mod : d₀ % 8 = 7) (hd₀_cop : d₀.Coprime q₀) {β : ℝ} (hβ : 1 / 2 < β) (hβ1 : β < 1)
    (h_count : ∀ d : Nat.Primes, (d : ℕ) ≡ d₀ [MOD q₀] →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) / (Nat.totient q₀) - C * (n : ℝ) ^ β ≤ RowsBound.Psi d q₀ n)
    (ψ : DirichletCharacter ℂ q₀) {ρ : ℂ} (hρ_ne : ρ ≠ 1) (hρ_re : β < ρ.re) :
    ψ.LFunction ρ ≠ 0 := by
  refine New.LFunction_ne_zero_of_primeRemainder_le hq₀ hd₀_mod hd₀_cop hβ (fun d hd => ?_) ψ
    hρ_ne hρ_re
  obtain ⟨C, hC, hE⟩ := h_count d hd
  have hd8 : (d : ℕ) % 8 = 7 := by
    have := (hd.of_dvd hq₀); unfold Nat.ModEq at this; omega
  have hd2 : (d : ℕ) ≠ 2 := by intro h; rw [h] at hd8; omega
  have hcop : q₀.Coprime d := by
    have := hd.gcd_eq
    exact Nat.Coprime.symm (this.trans hd₀_cop)
  have hE' : ∀ n : ℕ, 1 ≤ n → -(C * (n : ℝ) ^ (1 - (1 - β)))
      ≤ RowsBound.Psi d q₀ n - (n : ℝ) / (Nat.totient q₀) := by
    intro n hn; rw [sub_sub_cancel]; linarith [hE n hn]
  refine ⟨2 * ((C + 1) * (1 / (1 - β) + 1)), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h := RowsBound.primeRemainder_le_of_count_ge d q₀ hd2 hcop C (1 - β) hC (by linarith)
    (by linarith) hE' x hx
  have hx0 : 0 < x := by linarith
  have e : (x ^ (1 - β))⁻¹ = x ^ (β - 1) := by
    rw [← Real.rpow_neg hx0.le]; congr 1; ring
  rw [e] at h
  exact h

#print axioms LFunction_ne_zero_of_cell_count_ge
