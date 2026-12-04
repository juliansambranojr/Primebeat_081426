import RSLeft

/-!
RSSum — the sum over the frequencies whose stationary point lies right of the cut.

For `s = 1/2 + iT`, `c = T/(2π)`, the cut `x = M + 1/2` with `M² < c`, and the frequencies `k = 1, …, M − 1`,
each Poisson pair over `[x, A]` is the mirror term less a tail at `A`, a cut integral of the stationary sign and a
cut integral of the other sign. Summed over `k`:

  * the boundary terms `Φ_k(x)` alternate in sign (because `x` is a half-integer) and grow in size towards
    `k = M − 1`, so their sum is at most the last one, `x^(−1/2)/π`;
  * the remainders of the stationary cut integrals add up to `x^(−3/2)/(2π²)·(4 + 16 c/x)`;
  * the cut integrals of the other sign add up to `(M − 1)·5 x^(1/2)/(2πc)`;
  * the tails at `A` add up to `3‖s‖ A^(−3/2)/π²`.
-/

namespace RSSum

open Real Complex MeasureTheory Set Filter Topology ZetaAppendix RSOsc RSPieces RSMellin RSLeft

noncomputable section

/-- The two Poisson terms of frequency `k` over `[x, A]`. -/
def G (s : ℂ) (x A : ℝ) (k : ℕ) : ℂ :=
  (∫ t in x..A, (t : ℂ) ^ (-s) * ZetaAppendix.e ((k : ℝ) * t))
    + ∫ t in x..A, (t : ℂ) ^ (-s) * ZetaAppendix.e ((-(k : ℝ)) * t)

/-- The tail at `A` of frequency `k`. -/
def tl (s : ℂ) (A : ℝ) (k : ℕ) : ℂ :=
  (1 - s - 1) / ((2 * π * k : ℝ) * I) * (∫ t in Ioi A, (t : ℂ) ^ (1 - s - 1 - 1)
            * exp (-((2 * π * k : ℝ) * I * t)))
        + (1 - s - 1) / (((-(2 * π * k)) : ℝ) * I) * (∫ t in Ioi A, (t : ℂ) ^ (1 - s - 1 - 1)
            * exp (-(((-(2 * π * k)) : ℝ) * I * t)))

/-- The cut integral of the stationary sign. -/
def cP (s : ℂ) (x : ℝ) (k : ℕ) : ℂ := ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (-s) * ZetaAppendix.e ((k : ℝ) * t)

/-- The cut integral of the other sign. -/
def cN (s : ℂ) (x : ℝ) (k : ℕ) : ℂ := ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (-s) * ZetaAppendix.e ((-(k : ℝ)) * t)

/-- The boundary term at the cut. -/
def Phi (s : ℂ) (x : ℝ) (k : ℕ) : ℂ :=
  ((x ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ZetaAppendix.e ((k : ℝ) * x - s.im / (2 * π) * Real.log x)
    / (2 * π * I * (((k : ℝ) - s.im / (2 * π) / x : ℝ) : ℂ))

/-- The ratio of Gamma factors that carries the mirror sum. -/
def ratio (s : ℂ) : ℂ := Gammaℝ (1 - s) / Gammaℝ s

theorem G_split {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) {k : ℕ} (hk : 1 ≤ k) {x A : ℝ}
    (hx : 0 < x) (hxA : x < A) (hAh : A.IsHalfInteger) :
    G s x A k = ratio s * (k : ℂ) ^ (s - 1) - tl s A k - (cP s x k + cN s x k) :=
  mirror_split hs hs1 hk hx hxA hAh

/-- An alternating sum of terms that grow towards the end is at most the last term. -/
theorem alt_reflect (n : ℕ) {ϑ : ℝ} (h : (n : ℝ) + 1 / 2 ≤ ϑ) :
    |∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) / ((i : ℝ) + 1 - ϑ)| ≤ 2 := by
  set b : ℕ → ℝ := fun j => 1 / (ϑ - n + j) with hb
  have hpos : ∀ j : ℕ, 0 < ϑ - n + j := fun j => by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hb0 : ∀ j, 0 ≤ b j := fun j => (one_div_pos.mpr (hpos j)).le
  have hanti : ∀ j, b (j + 1) ≤ b j := fun j => by
    simp only [hb]
    apply one_div_le_one_div_of_le (hpos j)
    push_cast; linarith
  rw [← Finset.sum_range_reflect]
  have hterm : ∀ j ∈ Finset.range n,
      (-1 : ℝ) ^ (n - 1 - j + 1) / (((n - 1 - j : ℕ) : ℝ) + 1 - ϑ)
        = -(-1 : ℝ) ^ n * ((-1 : ℝ) ^ j * b (0 + j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e1 : n - 1 - j + 1 = n - j := by omega
    have e2 : (((n - 1 - j : ℕ) : ℝ)) = (n : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have e3 : (-1 : ℝ) ^ (n - j) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ j := by
      have h1 : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj.le]
      have h2 : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ (n - j) = (-1 : ℝ) ^ (n - j) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by rw [h2, mul_one]
        _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ j := by rw [h1]; ring
    rw [e1, e2, e3]
    simp only [hb, zero_add]
    have : ϑ - n + j ≠ 0 := (hpos j).ne'
    have : (n : ℝ) - 1 - j + 1 - ϑ ≠ 0 := by
      have := hpos j; intro h'; linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, abs_mul, abs_neg, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  refine (abs_alt_sum_le b hb0 hanti n 0).trans ?_
  simp only [hb, Nat.cast_zero, add_zero]
  rw [div_le_iff₀ (by linarith)]
  linarith

#print axioms alt_reflect

/-- **The boundary terms at the cut.** At a half-integer cut with `n + 1/2 ≤ c/x`, the boundary terms of the
frequencies `1, …, n` add up to at most `x^(−1/2)/π`. -/
theorem phi_sum {s : ℂ} {x : ℝ} (hx : 0 < x) (hxh : x.IsHalfInteger) (n : ℕ)
    (hϑ : (n : ℝ) + 1 / 2 ≤ s.im / (2 * π) / x) :
    ‖∑ i ∈ Finset.range n, Phi s x (i + 1)‖ ≤ x ^ (-(1 / 2) : ℝ) / π := by
  set c := s.im / (2 * π) with hc
  set W : ℂ := ((x ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ZetaAppendix.e (-(c * Real.log x)) / (2 * π * I) with hW
  have hterm : ∀ i ∈ Finset.range n, Phi s x (i + 1)
      = W * ((((-1 : ℝ) ^ (i + 1) / ((i : ℝ) + 1 - c / x) : ℝ)) : ℂ) := by
    intro i hi
    simp only [Phi, hW]
    rw [sub_eq_add_neg ((((i + 1 : ℕ) : ℝ)) * x), e_add', e_nat_mul_half hxh]
    have hq : ((i : ℝ) + 1 - c / x) = (((i + 1 : ℕ) : ℝ) - c / x) := by push_cast; ring
    have hne : (((i + 1 : ℕ) : ℝ) - c / x) ≠ 0 := by
      have : (i : ℝ) + 1 ≤ n := by
        have := Finset.mem_range.mp hi
        exact_mod_cast this
      push_cast; intro h'; linarith
    rw [hq]
    generalize (((i + 1 : ℕ) : ℝ) - c / x) = q at hne ⊢
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hne
    rw [Complex.ofReal_div]
    push_cast
    field_simp
    rw [hc]; ring_nf
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, norm_mul]
  have hWn : ‖W‖ = x ^ (-(1 / 2) : ℝ) / (2 * π) := by
    rw [hW, norm_div, norm_mul, norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), norm_mul, norm_mul, norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hWn, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  have h2 := alt_reflect n hϑ
  have hxp : 0 ≤ x ^ (-(1 / 2) : ℝ) / (2 * π) := by positivity
  calc x ^ (-(1 / 2) : ℝ) / (2 * π) * |∑ i ∈ Finset.range n, (-1 : ℝ) ^ (i + 1) / ((i : ℝ) + 1 - c / x)|
      ≤ x ^ (-(1 / 2) : ℝ) / (2 * π) * 2 := mul_le_mul_of_nonneg_left h2 hxp
    _ = x ^ (-(1 / 2) : ℝ) / π := by field_simp

#print axioms phi_sum

/-- **The frequencies right of the cut.** For `M ≥ 1`, `M² < c`, the cut `x = M + 1/2` and a half-integer
`A ≥ 2c`, the Poisson pairs of the frequencies `1, …, M − 1` less their mirror terms add up to at most the sum of
the boundary terms, the stationary remainders, the cut integrals of the other sign, and the tails. -/
theorem stat_block {s : ℂ} (hs : s.re = 1 / 2) (hT : 0 < s.im) {M : ℕ} (hM : 1 ≤ M) {x A : ℝ}
    (hxdef : x = M + 1 / 2) (hc : (M : ℝ) ^ 2 < s.im / (2 * π)) (hA2 : 2 * (s.im / (2 * π)) ≤ A)
    (hxA : x < A) (hAh : A.IsHalfInteger) :
    ‖∑ i ∈ Finset.range (M - 1), (G s x A (i + 1) - ratio s * (((i + 1 : ℕ) : ℂ)) ^ (s - 1))‖
      ≤ x ^ (-(1 / 2) : ℝ) / π
        + (x ^ (-(1 / 2) - 1 : ℝ) / (2 * π ^ 2)) * (4 + 16 * (s.im / (2 * π) / x))
        + ((M - 1 : ℕ) : ℝ) * (5 * x ^ (1 / 2 : ℝ) / (2 * π * (s.im / (2 * π))))
        + 3 * ‖s‖ * A ^ (-(3 / 2) : ℝ) / π ^ 2 := by
  set c := s.im / (2 * π) with hcdef
  set n := M - 1 with hn
  have hcpos : 0 < c := by positivity
  have hx0 : 0 < x := by rw [hxdef]; positivity
  have hA0 : 0 < A := by linarith
  have hxh : x.IsHalfInteger := ⟨M, by rw [hxdef]; push_cast; ring⟩
  have hnR : (n : ℝ) = M - 1 := by rw [hn, Nat.cast_sub hM]; push_cast; ring
  have hϑ : (n : ℝ) + 1 / 2 ≤ c / x := by
    rw [le_div_iff₀ hx0, hnR, hxdef]; nlinarith
  have hkx : ∀ i, i < n → (((i + 1 : ℕ) : ℝ)) * x < c := by
    intro i hi
    have hi' : ((i + 1 : ℕ) : ℝ) ≤ M - 1 := by rw [← hnR]; exact_mod_cast hi
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [hxdef]; push_cast at hi' ⊢; nlinarith
  set K : ℝ := x ^ (-(1 / 2) - 1 : ℝ) / (2 * π ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hR : ∀ i : ℕ, ∃ R : ℂ, i < n → (cP s x (i + 1) = Phi s x (i + 1) + ((K : ℝ) : ℂ) * R
      ∧ ‖R‖ ≤ (1 / 2) / (c / x - ((i + 1 : ℕ) : ℝ)) ^ 2 + (c / x) / (c / x - ((i + 1 : ℕ) : ℝ)) ^ 3) := by
    intro i
    by_cases hi : i < n
    · obtain ⟨R, h1, h2⟩ := cut_P hs hT (k := i + 1) (by omega) hx0 (hkx i hi)
      exact ⟨R, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose R hR using hR
  have hterm : ∀ i ∈ Finset.range n, G s x A (i + 1) - ratio s * (((i + 1 : ℕ) : ℂ)) ^ (s - 1)
      = -Phi s x (i + 1) - (tl s A (i + 1) + ((K : ℝ) : ℂ) * R i + cN s x (i + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [G_split (by rw [hs]; norm_num) (by rw [hs]; norm_num) (by omega) hx0 hxA hAh, (hR i hi).1]
    ring
  have h1 := phi_sum hx0 hxh n hϑ
  have h2 : ∑ i ∈ Finset.range n, ‖tl s A (i + 1)‖ ≤ 3 * ‖s‖ * A ^ (-(3 / 2) : ℝ) / π ^ 2 := by
    have hcA : c / A ≤ 1 / 2 := by rw [div_le_iff₀ hA0]; linarith
    have hper : ∀ i ∈ Finset.range n, ‖tl s A (i + 1)‖
        ≤ 3 * ‖s‖ * A ^ (-(3 / 2) : ℝ) / (2 * π ^ 2) * (1 / ((i : ℝ) + 1) ^ 2) := by
      intro i _
      have hk1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
        push_cast; have := (Nat.cast_nonneg i : (0 : ℝ) ≤ i); linarith
      have ht := tails_norm hs hT.le hA0 (k := i + 1) (by omega) (by linarith)
      refine ht.trans ?_
      have hk' : (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hk']
      generalize ((i + 1 : ℕ) : ℝ) = k at hk1 ⊢
      have hkpos : 0 < k - c / A := by linarith
      have hk0 : 0 < k := by linarith
      have hinv : 1 / (π * (k - c / A)) ≤ 2 / (π * k) := by
        rw [div_le_div_iff₀ (mul_pos Real.pi_pos hkpos) (mul_pos Real.pi_pos hk0)]
        nlinarith [Real.pi_pos]
      have ha : 0 ≤ A ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hA0.le _
      have hsn : 0 ≤ ‖s‖ := norm_nonneg _
      calc ‖s‖ / (2 * π * k) * (A ^ (-(3 / 2) : ℝ) * (1 / (π * k))
              + A ^ (-(3 / 2) : ℝ) * (1 / (π * (k - c / A))))
          ≤ ‖s‖ / (2 * π * k) * (A ^ (-(3 / 2) : ℝ) * (1 / (π * k))
              + A ^ (-(3 / 2) : ℝ) * (2 / (π * k))) := by gcongr
        _ = 3 * ‖s‖ * A ^ (-(3 / 2) : ℝ) / (2 * π ^ 2) * (1 / k ^ 2) := by field_simp; ring
    refine (Finset.sum_le_sum hper).trans ?_
    rw [← Finset.mul_sum]
    have := sum_inv_sq_le n
    have hpos : 0 ≤ 3 * ‖s‖ * A ^ (-(3 / 2) : ℝ) / (2 * π ^ 2) := by positivity
    calc _ ≤ 3 * ‖s‖ * A ^ (-(3 / 2) : ℝ) / (2 * π ^ 2) * 2 := mul_le_mul_of_nonneg_left this hpos
      _ = _ := by field_simp
  have h3 : ∑ i ∈ Finset.range n, ‖((K : ℝ) : ℂ) * R i‖ ≤ K * (4 + 16 * (c / x)) := by
    set ϑ := c / x with hϑdef
    have hϑ0 : 0 ≤ ϑ := by positivity
    have hper : ∀ i ∈ Finset.range n, ‖R i‖ ≤ (2 + 8 * ϑ) / (((n - 1 - i : ℕ) : ℝ) + 1) ^ 2 := by
      intro i hi
      rw [Finset.mem_range] at hi
      refine (hR i hi).2.trans ?_
      have huR : ((n - 1 - i : ℕ) : ℝ) + 1 = n - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [huR]
      have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      have hdu : ((n : ℝ) - i) / 2 ≤ ϑ - ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
      generalize ϑ - ((i + 1 : ℕ) : ℝ) = d at hdu ⊢
      have hu1 : 1 ≤ (n : ℝ) - i := by linarith
      generalize (n : ℝ) - i = u at hdu hu1 ⊢
      have hu0 : 0 < u / 2 := by linarith
      have e1 : (1 / 2) / d ^ 2 ≤ 2 / u ^ 2 := by
        calc (1 / 2) / d ^ 2 ≤ (1 / 2) / (u / 2) ^ 2 := by gcongr
          _ = 2 / u ^ 2 := by field_simp
      have e2 : ϑ / d ^ 3 ≤ 8 * ϑ / u ^ 2 := by
        calc ϑ / d ^ 3 ≤ ϑ / (u / 2) ^ 3 := by gcongr
          _ = 8 * ϑ / u ^ 3 := by field_simp; ring
          _ ≤ 8 * ϑ / u ^ 2 := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            nlinarith
      calc (1 / 2) / d ^ 2 + ϑ / d ^ 3 ≤ 2 / u ^ 2 + 8 * ϑ / u ^ 2 := add_le_add e1 e2
        _ = (2 + 8 * ϑ) / u ^ 2 := by ring
    have hrefl := Finset.sum_range_reflect (fun j : ℕ => (2 + 8 * ϑ) / ((j : ℝ) + 1) ^ 2) n
    simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK0]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    refine (Finset.sum_le_sum hper).trans ?_
    rw [hrefl]
    have hs2 := sum_inv_sq_le n
    have : ∑ j ∈ Finset.range n, (2 + 8 * ϑ) / ((j : ℝ) + 1) ^ 2
        = (2 + 8 * ϑ) * ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]; congr 1; ext j; ring
    rw [this]
    nlinarith
  have h4 : ∑ i ∈ Finset.range n, ‖cN s x (i + 1)‖ ≤ (n : ℝ) * (5 * x ^ (1 / 2 : ℝ) / (2 * π * c)) := by
    have hper : ∀ i ∈ Finset.range n, ‖cN s x (i + 1)‖ ≤ 5 * x ^ (1 / 2 : ℝ) / (2 * π * c) :=
      fun i _ => cut_N hs hT (i + 1) hx0
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hY : ‖∑ i ∈ Finset.range n, (tl s A (i + 1) + ((K : ℝ) : ℂ) * R i + cN s x (i + 1))‖
      ≤ ∑ i ∈ Finset.range n, ‖tl s A (i + 1)‖ + ∑ i ∈ Finset.range n, ‖((K : ℝ) : ℂ) * R i‖
        + ∑ i ∈ Finset.range n, ‖cN s x (i + 1)‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have hfin := norm_sub_le (-∑ i ∈ Finset.range n, Phi s x (i + 1))
    (∑ i ∈ Finset.range n, (tl s A (i + 1) + ((K : ℝ) : ℂ) * R i + cN s x (i + 1)))
  rw [norm_neg] at hfin
  linarith

#print axioms stat_block

end

end RSSum
