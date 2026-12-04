import OMAReductions.R_PartitionParity_ahlgren_odd_R1_H1_R1

/-!
Step PartitionParity.ahlgren.odd.R1.H1.R1.H1: Jacobi's mod-2 identity pent^3 = tri.
Credit: @cubejod
-/

namespace OMA.P_PartitionParity_pent3

open Polynomial Finset
open scoped BigOperators Classical

/- ### Finite q-binomial polynomials and the homogeneous q-binomial theorem -/

private noncomputable def qbin : ℕ → ℕ → Polynomial ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, r + 1 => qbin n (r + 1) + X ^ (n - r) * qbin n r

private noncomputable def qp (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ range n, (1 - X ^ (j + 1))

private lemma qbin_eq_zero_of_lt {n r : ℕ} (h : n < r) : qbin n r = 0 := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ r => rfl
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      dsimp only [qbin]
      rw [ih (by omega), ih (by omega), mul_zero, add_zero]

private lemma qbin_self (n : ℕ) : qbin n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [qbin]
    rw [qbin_eq_zero_of_lt (by omega), Nat.sub_self, pow_zero, one_mul, zero_add, ih]

private lemma qp_zero : qp 0 = 1 := by simp [qp]

private lemma qp_succ (n : ℕ) : qp (n + 1) = qp n * (1 - X ^ (n + 1)) := by
  simp [qp, prod_range_succ]

private lemma qp_eval_zero (n : ℕ) : (qp n).eval 0 = 1 := by
  induction n with
  | zero => simp [qp]
  | succ n ih =>
    rw [qp_succ, eval_mul, ih, eval_sub, eval_one, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero n)]
    norm_num

private lemma qp_ne_zero (n : ℕ) : qp n ≠ 0 := by
  intro h
  have := qp_eval_zero n
  rw [h, eval_zero] at this
  norm_num at this

private lemma qbin_mul_qp (n r : ℕ) (hr : r ≤ n) :
    qbin n r * qp r * qp (n - r) = qp n := by
  induction n generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    simp [qbin, qp]
  | succ n ih =>
    cases r with
    | zero => simp [qbin, qp]
    | succ r =>
      by_cases htop : r = n
      · subst htop
        rw [qbin_self, Nat.sub_self, qp_zero, one_mul, mul_one]
      · have hrn : r < n := by omega
        have h1 := ih (r + 1) (by omega)
        have h2 := ih r (by omega)
        have hsub1 : n + 1 - (r + 1) = n - r := by omega
        have hsub2 : n - r = (n - (r + 1)) + 1 := by omega
        dsimp only [qbin]
        rw [hsub1, qp_succ n]
        have hterm1 : qbin n (r + 1) * qp (r + 1) * qp (n - r) =
            qp n * (1 - X ^ (n - r)) := by
          rw [hsub2, qp_succ (n - (r + 1)), ← mul_assoc, h1]
        have hterm2 : X ^ (n - r) * qbin n r * qp (r + 1) * qp (n - r) =
            X ^ (n - r) * qp n * (1 - X ^ (r + 1)) := by
          rw [qp_succ r]
          calc
            X ^ (n - r) * qbin n r * (qp r * (1 - X ^ (r + 1))) * qp (n - r)
                = X ^ (n - r) * (qbin n r * qp r * qp (n - r)) * (1 - X ^ (r + 1)) := by ring
            _ = X ^ (n - r) * qp n * (1 - X ^ (r + 1)) := by rw [h2]
        have hadd : (qbin n (r + 1) + X ^ (n - r) * qbin n r) * qp (r + 1) * qp (n - r) =
            qbin n (r + 1) * qp (r + 1) * qp (n - r) +
              X ^ (n - r) * qbin n r * qp (r + 1) * qp (n - r) := by ring
        rw [hadd, hterm1, hterm2]
        have hpow : X ^ (n - r) * (X ^ (r + 1) : Polynomial ℤ) = X ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        linear_combination -qp n * hpow

private lemma qbin_mul_qp_half (N r : ℕ) (hr : r ≤ 2 * N) :
    let a := max r (2 * N - r)
    let b := min r (2 * N - r)
    qbin (2 * N) r * qp N =
      (∏ j ∈ Ico a (2 * N), (1 - X ^ (j + 1))) * (∏ j ∈ Ico b N, (1 - X ^ (j + 1))) := by
  intro a b
  have hab : qp r * qp (2 * N - r) = qp a * qp b := by
    dsimp [a, b]
    rcases le_total r (2 * N - r) with h | h
    · rw [max_eq_right h, min_eq_left h, mul_comm]
    · rw [max_eq_left h, min_eq_right h]
  have ha_le : a ≤ 2 * N := by dsimp [a]; omega
  have hb_le : b ≤ N := by dsimp [b]; omega
  have hqp2N : qp (2 * N) = qp a * ∏ j ∈ Ico a (2 * N), (1 - X ^ (j + 1)) := by
    unfold qp
    rw [← prod_range_mul_prod_Ico _ ha_le]
  have hqpN : qp N = qp b * ∏ j ∈ Ico b N, (1 - X ^ (j + 1)) := by
    unfold qp
    rw [← prod_range_mul_prod_Ico _ hb_le]
  have hkey := qbin_mul_qp (2 * N) r hr
  have hmul : (qbin (2 * N) r * qp N) * (qp a * qp b) =
      ((∏ j ∈ Ico a (2 * N), (1 - X ^ (j + 1))) * (∏ j ∈ Ico b N, (1 - X ^ (j + 1)))) *
        (qp a * qp b) := by
    calc
      (qbin (2 * N) r * qp N) * (qp a * qp b)
          = (qbin (2 * N) r * qp r * qp (2 * N - r)) * qp N := by rw [← hab]; ring
      _ = qp (2 * N) * qp N := by rw [hkey]
      _ = (qp a * ∏ j ∈ Ico a (2 * N), (1 - X ^ (j + 1))) *
            (qp b * ∏ j ∈ Ico b N, (1 - X ^ (j + 1))) := by rw [hqp2N, hqpN]
      _ = _ := by ring
  exact mul_right_cancel₀ (mul_ne_zero (qp_ne_zero a) (qp_ne_zero b)) hmul

/- ### Homogeneous q-binomial theorem in any commutative ring -/

private lemma tri_succ (r : ℕ) : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
  cases r with
  | zero => decide
  | succ k =>
    have hd : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(2 * t + 1) * t, by ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
    obtain ⟨m, hm⟩ := hd
    have h1 : (k + 2) * (k + 1) = 2 * (m + (k + 1)) := by nlinarith
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, h1, hm, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]

private lemma q_binomial_homog {R : Type*} [CommRing R] [Algebra ℤ R] (a u v : R) (n : ℕ) :
    (∏ j ∈ range n, (u + v * a ^ j)) =
      ∑ r ∈ range (n + 1), aeval a (qbin n r) * u ^ (n - r) * v ^ r * a ^ (r * (r - 1) / 2) := by
  induction n with
  | zero => simp [qbin]
  | succ n ih =>
    rw [prod_range_succ, ih, mul_add, sum_mul, sum_mul]
    have hfirst : (∑ r ∈ range (n + 1),
        aeval a (qbin n r) * u ^ (n - r) * v ^ r * a ^ (r * (r - 1) / 2) * u) =
        ∑ r ∈ range (n + 2),
          aeval a (qbin n r) * u ^ (n + 1 - r) * v ^ r * a ^ (r * (r - 1) / 2) := by
      conv_rhs => rw [sum_range_succ]
      rw [qbin_eq_zero_of_lt (by omega : n < n + 1), map_zero, zero_mul, zero_mul, zero_mul, add_zero]
      apply sum_congr rfl
      intro r hr
      have hrn : r ≤ n := by rw [mem_range] at hr; omega
      have hsub : n + 1 - r = (n - r) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have hsecond : (∑ r ∈ range (n + 1),
        aeval a (qbin n r) * u ^ (n - r) * v ^ r * a ^ (r * (r - 1) / 2) * (v * a ^ n)) =
        ∑ r ∈ range (n + 1),
          aeval a (X ^ (n - r) * qbin n r) * u ^ (n + 1 - (r + 1)) * v ^ (r + 1) *
            a ^ ((r + 1) * r / 2) := by
      apply sum_congr rfl
      intro r hr
      have hrn : r ≤ n := by rw [mem_range] at hr; omega
      have hsub : n + 1 - (r + 1) = n - r := by omega
      have hpow : a ^ (r * (r - 1) / 2) * a ^ n = a ^ (n - r) * a ^ ((r + 1) * r / 2) := by
        rw [← pow_add, ← pow_add, tri_succ r]
        congr 1; omega
      rw [hsub, map_mul, map_pow, aeval_X, pow_succ]
      calc
        aeval a (qbin n r) * u ^ (n - r) * v ^ r * a ^ (r * (r - 1) / 2) * (v * a ^ n)
            = aeval a (qbin n r) * u ^ (n - r) * (v ^ r * v) * (a ^ (r * (r - 1) / 2) * a ^ n) := by ring
        _ = aeval a (qbin n r) * u ^ (n - r) * (v ^ r * v) * (a ^ (n - r) * a ^ ((r + 1) * r / 2)) := by rw [hpow]
        _ = a ^ (n - r) * aeval a (qbin n r) * u ^ (n - r) * (v ^ r * v) * a ^ ((r + 1) * r / 2) := by ring
    rw [hfirst, hsecond]
    rw [sum_range_succ' _ (n + 1), sum_range_succ' _ (n + 1)]
    have h0 : aeval a (qbin n 0) * u ^ (n + 1 - 0) * v ^ 0 * a ^ (0 * (0 - 1) / 2) =
        aeval a (qbin (n + 1) 0) * u ^ (n + 1 - 0) * v ^ 0 * a ^ (0 * (0 - 1) / 2) := by
      cases n <;> simp [qbin]
    rw [add_right_comm, ← sum_add_distrib, h0]
    congr 1
    apply sum_congr rfl
    intro r _
    dsimp only [qbin]
    have hr1 : r + 1 - 1 = r := by omega
    rw [map_add, hr1]
    ring

/- ### Congruence of polynomials modulo X^M -/

private def PolyEqMod (M : ℕ) (p q : Polynomial ℤ) : Prop :=
  ∀ n < M, p.coeff n = q.coeff n

private lemma polyEqMod_refl (M : ℕ) (p : Polynomial ℤ) : PolyEqMod M p p :=
  fun _ _ => rfl

private lemma polyEqMod_symm {M : ℕ} {p q : Polynomial ℤ} (h : PolyEqMod M p q) :
    PolyEqMod M q p := fun n hn => (h n hn).symm

private lemma polyEqMod_trans {M : ℕ} {p q r : Polynomial ℤ}
    (h1 : PolyEqMod M p q) (h2 : PolyEqMod M q r) : PolyEqMod M p r :=
  fun n hn => (h1 n hn).trans (h2 n hn)

private lemma polyEqMod_mono {M₁ M₂ : ℕ} {p q : Polynomial ℤ} (hM : M₁ ≤ M₂)
    (h : PolyEqMod M₂ p q) : PolyEqMod M₁ p q :=
  fun n hn => h n (lt_of_lt_of_le hn hM)

private lemma polyEqMod_add {M : ℕ} {p₁ q₁ p₂ q₂ : Polynomial ℤ}
    (h1 : PolyEqMod M p₁ q₁) (h2 : PolyEqMod M p₂ q₂) : PolyEqMod M (p₁ + p₂) (q₁ + q₂) := by
  intro n hn
  rw [coeff_add, coeff_add, h1 n hn, h2 n hn]

private lemma polyEqMod_mul {M : ℕ} {p₁ q₁ p₂ q₂ : Polynomial ℤ}
    (h1 : PolyEqMod M p₁ q₁) (h2 : PolyEqMod M p₂ q₂) : PolyEqMod M (p₁ * p₂) (q₁ * q₂) := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro x hx
  have hxsum : x.1 + x.2 = n := by simpa using hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

private lemma polyEqMod_sum {ι : Type*} (s : Finset ι) {M : ℕ} (f g : ι → Polynomial ℤ)
    (h : ∀ i ∈ s, PolyEqMod M (f i) (g i)) :
    PolyEqMod M (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro n hn
  rw [finsetSum_coeff, finsetSum_coeff]
  exact sum_congr rfl (fun i hi => h i hi n hn)

private lemma polyEqMod_one_sub_X_pow {M k : ℕ} (hk : M ≤ k) :
    PolyEqMod M (1 - X ^ k) 1 := by
  intro n hn
  rw [coeff_sub, coeff_one, coeff_X_pow]
  have hne : n ≠ k := by omega
  simp [hne]

private lemma polyEqMod_prod_one_sub_X_pow {M a b d : ℕ} (_hd : 0 < d) (ha : M ≤ d * (a + 1)) :
    PolyEqMod M (∏ j ∈ Ico a b, (1 - X ^ (d * (j + 1)))) 1 := by
  induction b with
  | zero => simp [polyEqMod_refl]
  | succ b ih =>
    by_cases h : a ≤ b
    · have hIco : Ico a (b + 1) = insert b (Ico a b) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIco, prod_insert (by simp)]
      have hfactor : PolyEqMod M (1 - X ^ (d * (b + 1))) 1 :=
        polyEqMod_one_sub_X_pow (ha.trans (Nat.mul_le_mul_left d (by omega)))
      simpa using polyEqMod_mul hfactor ih
    · have hempty : Ico a (b + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hempty, prod_empty]
      exact polyEqMod_refl M 1

private lemma polyEqMod_mul_X_pow {K e : ℕ} {p q : Polynomial ℤ}
    (h : PolyEqMod K p q) : PolyEqMod (K + e) (p * X ^ e) (q * X ^ e) := by
  intro n hn
  by_cases hne : e ≤ n
  · rw [coeff_mul_X_pow', coeff_mul_X_pow', if_pos hne, if_pos hne]
    exact h (n - e) (by omega)
  · rw [coeff_mul_X_pow', coeff_mul_X_pow', if_neg hne, if_neg hne]

private lemma polyEqMod_qbin_eval {N r d : ℕ} (hd : 0 < d) (hr : r ≤ 2 * N) :
    let b := min r (2 * N - r)
    PolyEqMod (d * (b + 1)) (aeval (X ^ d : Polynomial ℤ) (qbin (2 * N) r) *
      aeval (X ^ d : Polynomial ℤ) (qp N)) 1 := by
  intro b
  have hq := congrArg (aeval (X ^ d : Polynomial ℤ)) (qbin_mul_qp_half N r hr)
  simp only [map_mul, map_prod, map_sub, map_one, map_pow, aeval_X, ← pow_mul] at hq
  rw [hq]
  have ha : b ≤ max r (2 * N - r) := min_le_max
  have h1 : PolyEqMod (d * (b + 1)) (∏ j ∈ Ico (max r (2 * N - r)) (2 * N), (1 - X ^ (d * (j + 1)))) 1 :=
    polyEqMod_prod_one_sub_X_pow hd (Nat.mul_le_mul_left d (by omega))
  have h2 : PolyEqMod (d * (b + 1)) (∏ j ∈ Ico b N, (1 - X ^ (d * (j + 1)))) 1 :=
    polyEqMod_prod_one_sub_X_pow hd le_rfl
  simpa using polyEqMod_mul h1 h2

/- ### Specialization 1: Euler's pentagonal number congruence -/

private lemma euler_pent_exp (N r : ℕ) (hr : r ≤ 2 * N) :
    let k : ℤ := (r : ℤ) - (N : ℤ)
    3 * N * (2 * N - r) + r + 3 * (r * (r - 1) / 2) =
      N * (9 * N - 1) / 2 + (k * (3 * k - 1) / 2).toNat := by
  intro k
  have hd1 : 2 ∣ r * (r - 1) := by
    cases r with
    | zero => exact ⟨0, rfl⟩
    | succ s =>
      have hs : s + 1 - 1 = s := by omega
      rw [hs]
      rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(2 * t + 1) * t, by ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
  have hd2 : 2 ∣ N * (9 * N - 1) := by
    cases N with
    | zero => exact ⟨0, rfl⟩
    | succ s =>
      have hsub : 9 * (s + 1) - 1 = 9 * s + 8 := by omega
      rw [hsub]
      rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(2 * t + 1) * (9 * t + 4), by ring⟩
      · exact ⟨(t + 1) * (18 * t + 17), by ring⟩
  have hk_nn : 0 ≤ k * (3 * k - 1) := by
    by_cases h : 0 ≤ k
    · rcases eq_or_lt_of_le h with h0 | hpos
      · rw [← h0]; norm_num
      · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hd3 : 2 ∣ k * (3 * k - 1) := by
    rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (6 * t - 1), by rw [ht]; ring⟩
    · exact ⟨(2 * t + 1) * (3 * t + 1), by rw [ht]; ring⟩
  obtain ⟨m1, hm1⟩ := hd1
  obtain ⟨m2, hm2⟩ := hd2
  obtain ⟨m3, hm3⟩ := hd3
  have hm3_nn : 0 ≤ m3 := by omega
  have h1 : r * (r - 1) / 2 = m1 := by rw [hm1, Nat.mul_div_cancel_left _ (by decide)]
  have h2 : N * (9 * N - 1) / 2 = m2 := by rw [hm2, Nat.mul_div_cancel_left _ (by decide)]
  have h3 : (k * (3 * k - 1) / 2).toNat = m3.toNat := by
    rw [hm3, Int.mul_ediv_cancel_left _ (by decide)]
  rw [h1, h2, h3]
  zify [hr, show 1 ≤ 9 * N ∨ N = 0 by omega]
  have hrm1 : (r : ℤ) * ((r - 1 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
    cases r <;> simp
  have hNm1 : (N : ℤ) * ((9 * N - 1 : ℕ) : ℤ) = (N : ℤ) * (9 * (N : ℤ) - 1) := by
    cases N <;> simp
  have hm1Z : (r : ℤ) * ((r : ℤ) - 1) = 2 * (m1 : ℤ) := by
    rw [← hrm1]; exact_mod_cast hm1
  have hm2Z : (N : ℤ) * (9 * (N : ℤ) - 1) = 2 * (m2 : ℤ) := by
    rw [← hNm1]; exact_mod_cast hm2
  have hm3Z : (m3.toNat : ℤ) = m3 := Int.toNat_of_nonneg hm3_nn
  rw [hm3Z]
  have hk_def : k = (r : ℤ) - (N : ℤ) := rfl
  rw [hk_def] at hm3
  nlinarith

private lemma euler_pent_lhs (N : ℕ) :
    (∏ j ∈ range (2 * N), ((X : Polynomial ℤ) ^ (3 * N) + (-X) * (X ^ 3) ^ j)) =
      (-1 : Polynomial ℤ) ^ N * X ^ (N * (9 * N - 1) / 2) *
        (∏ i ∈ range N, (1 - X ^ (3 * i + 2))) * (∏ i ∈ range N, (1 - X ^ (3 * i + 1))) := by
  have hsplit : (∏ j ∈ range (2 * N), ((X : Polynomial ℤ) ^ (3 * N) + (-X) * (X ^ 3) ^ j)) =
      (∏ j ∈ range N, (X ^ (3 * N) + (-X) * (X ^ 3) ^ j)) *
      (∏ j ∈ range N, (X ^ (3 * N) + (-X) * (X ^ 3) ^ (N + j))) := by
    have h2 : 2 * N = N + N := by omega
    rw [h2, prod_range_add]
  rw [hsplit]
  have hleft : (∏ j ∈ range N, ((X : Polynomial ℤ) ^ (3 * N) + (-X) * (X ^ 3) ^ j)) =
      (-1 : Polynomial ℤ) ^ N * X ^ (N * (3 * N - 1) / 2) *
        (∏ i ∈ range N, (1 - X ^ (3 * i + 2))) := by
    have hrew : (∏ j ∈ range N, ((X : Polynomial ℤ) ^ (3 * N) + (-X) * (X ^ 3) ^ j)) =
        ∏ j ∈ range N, ((-1 : Polynomial ℤ) * X ^ (3 * j + 1) * (1 - X ^ (3 * (N - 1 - j) + 2))) := by
      apply prod_congr rfl
      intro j hj
      have hjN : j < N := mem_range.mp hj
      have he1 : 3 * j + 1 + (3 * (N - 1 - j) + 2) = 3 * N := by omega
      rw [← pow_mul, mul_sub, mul_one, mul_assoc (-1 : Polynomial ℤ), ← pow_add, he1, pow_succ]
      ring
    rw [hrew, prod_mul_distrib, prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum]
    have hsum : ∀ M : ℕ, ∑ j ∈ range M, (3 * j + 1) = M * (3 * M - 1) / 2 := by
      intro M
      induction M with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih]
        have hd : 2 ∣ n * (3 * n - 1) := by
          cases n with
          | zero => exact ⟨0, rfl⟩
          | succ s =>
            have hs : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
            rw [hs]
            rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨(2 * t + 1) * (3 * t + 1), by ring⟩
            · exact ⟨(t + 1) * (6 * t + 5), by ring⟩
        obtain ⟨m, hm⟩ := hd
        have h1 : n * (3 * n - 1) / 2 = m := by rw [hm, Nat.mul_div_cancel_left _ (by decide)]
        have hs1 : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        have hm2 : (n + 1) * (3 * (n + 1) - 1) = 2 * (m + (3 * n + 1)) := by
          rw [hs1]
          cases n with
          | zero => simp at hm; omega
          | succ s =>
            have hs0 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
            rw [hs0] at hm; nlinarith
        rw [h1, hm2, Nat.mul_div_cancel_left _ (by decide)]
    have hrev : (∏ j ∈ range N, ((1 : Polynomial ℤ) - X ^ (3 * (N - 1 - j) + 2))) =
        ∏ i ∈ range N, (1 - X ^ (3 * i + 2)) := by
      refine Finset.prod_bij (fun j _ => N - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj ⊢; omega
      · intro a ha b hb hab; rw [mem_range] at ha hb; omega
      · intro i hi; rw [mem_range] at hi
        refine ⟨N - 1 - i, mem_range.mpr (by omega), by omega⟩
      · intro j hj; rfl
    rw [hsum N, hrev]
  have hright : (∏ j ∈ range N, ((X : Polynomial ℤ) ^ (3 * N) + (-X) * (X ^ 3) ^ (N + j))) =
      X ^ (3 * N ^ 2) * (∏ i ∈ range N, (1 - X ^ (3 * i + 1))) := by
    have hrew : (∏ j ∈ range N, ((X : Polynomial ℤ) ^ (3 * N) + (-X) * (X ^ 3) ^ (N + j))) =
        ∏ j ∈ range N, (X ^ (3 * N) * (1 - X ^ (3 * j + 1))) := by
      apply prod_congr rfl
      intro j _
      rw [← pow_mul, mul_sub, mul_one, ← pow_add]
      have he : 3 * N + (3 * j + 1) = 1 + 3 * (N + j) := by omega
      rw [he, pow_add, pow_one]
      ring
    rw [hrew, prod_mul_distrib, prod_const, card_range, ← pow_mul]
    congr 1
    congr 1
    ring
  rw [hleft, hright]
  have hpow : (X : Polynomial ℤ) ^ (N * (3 * N - 1) / 2) * X ^ (3 * N ^ 2) =
      X ^ (N * (9 * N - 1) / 2) := by
    rw [← pow_add]
    congr 1
    cases N with
    | zero => decide
    | succ s =>
      have hs1 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
      have hs2 : 9 * (s + 1) - 1 = 9 * s + 8 := by omega
      have hd : 2 ∣ (s + 1) * (3 * s + 2) := by
        rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(2 * t + 1) * (3 * t + 1), by ring⟩
        · exact ⟨(t + 1) * (6 * t + 5), by ring⟩
      obtain ⟨m, hm⟩ := hd
      have hm2 : (s + 1) * (9 * s + 8) = 2 * (m + 3 * (s + 1) ^ 2) := by nlinarith
      rw [hs1, hs2, hm, hm2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  calc
    (-1 : Polynomial ℤ) ^ N * X ^ (N * (3 * N - 1) / 2) * (∏ i ∈ range N, (1 - X ^ (3 * i + 2))) *
        (X ^ (3 * N ^ 2) * ∏ i ∈ range N, (1 - X ^ (3 * i + 1)))
        = (-1 : Polynomial ℤ) ^ N * (X ^ (N * (3 * N - 1) / 2) * X ^ (3 * N ^ 2)) *
          (∏ i ∈ range N, (1 - X ^ (3 * i + 2))) * (∏ i ∈ range N, (1 - X ^ (3 * i + 1))) := by ring
    _ = _ := by rw [hpow]

private lemma qp_three_mul (N : ℕ) :
    qp (3 * N) = (∏ i ∈ range N, (1 - X ^ (3 * i + 1))) *
      (∏ i ∈ range N, (1 - X ^ (3 * i + 2))) * aeval (X ^ 3 : Polynomial ℤ) (qp N) := by
  have hev : aeval (X ^ 3 : Polynomial ℤ) (qp N) = ∏ i ∈ range N, (1 - X ^ (3 * i + 3)) := by
    unfold qp
    simp only [map_prod, map_sub, map_one, map_pow, aeval_X, ← pow_mul]
    apply prod_congr rfl
    intro i _
    rfl
  rw [hev]
  clear hev
  induction N with
  | zero => simp [qp]
  | succ n ih =>
    have h3 : 3 * (n + 1) = 3 * n + 3 := by omega
    rw [h3, qp_succ, qp_succ, qp_succ, ih, prod_range_succ, prod_range_succ, prod_range_succ]
    ring

private lemma euler_pent_congr (N : ℕ) :
    PolyEqMod (3 * N + 1) (qp (3 * N))
      (∑ r ∈ range (2 * N + 1),
        (-1 : Polynomial ℤ) ^ (Int.natAbs ((r : ℤ) - N)) *
          X ^ ((((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat)) := by
  have hqb := q_binomial_homog (X ^ 3 : Polynomial ℤ) (X ^ (3 * N)) (-X) (2 * N)
  rw [euler_pent_lhs N] at hqb
  -- Simplify each RHS term to factor out (-1)^N * X^(N*(9*N-1)/2)
  have hrhs : (∑ r ∈ range (2 * N + 1),
      aeval (X ^ 3 : Polynomial ℤ) (qbin (2 * N) r) * (X ^ (3 * N)) ^ (2 * N - r) * (-X) ^ r *
        (X ^ 3) ^ (r * (r - 1) / 2)) =
      (-1 : Polynomial ℤ) ^ N * X ^ (N * (9 * N - 1) / 2) *
        ∑ r ∈ range (2 * N + 1),
          aeval (X ^ 3 : Polynomial ℤ) (qbin (2 * N) r) *
            (-1 : Polynomial ℤ) ^ (Int.natAbs ((r : ℤ) - N)) *
            X ^ ((((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r hr
    have hr2 : r ≤ 2 * N := by rw [mem_range] at hr; omega
    have hsign : (-1 : Polynomial ℤ) ^ r =
        (-1 : Polynomial ℤ) ^ N * (-1 : Polynomial ℤ) ^ (Int.natAbs ((r : ℤ) - N)) := by
      rw [← pow_add]
      have hpar : (N + Int.natAbs ((r : ℤ) - N)) % 2 = r % 2 := by omega
      have hmod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : Polynomial ℤ) ^ a = (-1 : Polynomial ℤ) ^ b := by
        intro a b hab
        rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hb : Even b := Nat.even_iff.mpr (by omega)
          obtain ⟨j, rfl⟩ := hb
          rw [Even.neg_one_pow ⟨k, rfl⟩, Even.neg_one_pow ⟨j, rfl⟩]
        · have hb : Odd b := Nat.odd_iff.mpr (by omega)
          obtain ⟨j, rfl⟩ := hb
          rw [Odd.neg_one_pow ⟨k, rfl⟩, Odd.neg_one_pow ⟨j, rfl⟩]
      exact (hmod _ _ hpar).symm
    have hnegX : (-X : Polynomial ℤ) ^ r = (-1 : Polynomial ℤ) ^ r * X ^ r := by
      rw [show (-X : Polynomial ℤ) = (-1) * X by ring, mul_pow]
    have hexp := euler_pent_exp N r hr2
    rw [hnegX, hsign, ← pow_mul, ← pow_mul]
    calc
      aeval (X ^ 3 : Polynomial ℤ) (qbin (2 * N) r) * X ^ (3 * N * (2 * N - r)) *
          ((-1) ^ N * (-1) ^ ((r : ℤ) - N).natAbs * X ^ r) * X ^ (3 * (r * (r - 1) / 2))
          = (-1) ^ N * (X ^ (3 * N * (2 * N - r)) * X ^ r * X ^ (3 * (r * (r - 1) / 2))) *
            (aeval (X ^ 3 : Polynomial ℤ) (qbin (2 * N) r) * (-1) ^ ((r : ℤ) - N).natAbs) := by ring
      _ = (-1) ^ N * X ^ (N * (9 * N - 1) / 2 + (((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat) *
            (aeval (X ^ 3 : Polynomial ℤ) (qbin (2 * N) r) * (-1) ^ ((r : ℤ) - N).natAbs) := by
          rw [← pow_add, ← pow_add, hexp]
      _ = _ := by rw [pow_add]; ring
  rw [hrhs] at hqb
  have hpre_ne : (-1 : Polynomial ℤ) ^ N * X ^ (N * (9 * N - 1) / 2) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero N (by norm_num)
    · exact pow_ne_zero _ X_ne_zero
  have hcancel : (∏ i ∈ range N, (1 - X ^ (3 * i + 2))) * (∏ i ∈ range N, (1 - X ^ (3 * i + 1))) =
      ∑ r ∈ range (2 * N + 1),
        aeval (X ^ 3 : Polynomial ℤ) (qbin (2 * N) r) *
          (-1 : Polynomial ℤ) ^ (Int.natAbs ((r : ℤ) - N)) *
          X ^ ((((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat) := by
    apply mul_left_cancel₀ hpre_ne
    calc
      (-1 : Polynomial ℤ) ^ N * X ^ (N * (9 * N - 1) / 2) *
          ((∏ i ∈ range N, (1 - X ^ (3 * i + 2))) * (∏ i ∈ range N, (1 - X ^ (3 * i + 1))))
          = (-1 : Polynomial ℤ) ^ N * X ^ (N * (9 * N - 1) / 2) *
            (∏ i ∈ range N, (1 - X ^ (3 * i + 2))) * (∏ i ∈ range N, (1 - X ^ (3 * i + 1))) := by ring
      _ = _ := hqb
  have hprod : qp (3 * N) = ∑ r ∈ range (2 * N + 1),
      (aeval (X ^ 3 : Polynomial ℤ) (qbin (2 * N) r) * aeval (X ^ 3 : Polynomial ℤ) (qp N)) *
        (-1 : Polynomial ℤ) ^ (Int.natAbs ((r : ℤ) - N)) *
        X ^ ((((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat) := by
    rw [qp_three_mul N, mul_comm (∏ i ∈ range N, (1 - X ^ (3 * i + 1))), hcancel, sum_mul]
    apply sum_congr rfl
    intro r _; ring
  rw [hprod]
  apply polyEqMod_sum
  intro r hr
  have hr2 : r ≤ 2 * N := by rw [mem_range] at hr; omega
  set k : ℤ := (r : ℤ) - N
  set b : ℕ := min r (2 * N - r)
  set e : ℕ := (k * (3 * k - 1) / 2).toNat
  have hqmod : PolyEqMod (3 * (b + 1))
      (aeval (X ^ 3 : Polynomial ℤ) (qbin (2 * N) r) * aeval (X ^ 3 : Polynomial ℤ) (qp N)) 1 :=
    polyEqMod_qbin_eval (by decide) hr2
  have hmul_sign : PolyEqMod (3 * (b + 1))
      ((aeval (X ^ 3 : Polynomial ℤ) (qbin (2 * N) r) * aeval (X ^ 3 : Polynomial ℤ) (qp N)) *
        (-1 : Polynomial ℤ) ^ k.natAbs)
      (1 * (-1 : Polynomial ℤ) ^ k.natAbs) :=
    polyEqMod_mul hqmod (polyEqMod_refl _ _)
  have hmulX := polyEqMod_mul_X_pow (e := e) hmul_sign
  rw [one_mul] at hmulX
  have hge : 3 * N + 1 ≤ 3 * (b + 1) + e := by
    have hb_eq : (b : ℤ) = (N : ℤ) - (k.natAbs : ℤ) := by
      dsimp [b, k]; omega
    have he_ge : 2 * (e : ℤ) ≥ 3 * (k.natAbs : ℤ) ^ 2 - (k.natAbs : ℤ) := by
      dsimp [e]
      have hd : 2 ∣ k * (3 * k - 1) := by
        rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (6 * t - 1), by rw [ht]; ring⟩
        · exact ⟨(2 * t + 1) * (3 * t + 1), by rw [ht]; ring⟩
      obtain ⟨m, hm⟩ := hd
      have hnn : 0 ≤ k * (3 * k - 1) := by
        by_cases h : 0 ≤ k
        · rcases eq_or_lt_of_le h with h0 | hpos
          · rw [← h0]; norm_num
          · exact mul_nonneg h (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      have hm_nn : 0 ≤ m := by omega
      have he_eq : ((k * (3 * k - 1) / 2).toNat : ℤ) = m := by
        rw [hm, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_of_nonneg hm_nn]
      rw [he_eq]
      have hsq : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
      have hk_le : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
      nlinarith
    have hquad : 3 * (k.natAbs : ℤ) ^ 2 - 7 * (k.natAbs : ℤ) + 6 ≥ 2 := by
      rcases le_or_gt k.natAbs 2 with hle | hgt
      · interval_cases k.natAbs <;> norm_num
      · have hgtZ : (2 : ℤ) < (k.natAbs : ℤ) := by exact_mod_cast hgt
        nlinarith
    omega
  exact polyEqMod_mono hge hmulX

/- ### Specialization 2: Jacobi's cube congruence -/

private lemma jacobi_cube_exp (N r : ℕ) (hr : r ≤ 2 * N) :
    let k : ℤ := (r : ℤ) - (N : ℤ)
    N * (2 * N - r) + r * (r - 1) / 2 =
      N * (3 * N - 1) / 2 + (k * (k - 1) / 2).toNat := by
  intro k
  have hd1 : 2 ∣ r * (r - 1) := by
    cases r with
    | zero => exact ⟨0, rfl⟩
    | succ s =>
      have hs : s + 1 - 1 = s := by omega
      rw [hs]
      rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(2 * t + 1) * t, by ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
  have hd2 : 2 ∣ N * (3 * N - 1) := by
    cases N with
    | zero => exact ⟨0, rfl⟩
    | succ s =>
      have hs : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
      rw [hs]
      rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(2 * t + 1) * (3 * t + 1), by ring⟩
      · exact ⟨(t + 1) * (6 * t + 5), by ring⟩
  have hd3 : 2 ∣ k * (k - 1) := by
    rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (2 * t - 1), by rw [ht]; ring⟩
    · exact ⟨(2 * t + 1) * t, by rw [ht]; ring⟩
  have hk_nn : 0 ≤ k * (k - 1) := by
    by_cases h : 1 ≤ k
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  obtain ⟨m1, hm1⟩ := hd1
  obtain ⟨m2, hm2⟩ := hd2
  obtain ⟨m3, hm3⟩ := hd3
  have hm3_nn : 0 ≤ m3 := by omega
  have h1 : r * (r - 1) / 2 = m1 := by rw [hm1, Nat.mul_div_cancel_left _ (by decide)]
  have h2 : N * (3 * N - 1) / 2 = m2 := by rw [hm2, Nat.mul_div_cancel_left _ (by decide)]
  have h3 : (k * (k - 1) / 2).toNat = m3.toNat := by
    rw [hm3, Int.mul_ediv_cancel_left _ (by decide)]
  rw [h1, h2, h3]
  zify [hr, show 1 ≤ 3 * N ∨ N = 0 by omega]
  have hrm1 : (r : ℤ) * ((r - 1 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) := by
    cases r <;> simp
  have hNm1 : (N : ℤ) * ((3 * N - 1 : ℕ) : ℤ) = (N : ℤ) * (3 * (N : ℤ) - 1) := by
    cases N <;> simp
  have hm1Z : (r : ℤ) * ((r : ℤ) - 1) = 2 * (m1 : ℤ) := by
    rw [← hrm1]; exact_mod_cast hm1
  have hm2Z : (N : ℤ) * (3 * (N : ℤ) - 1) = 2 * (m2 : ℤ) := by
    rw [← hNm1]; exact_mod_cast hm2
  have hm3Z : (m3.toNat : ℤ) = m3 := Int.toNat_of_nonneg hm3_nn
  rw [hm3Z]
  have hk_def : k = (r : ℤ) - (N : ℤ) := rfl
  rw [hk_def] at hm3
  nlinarith

private lemma deriv_eval_one_mul (H : Polynomial (Polynomial ℤ)) :
    (derivative ((1 - X) * H)).eval 1 = -H.eval 1 := by
  rw [derivative_mul, map_sub, derivative_one, derivative_X, zero_sub]
  simp

private lemma jacobi_cube_deriv_lhs (N : ℕ) (hN : 1 ≤ N) :
    let P : Polynomial (Polynomial ℤ) :=
      ∏ j ∈ range (2 * N), (C ((X : Polynomial ℤ) ^ N) + (-X : Polynomial (Polynomial ℤ)) * C ((X : Polynomial ℤ) ^ j))
    (derivative P).eval 1 =
      (-1 : Polynomial ℤ) ^ (N + 1) * X ^ (N * (3 * N - 1) / 2) * qp N * qp (N - 1) := by
  intro P
  have h2N : 2 * N = N + 1 + (N - 1) := by omega
  have hP_split : P = (1 - X) * (C ((X : Polynomial ℤ) ^ N) *
      (∏ j ∈ range N, (C ((X : Polynomial ℤ) ^ N) + (-X : Polynomial (Polynomial ℤ)) * C ((X : Polynomial ℤ) ^ j))) *
      (∏ i ∈ range (N - 1), (C ((X : Polynomial ℤ) ^ N) + (-X : Polynomial (Polynomial ℤ)) * C ((X : Polynomial ℤ) ^ (N + 1 + i))))) := by
    dsimp [P]
    rw [h2N, prod_range_add, prod_range_succ]
    have hmid : C ((X : Polynomial ℤ) ^ N) + (-X : Polynomial (Polynomial ℤ)) * C ((X : Polynomial ℤ) ^ N) =
        (1 - X) * C ((X : Polynomial ℤ) ^ N) := by ring
    rw [hmid]
    ring
  rw [hP_split, deriv_eval_one_mul]
  simp only [eval_mul, eval_C, eval_prod, eval_add, eval_neg, eval_X]
  have hleft : (∏ j ∈ range N, ((X : Polynomial ℤ) ^ N + (-1) * X ^ j)) =
      (-1 : Polynomial ℤ) ^ N * X ^ (N * (N - 1) / 2) * qp N := by
    have hrew : (∏ j ∈ range N, ((X : Polynomial ℤ) ^ N + (-1) * X ^ j)) =
        ∏ j ∈ range N, ((-1 : Polynomial ℤ) * X ^ j * (1 - X ^ (N - j))) := by
      apply prod_congr rfl
      intro j hj
      have hjN : j < N := mem_range.mp hj
      rw [mul_sub, mul_one, mul_assoc (-1 : Polynomial ℤ), ← pow_add, show j + (N - j) = N by omega]
      ring
    rw [hrew, prod_mul_distrib, prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum]
    have hsum : ∑ j ∈ range N, j = N * (N - 1) / 2 := Finset.sum_range_id N
    have hrev : (∏ j ∈ range N, ((1 : Polynomial ℤ) - X ^ (N - j))) = qp N := by
      unfold qp
      refine Finset.prod_bij (fun j _ => N - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj ⊢; omega
      · intro a ha b hb hab; rw [mem_range] at ha hb; omega
      · intro i hi; rw [mem_range] at hi
        refine ⟨N - 1 - i, mem_range.mpr (by omega), by omega⟩
      · intro j hj; rw [mem_range] at hj; congr 2; omega
    rw [hsum, hrev]
  have hright : (∏ i ∈ range (N - 1), ((X : Polynomial ℤ) ^ N + (-1) * X ^ (N + 1 + i))) =
      X ^ (N * (N - 1)) * qp (N - 1) := by
    have hrew : (∏ i ∈ range (N - 1), ((X : Polynomial ℤ) ^ N + (-1) * X ^ (N + 1 + i))) =
        ∏ i ∈ range (N - 1), (X ^ N * (1 - X ^ (i + 1))) := by
      apply prod_congr rfl
      intro i _
      rw [mul_sub, mul_one, ← pow_add, show N + (i + 1) = N + 1 + i by omega]
      ring
    rw [hrew, prod_mul_distrib, prod_const, card_range, ← pow_mul]
    rfl
  rw [hleft, hright]
  have hexp : N + N * (N - 1) / 2 + N * (N - 1) = N * (3 * N - 1) / 2 := by
    cases N with
    | zero => omega
    | succ s =>
      have hs1 : s + 1 - 1 = s := by omega
      have hs2 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
      have hd : 2 ∣ (s + 1) * s := by
        rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(2 * t + 1) * t, by ring⟩
        · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
      obtain ⟨m, hm⟩ := hd
      have hm2 : (s + 1) * (3 * s + 2) = 2 * (s + 1 + m + (s + 1) * s) := by nlinarith
      rw [hs1, hs2, hm, hm2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      omega
  rw [pow_succ (-1 : Polynomial ℤ) N]
  have hX : (X : Polynomial ℤ) ^ N * X ^ (N * (N - 1) / 2) * X ^ (N * (N - 1)) =
      X ^ (N * (3 * N - 1) / 2) := by
    rw [← pow_add, ← pow_add, hexp]
  calc
    -(X ^ N * ((-1) ^ N * X ^ (N * (N - 1) / 2) * qp N) * (X ^ (N * (N - 1)) * qp (N - 1)))
        = (-1) ^ N * (-1) * (X ^ N * X ^ (N * (N - 1) / 2) * X ^ (N * (N - 1))) * qp N * qp (N - 1) := by ring
    _ = _ := by rw [hX]

private lemma jacobi_cube_congr (N : ℕ) (hN : 1 ≤ N) :
    PolyEqMod N ((qp N) ^ 3)
      (∑ j ∈ range N, (-1 : Polynomial ℤ) ^ j * (2 * (j : Polynomial ℤ) + 1) * X ^ (j * (j + 1) / 2)) := by
  have hqb := q_binomial_homog (R := Polynomial (Polynomial ℤ)) (C (X : Polynomial ℤ)) (C ((X : Polynomial ℤ) ^ N)) (-X) (2 * N)
  have hCpow : ∀ k : ℕ, (C (X : Polynomial ℤ)) ^ k = C ((X : Polynomial ℤ) ^ k) := fun k => (map_pow C (X : Polynomial ℤ) k).symm
  have hP_eq : (∏ j ∈ range (2 * N), (C ((X : Polynomial ℤ) ^ N) + (-X : Polynomial (Polynomial ℤ)) * C ((X : Polynomial ℤ) ^ j))) =
      ∑ r ∈ range (2 * N + 1),
        C (qbin (2 * N) r * (X : Polynomial ℤ) ^ (N * (2 * N - r) + r * (r - 1) / 2)) * (-X : Polynomial (Polynomial ℤ)) ^ r := by
    have h1 : (∏ j ∈ range (2 * N), (C ((X : Polynomial ℤ) ^ N) + (-X : Polynomial (Polynomial ℤ)) * C ((X : Polynomial ℤ) ^ j))) =
        ∏ j ∈ range (2 * N), (C ((X : Polynomial ℤ) ^ N) + (-X : Polynomial (Polynomial ℤ)) * (C (X : Polynomial ℤ)) ^ j) := by
      apply prod_congr rfl; intro j _; rw [hCpow]
    rw [h1, hqb]
    apply sum_congr rfl
    intro r _
    have haev : aeval (C (X : Polynomial ℤ)) (qbin (2 * N) r) = C (qbin (2 * N) r) := by
      have hgen : ∀ p : Polynomial ℤ, aeval (C (X : Polynomial ℤ)) p = C p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, map_add, hp, hq]
        | monomial n a =>
          rw [aeval_monomial, hCpow, ← C_mul_X_pow_eq_monomial, map_mul]
          congr 1
      exact hgen _
    rw [haev, ← map_pow C (X ^ N), ← pow_mul, hCpow, pow_add, map_mul, map_mul]
    ring
  have hderiv := congrArg (fun Q => (derivative Q).eval 1) hP_eq
  rw [jacobi_cube_deriv_lhs N hN] at hderiv
  -- Compute derivative of RHS evaluated at 1
  have hrhs_deriv : (derivative (∑ r ∈ range (2 * N + 1),
      C (qbin (2 * N) r * X ^ (N * (2 * N - r) + r * (r - 1) / 2)) * (-X) ^ r)).eval 1 =
      ∑ r ∈ range (2 * N + 1),
        qbin (2 * N) r * X ^ (N * (2 * N - r) + r * (r - 1) / 2) * ((-1 : Polynomial ℤ) ^ r * (r : Polynomial ℤ)) := by
    rw [map_sum, eval_finsetSum]
    apply sum_congr rfl
    intro r _
    have hneg : (-X : Polynomial (Polynomial ℤ)) ^ r = C ((-1 : Polynomial ℤ) ^ r) * X ^ r := by
      rw [show (-X : Polynomial (Polynomial ℤ)) = C (-1) * X by rw [map_neg, map_one]; ring, mul_pow, ← map_pow]
    rw [hneg, ← mul_assoc, ← map_mul, derivative_C_mul_X_pow]
    simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    ring
  rw [hrhs_deriv] at hderiv
  -- Factor out (-1)^(N+1) * X^(N*(3*N-1)/2) from both sides
  have hsign_mod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : Polynomial ℤ) ^ a = (-1 : Polynomial ℤ) ^ b := by
    intro a b hab
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨j, rfl⟩ := Nat.even_iff.mpr (by omega : b % 2 = 0)
      rw [Even.neg_one_pow ⟨k, rfl⟩, Even.neg_one_pow ⟨j, rfl⟩]
    · obtain ⟨j, rfl⟩ := Nat.odd_iff.mpr (by omega : b % 2 = 1)
      rw [Odd.neg_one_pow ⟨k, rfl⟩, Odd.neg_one_pow ⟨j, rfl⟩]
  have hpre_ne : (-1 : Polynomial ℤ) ^ (N + 1) * X ^ (N * (3 * N - 1) / 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ X_ne_zero)
  -- Express qp N * qp (N - 1) as the canceled sum
  have hcancel : qp N * qp (N - 1) =
      ∑ r ∈ range (2 * N + 1),
        qbin (2 * N) r * ((-1 : Polynomial ℤ) ^ (r + N + 1) * (r : Polynomial ℤ)) *
          X ^ ((((r : ℤ) - N) * (((r : ℤ) - N) - 1) / 2).toNat) := by
    apply mul_left_cancel₀ hpre_ne
    calc
      (-1 : Polynomial ℤ) ^ (N + 1) * X ^ (N * (3 * N - 1) / 2) * (qp N * qp (N - 1))
          = (-1 : Polynomial ℤ) ^ (N + 1) * X ^ (N * (3 * N - 1) / 2) * qp N * qp (N - 1) := by ring
      _ = ∑ r ∈ range (2 * N + 1),
            qbin (2 * N) r * X ^ (N * (2 * N - r) + r * (r - 1) / 2) *
              ((-1 : Polynomial ℤ) ^ r * (r : Polynomial ℤ)) := hderiv
      _ = (-1 : Polynomial ℤ) ^ (N + 1) * X ^ (N * (3 * N - 1) / 2) *
          ∑ r ∈ range (2 * N + 1),
            qbin (2 * N) r * ((-1 : Polynomial ℤ) ^ (r + N + 1) * (r : Polynomial ℤ)) *
              X ^ ((((r : ℤ) - N) * (((r : ℤ) - N) - 1) / 2).toNat) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro r hr
        have hr2 : r ≤ 2 * N := by rw [mem_range] at hr; omega
        have hs : (-1 : Polynomial ℤ) ^ (N + 1) * (-1 : Polynomial ℤ) ^ (r + N + 1) = (-1 : Polynomial ℤ) ^ r := by
          rw [← pow_add]
          exact hsign_mod _ _ (by omega)
        rw [jacobi_cube_exp N r hr2, pow_add]
        calc
          qbin (2 * N) r * (X ^ (N * (3 * N - 1) / 2) *
              X ^ ((((r : ℤ) - N) * (((r : ℤ) - N) - 1) / 2).toNat)) *
              ((-1 : Polynomial ℤ) ^ r * (r : Polynomial ℤ))
              = qbin (2 * N) r * (X ^ (N * (3 * N - 1) / 2) *
                X ^ ((((r : ℤ) - N) * (((r : ℤ) - N) - 1) / 2).toNat)) *
                (((-1 : Polynomial ℤ) ^ (N + 1) * (-1 : Polynomial ℤ) ^ (r + N + 1)) * (r : Polynomial ℤ)) := by
                rw [hs]
          _ = _ := by ring
  -- Multiply by qp N and reduce mod X^N
  have hcube_mod : PolyEqMod N ((qp N) ^ 3) (qp N * qp (N - 1) * qp N) := by
    have h1 : qp N = qp (N - 1) * (1 - X ^ N) := by
      have hN1 : N - 1 + 1 = N := by omega
      conv_lhs => rw [← hN1, qp_succ, hN1]
    have h2 : (qp N) ^ 3 = (qp N * qp (N - 1) * qp N) * (1 - X ^ N) := by
      conv_lhs => rw [pow_succ, pow_two]
      conv_lhs => arg 1; arg 2; rw [h1]
      ring
    rw [h2]
    simpa using polyEqMod_mul (polyEqMod_refl N (qp N * qp (N - 1) * qp N)) (polyEqMod_one_sub_X_pow le_rfl)
  have hsum_mod : PolyEqMod N (qp N * qp (N - 1) * qp N)
      (∑ r ∈ range (2 * N + 1),
        ((-1 : Polynomial ℤ) ^ (r + N + 1) * (r : Polynomial ℤ)) *
          X ^ ((((r : ℤ) - N) * (((r : ℤ) - N) - 1) / 2).toNat)) := by
    rw [hcancel, sum_mul]
    apply polyEqMod_sum
    intro r hr
    have hr2 : r ≤ 2 * N := by rw [mem_range] at hr; omega
    set k : ℤ := (r : ℤ) - N
    set b : ℕ := min r (2 * N - r)
    set e : ℕ := (k * (k - 1) / 2).toNat
    have hqmod : PolyEqMod (b + 1) (qbin (2 * N) r * qp N) 1 := by
      have h := polyEqMod_qbin_eval (N := N) (r := r) (d := 1) (by decide) hr2
      simpa only [pow_one, one_mul, aeval_X_left, AlgHom.id_apply] using h
    have hmul_c : PolyEqMod (b + 1)
        ((qbin (2 * N) r * qp N) * ((-1 : Polynomial ℤ) ^ (r + N + 1) * (r : Polynomial ℤ)))
        (1 * ((-1 : Polynomial ℤ) ^ (r + N + 1) * (r : Polynomial ℤ))) :=
      polyEqMod_mul hqmod (polyEqMod_refl _ _)
    have hmulX := polyEqMod_mul_X_pow (e := e) hmul_c
    rw [one_mul] at hmulX
    have hge : N ≤ b + 1 + e := by
      have hb_eq : (b : ℤ) = (N : ℤ) - (k.natAbs : ℤ) := by dsimp [b, k]; omega
      have he_ge : 2 * (e : ℤ) ≥ (k.natAbs : ℤ) ^ 2 - (k.natAbs : ℤ) := by
        dsimp [e]
        have hd : 2 ∣ k * (k - 1) := by
          rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨t * (2 * t - 1), by rw [ht]; ring⟩
          · exact ⟨(2 * t + 1) * t, by rw [ht]; ring⟩
        obtain ⟨m, hm⟩ := hd
        have hnn : 0 ≤ k * (k - 1) := by
          by_cases h : 1 ≤ k
          · exact mul_nonneg (by omega) (by omega)
          · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        have hm_nn : 0 ≤ m := by omega
        have he_eq : ((k * (k - 1) / 2).toNat : ℤ) = m := by
          rw [hm, Int.mul_ediv_cancel_left _ (by decide), Int.toNat_of_nonneg hm_nn]
        rw [he_eq]
        have hsq : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
        have hk_le : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
        nlinarith
      have hquad : (k.natAbs : ℤ) ^ 2 - 3 * (k.natAbs : ℤ) + 2 ≥ 0 := by
        rcases le_or_gt k.natAbs 2 with hle | hgt
        · interval_cases k.natAbs <;> norm_num
        · have hgtZ : (2 : ℤ) < (k.natAbs : ℤ) := by exact_mod_cast hgt
          nlinarith
      omega
    have hrew : qbin (2 * N) r * ((-1 : Polynomial ℤ) ^ (r + N + 1) * (r : Polynomial ℤ)) * X ^ e * qp N =
        (qbin (2 * N) r * qp N) * ((-1 : Polynomial ℤ) ^ (r + N + 1) * (r : Polynomial ℤ)) * X ^ e := by
      ring
    rw [hrew]
    exact polyEqMod_mono hge hmulX
  -- Pair terms r = N + j + 1 and r = N - j for j in range N (r = 0 has factor 0!)
  have hpair : (∑ r ∈ range (2 * N + 1),
      ((-1 : Polynomial ℤ) ^ (r + N + 1) * (r : Polynomial ℤ)) *
        X ^ ((((r : ℤ) - N) * (((r : ℤ) - N) - 1) / 2).toNat)) =
      ∑ j ∈ range N, (-1 : Polynomial ℤ) ^ j * (2 * (j : Polynomial ℤ) + 1) * X ^ (j * (j + 1) / 2) := by
    let F (r : ℕ) : Polynomial ℤ :=
      ((-1 : Polynomial ℤ) ^ (r + N + 1) * (r : Polynomial ℤ)) *
        X ^ ((((r : ℤ) - N) * (((r : ℤ) - N) - 1) / 2).toNat)
    change ∑ r ∈ range (2 * N + 1), F r = _
    rw [sum_range_succ' F (2 * N)]
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, add_zero]
    have h2 : 2 * N = N + N := by omega
    rw [h2, sum_range_add]
    have hlow : (∑ j ∈ range N, F (j + 1)) = ∑ j ∈ range N, F (N - j) := by
      refine Finset.sum_bij (fun j _ => N - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj ⊢; omega
      · intro a ha b hb hab; rw [mem_range] at ha hb; omega
      · intro i hi; rw [mem_range] at hi; refine ⟨N - 1 - i, mem_range.mpr (by omega), by omega⟩
      · intro j hj; rw [mem_range] at hj; congr 1; omega
    have hhigh : (∑ j ∈ range N, F (N + j + 1)) = ∑ j ∈ range N, F (N + j + 1) := rfl
    rw [hlow, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hjN : j < N := mem_range.mp hj
    dsimp only [F]
    have he1 : (((N - j : ℕ) : ℤ) - N) * ((((N - j : ℕ) : ℤ) - N) - 1) =
        (((j * (j + 1) : ℕ) : ℤ)) := by
      have : ((N - j : ℕ) : ℤ) = (N : ℤ) - j := by omega
      rw [this]; push_cast; ring
    have he2 : (((N + j + 1 : ℕ) : ℤ) - N) * ((((N + j + 1 : ℕ) : ℤ) - N) - 1) =
        (((j * (j + 1) : ℕ) : ℤ)) := by
      push_cast; ring
    have hto1 : ((((N - j : ℕ) : ℤ) - N) * ((((N - j : ℕ) : ℤ) - N) - 1) / 2).toNat = j * (j + 1) / 2 := by
      rw [he1]; change (((j * (j + 1) : ℕ) : ℤ) / ((2 : ℕ) : ℤ)).toNat = _
      rw [← Int.natCast_ediv, Int.toNat_natCast]
    have hto2 : ((((N + j + 1 : ℕ) : ℤ) - N) * ((((N + j + 1 : ℕ) : ℤ) - N) - 1) / 2).toNat = j * (j + 1) / 2 := by
      rw [he2]; change (((j * (j + 1) : ℕ) : ℤ) / ((2 : ℕ) : ℤ)).toNat = _
      rw [← Int.natCast_ediv, Int.toNat_natCast]
    have hs1 : (-1 : Polynomial ℤ) ^ (N - j + N + 1) = -((-1 : Polynomial ℤ) ^ j) := by
      have := hsign_mod (N - j + N + 1) (j + 1) (by omega)
      rw [this, pow_succ]; ring
    have hs2 : (-1 : Polynomial ℤ) ^ (N + j + 1 + N + 1) = (-1 : Polynomial ℤ) ^ j :=
      hsign_mod (N + j + 1 + N + 1) j (by omega)
    rw [hto1, hto2, hs1, hs2]
    have hsubN : ((N - j : ℕ) : Polynomial ℤ) = (N : Polynomial ℤ) - (j : Polynomial ℤ) := by
      have : (N - j) + j = N := by omega
      have hcast : ((N - j : ℕ) : Polynomial ℤ) + (j : Polynomial ℤ) = (N : Polynomial ℤ) := by
        exact_mod_cast this
      linear_combination hcast
    rw [hsubN]
    push_cast
    ring
  rw [← hpair]
  exact polyEqMod_trans hcube_mod hsum_mod

/- ### Reducing mod 2 and transferring to PowerSeries (ZMod 2) -/

private lemma pent_coeff_eq_euler (N m : ℕ) (hm : m ≤ 3 * N) :
    let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
      if ∃ k : ℤ, 2 * (n : ℤ) = k * (3 * k - 1) then 1 else 0
    PowerSeries.coeff m pent = ((qp (3 * N)).coeff m : ZMod 2) := by
  intro pent
  have heul := euler_pent_congr N m (by omega)
  rw [heul, finsetSum_coeff]
  have hpent : PowerSeries.coeff m pent =
      if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0 := by
    simp [pent]
  rw [hpent]
  have hcast_sum : ((∑ r ∈ range (2 * N + 1),
      ((-1 : Polynomial ℤ) ^ ((r : ℤ) - N).natAbs *
        X ^ ((((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat)).coeff m : ℤ) : ZMod 2) =
      ∑ r ∈ range (2 * N + 1),
        if (((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat = m then (1 : ZMod 2) else 0 := by
    push_cast
    apply sum_congr rfl
    intro r _
    have hcoeff : ((-1 : Polynomial ℤ) ^ ((r : ℤ) - N).natAbs *
        X ^ ((((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat)).coeff m =
        if (((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat = m then
          (-1 : ℤ) ^ ((r : ℤ) - N).natAbs
        else 0 := by
      rw [show (-1 : Polynomial ℤ) ^ ((r : ℤ) - N).natAbs = C ((-1 : ℤ) ^ ((r : ℤ) - N).natAbs) by
        rw [map_pow, map_neg, map_one]]
      rw [coeff_C_mul_X_pow]
      by_cases h : m = (((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [hcoeff]
    split_ifs
    · have hneg1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
      push_cast [hneg1]
      simp
    · simp
  rw [hcast_sum]
  -- Show the condition (((r:ℤ) - N)*(3*((r:ℤ) - N) - 1)/2).toNat = m holds for at most one r,
  -- and exists iff ∃ k : ℤ, 2 * m = k * (3 * k - 1)
  have hiff : ∀ r ∈ range (2 * N + 1),
      ((((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) / 2).toNat = m) ↔
        2 * (m : ℤ) = ((r : ℤ) - N) * (3 * ((r : ℤ) - N) - 1) := by
    intro r _
    set k : ℤ := (r : ℤ) - N
    have hd : 2 ∣ k * (3 * k - 1) := by
      rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (6 * t - 1), by rw [ht]; ring⟩
      · exact ⟨(2 * t + 1) * (3 * t + 1), by rw [ht]; ring⟩
    obtain ⟨q, hq⟩ := hd
    have hnn : 0 ≤ k * (3 * k - 1) := by
      by_cases h : 0 ≤ k
      · rcases eq_or_lt_of_le h with h0 | hpos
        · rw [← h0]; norm_num
        · exact mul_nonneg h (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hq_nn : 0 ≤ q := by omega
    rw [hq, Int.mul_ediv_cancel_left _ (by decide)]
    omega
  have hinj : ∀ k₁ k₂ : ℤ, k₁ * (3 * k₁ - 1) = k₂ * (3 * k₂ - 1) → k₁ = k₂ := by
    intro k₁ k₂ heq
    have hfac : (k₁ - k₂) * (3 * (k₁ + k₂) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · omega
    · omega
  by_cases hex : ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1)
  · rw [if_pos hex]
    obtain ⟨k, hk⟩ := hex
    have hk_bd : - (N : ℤ) ≤ k ∧ k ≤ (N : ℤ) := by
      have hle : k * (3 * k - 1) ≤ 6 * (N : ℤ) := by omega
      have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
      constructor
      · by_contra hlt
        have : (N : ℤ) + 1 ≤ -k := by omega
        nlinarith
      · by_contra hgt
        have hkN : (N : ℤ) + 1 ≤ k := by omega
        have hmul : 0 ≤ (k - ((N : ℤ) + 1)) * (3 * k + 3 * (N : ℤ) + 2) := mul_nonneg (by omega) (by omega)
        nlinarith [sq_nonneg ((N : ℤ) - 1), sq_nonneg (N : ℤ)]
    let r₀ : ℕ := (k + N).toNat
    have hr₀_mem : r₀ ∈ range (2 * N + 1) := by
      rw [mem_range]; dsimp [r₀]; omega
    have hr₀_k : (r₀ : ℤ) - N = k := by dsimp [r₀]; omega
    symm
    rw [Finset.sum_eq_single r₀]
    · rw [if_pos ((hiff r₀ hr₀_mem).mpr (by rw [hr₀_k]; exact hk))]
    · intro r hr hne
      rw [if_neg]
      intro hcond
      have h1 := (hiff r hr).mp hcond
      have heq := hinj ((r : ℤ) - N) k (by linarith)
      apply hne
      dsimp [r₀]; omega
    · intro h; exact (h hr₀_mem).elim
  · rw [if_neg hex]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    rw [if_neg]
    intro hcond
    exact hex ⟨(r : ℤ) - N, (hiff r hr).mp hcond⟩

private lemma poly_cube_coeff_eq_ps_cube_coeff (P : Polynomial ℤ) (F : PowerSeries (ZMod 2))
    (m : ℕ) (hmatch : ∀ n ≤ m, PowerSeries.coeff n F = (P.coeff n : ZMod 2)) :
    PowerSeries.coeff m (F ^ 3) = ((P ^ 3).coeff m : ZMod 2) := by
  have hmul : ∀ (A B : Polynomial ℤ) (f g : PowerSeries (ZMod 2)),
      (∀ n ≤ m, PowerSeries.coeff n f = (A.coeff n : ZMod 2)) →
      (∀ n ≤ m, PowerSeries.coeff n g = (B.coeff n : ZMod 2)) →
      ∀ n ≤ m, PowerSeries.coeff n (f * g) = ((A * B).coeff n : ZMod 2) := by
    intro A B f g hf hg n hn
    rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
    push_cast
    apply sum_congr rfl
    intro x hx
    have hxsum : x.1 + x.2 = n := by simpa [Finset.mem_antidiagonal] using hx
    rw [hf x.1 (by omega), hg x.2 (by omega)]
  have hsq := hmul P P F F hmatch hmatch
  have hcube := hmul (P * P) P (F * F) F hsq hmatch m le_rfl
  have hF3 : F ^ 3 = F * F * F := by ring
  have hP3 : P ^ 3 = P * P * P := by ring
  rw [hF3, hP3]
  exact hcube

theorem main_proof : OMA.R_PartitionParity_ahlgren_odd_R1_H1_R1.H1 := by
  intro m
  set pent : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    if ∃ k : ℤ, 2 * (n : ℤ) = k * (3 * k - 1) then 1 else 0
  set N : ℕ := m + 1
  have hmatch : ∀ n ≤ m, PowerSeries.coeff n pent = ((qp (3 * N)).coeff n : ZMod 2) :=
    fun n hn => pent_coeff_eq_euler N n (by omega)
  rw [poly_cube_coeff_eq_ps_cube_coeff (qp (3 * N)) pent m hmatch]
  have hjac := jacobi_cube_congr (3 * N) (by omega) m (by omega)
  rw [hjac, finsetSum_coeff]
  have hcast_sum : ((∑ j ∈ range (3 * N),
      ((-1 : Polynomial ℤ) ^ j * (2 * (j : Polynomial ℤ) + 1) * X ^ (j * (j + 1) / 2)).coeff m : ℤ) : ZMod 2) =
      ∑ j ∈ range (3 * N), if j * (j + 1) / 2 = m then (1 : ZMod 2) else 0 := by
    push_cast
    apply sum_congr rfl
    intro j _
    have hcoeff : ((-1 : Polynomial ℤ) ^ j * (2 * (j : Polynomial ℤ) + 1) * X ^ (j * (j + 1) / 2)).coeff m =
        if j * (j + 1) / 2 = m then (-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) else 0 := by
      have hC : (-1 : Polynomial ℤ) ^ j * (2 * (j : Polynomial ℤ) + 1) =
          C ((-1 : ℤ) ^ j * (2 * (j : ℤ) + 1)) := by
        simp [map_mul, map_add, map_pow]
      rw [hC, coeff_C_mul_X_pow]
      by_cases h : m = j * (j + 1) / 2
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [hcoeff]
    split_ifs
    · have h2 : (2 : ZMod 2) = 0 := by decide
      have hneg1 : (-1 : ZMod 2) = 1 := by decide
      push_cast
      rw [hneg1, h2]
      simp
    · simp
  rw [hcast_sum]
  have hiff : ∀ j : ℕ, j * (j + 1) / 2 = m ↔ 2 * m = j * (j + 1) := by
    intro j
    have hd : 2 ∣ j * (j + 1) := by
      rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
    obtain ⟨q, hq⟩ := hd
    rw [hq, Nat.mul_div_cancel_left _ (by decide)]
    omega
  have hinj : ∀ j₁ j₂ : ℕ, j₁ * (j₁ + 1) = j₂ * (j₂ + 1) → j₁ = j₂ := by
    intro j₁ j₂ heq
    rcases lt_trichotomy j₁ j₂ with hlt | heq' | hgt
    · nlinarith
    · exact heq'
    · nlinarith
  by_cases hex : ∃ j : ℕ, 2 * m = j * (j + 1)
  · rw [if_pos hex]
    obtain ⟨j₀, hj₀⟩ := hex
    have hj₀_lt : j₀ < 3 * N := by
      have hNdef : N = m + 1 := rfl
      nlinarith
    rw [Finset.sum_eq_single j₀]
    · rw [if_pos ((hiff j₀).mpr hj₀)]
    · intro j _ hne
      rw [if_neg]
      intro hcond
      have h1 := (hiff j).mp hcond
      exact hne (hinj j j₀ (by omega))
    · intro h; exact (h (mem_range.mpr hj₀_lt)).elim
  · rw [if_neg hex]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro hcond
    exact hex ⟨j, (hiff j).mp hcond⟩

end OMA.P_PartitionParity_pent3

theorem OMA.solution : OMA.R_PartitionParity_ahlgren_odd_R1_H1_R1.H1 :=
  OMA.P_PartitionParity_pent3.main_proof
