import OMAReductions.R_arxiv_2609_28509_R1

-- Step arxiv-2609.28509.R1.H2: Second Rogers-Ramanujan identity in theta form
-- Credit: @cubejod

namespace OMA.P_arxiv_2609_28509_R1_H2

open Filter Topology BigOperators Finset

/-! ### Real q-Pochhammer products and infinite product via exp/log -/

private def poch (q a : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ range n, (1 - a * q ^ (j + 1))

private def qpoch (q : ℝ) (n : ℕ) : ℝ := poch q 1 n

private lemma poch_zero (q a : ℝ) : poch q a 0 = 1 := by
  simp [poch]

private lemma poch_succ (q a : ℝ) (n : ℕ) :
    poch q a (n + 1) = poch q a n * (1 - a * q ^ (n + 1)) := by
  simp [poch, prod_range_succ]

private lemma poch_mul_shift (q a : ℝ) (n : ℕ) :
    (1 - a * q) * poch q (a * q) n = poch q a (n + 1) := by
  unfold poch
  rw [prod_range_succ']
  simp only [zero_add, pow_one, mul_comm (1 - a * q)]
  congr 1
  apply prod_congr rfl
  intro j _
  ring

private lemma poch_mul_shift2 (q a : ℝ) (n : ℕ) :
    (1 - a * q) * (1 - a * q ^ 2) * poch q (a * q ^ 2) n = poch q a (n + 2) := by
  have h1 := poch_mul_shift q (a * q) n
  have h2 := poch_mul_shift q a (n + 1)
  have h3 : a * q * q = a * q ^ 2 := by ring
  rw [h3] at h1
  calc
    (1 - a * q) * (1 - a * q ^ 2) * poch q (a * q ^ 2) n
        = (1 - a * q) * ((1 - a * q ^ 2) * poch q (a * q ^ 2) n) := by ring
    _ = (1 - a * q) * poch q (a * q) (n + 1) := by rw [h1]
    _ = poch q a (n + 2) := h2

private lemma one_sub_pos {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : ℕ) : 0 < 1 - a * q ^ (n + 1) := by
  have hqn : q ^ (n + 1) ≤ q := pow_le_of_le_one hq0.le hq1.le (Nat.succ_ne_zero n)
  have hmul : a * q ^ (n + 1) ≤ q := by nlinarith [pow_pos hq0 (n + 1)]
  linarith

private lemma one_sub_le_one {q a : ℝ} (hq0 : 0 < q) (ha0 : 0 ≤ a) (n : ℕ) :
    1 - a * q ^ (n + 1) ≤ 1 := by
  have : 0 ≤ a * q ^ (n + 1) := mul_nonneg ha0 (pow_nonneg hq0.le _)
  linarith

private lemma poch_pos {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : ℕ) : 0 < poch q a n := by
  apply prod_pos
  intro j _
  exact one_sub_pos hq0 hq1 ha0 ha1 j

private lemma poch_le_one {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : ℕ) : poch q a n ≤ 1 := by
  apply prod_le_one
  · intro j _; exact (one_sub_pos hq0 hq1 ha0 ha1 j).le
  · intro j _; exact one_sub_le_one hq0 ha0 j

private lemma log_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    -(u / (1 - u)) ≤ Real.log (1 - u) ∧ Real.log (1 - u) ≤ 0 := by
  have h1u : 0 < 1 - u := by linarith
  refine ⟨?_, Real.log_nonpos h1u.le (by linarith)⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at h
  have hEq : (1 - u)⁻¹ - 1 = u / (1 - u) := by
    field_simp [h1u.ne']
    ring
  linarith

private lemma log_factor_bounds {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (n : ℕ) :
    -(a / (1 - q)) * q ^ (n + 1) ≤ Real.log (1 - a * q ^ (n + 1)) ∧
      Real.log (1 - a * q ^ (n + 1)) ≤ 0 := by
  have hqn : q ^ (n + 1) ≤ q := pow_le_of_le_one hq0.le hq1.le (Nat.succ_ne_zero n)
  have hu0 : 0 ≤ a * q ^ (n + 1) := mul_nonneg ha0 (pow_nonneg hq0.le _)
  have hu1 : a * q ^ (n + 1) ≤ q := by nlinarith [pow_pos hq0 (n + 1)]
  obtain ⟨hlo, hhi⟩ := log_one_sub_bounds hu0 (hu1.trans_lt hq1)
  refine ⟨?_, hhi⟩
  have hdiv : a * q ^ (n + 1) / (1 - a * q ^ (n + 1)) ≤ a * q ^ (n + 1) / (1 - q) :=
    div_le_div_of_nonneg_left hu0 (by linarith) (by linarith)
  have heq : a * q ^ (n + 1) / (1 - q) = (a / (1 - q)) * q ^ (n + 1) := by ring
  linarith

private lemma summable_geom_shift {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ => q ^ (n + 1)) := by
  have h := (summable_geometric_of_lt_one hq0.le hq1).mul_left q
  simpa [pow_succ'] using h

private lemma tsum_geom_shift {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' n : ℕ, q ^ (n + 1)) = q / (1 - q) := by
  calc
    (∑' n : ℕ, q ^ (n + 1)) = ∑' n : ℕ, q * q ^ n := by
      congr 1; funext n; ring
    _ = q * ∑' n : ℕ, q ^ n := tsum_mul_left
    _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0.le hq1]
    _ = q / (1 - q) := by rw [div_eq_mul_inv]

private lemma summable_log_factor {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Summable (fun n : ℕ => Real.log (1 - a * q ^ (n + 1))) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (a / (1 - q)) * q ^ (n + 1))
    ((summable_geom_shift hq0 hq1).mul_left _) ?_
  intro n
  obtain ⟨hlo, hhi⟩ := log_factor_bounds hq0 hq1 ha0 ha1 n
  rw [Real.norm_eq_abs, abs_of_nonpos hhi]
  linarith

private noncomputable def pochInf (q a : ℝ) : ℝ :=
  Real.exp (∑' n : ℕ, Real.log (1 - a * q ^ (n + 1)))

private lemma pochInf_pos (q a : ℝ) : 0 < pochInf q a := Real.exp_pos _

private lemma pochInf_zero (q : ℝ) : pochInf q 0 = 1 := by
  simp [pochInf]

private lemma pochInf_eq_mul_shift {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    pochInf q a = (1 - a * q) * pochInf q (a * q) := by
  unfold pochInf
  have hs := summable_log_factor hq0 hq1 ha0 ha1
  rw [hs.tsum_eq_zero_add, Real.exp_add, pow_one,
    Real.exp_log (by simpa [pow_one] using one_sub_pos hq0 hq1 ha0 ha1 0)]
  have hfn : (fun n : ℕ => Real.log (1 - a * q ^ (n + 1 + 1))) =
      (fun n : ℕ => Real.log (1 - a * q * q ^ (n + 1))) := by
    funext n
    congr 2
    ring
  rw [hfn]

private lemma pochInf_eq_mul_shift2 {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    pochInf q a = (1 - a * q) * (1 - a * q ^ 2) * pochInf q (a * q ^ 2) := by
  have haq0 : 0 ≤ a * q := mul_nonneg ha0 hq0.le
  have haq1 : a * q ≤ 1 := by nlinarith
  rw [pochInf_eq_mul_shift hq0 hq1 ha0 ha1, pochInf_eq_mul_shift hq0 hq1 haq0 haq1]
  have h1 : a * q * q = a * q ^ 2 := by ring
  rw [h1]
  ring

private lemma poch_ge_exp {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    Real.exp (-(q / (1 - q) ^ 2)) ≤ poch q a n := by
  have hlog : Real.log (poch q a n) = ∑ j ∈ range n, Real.log (1 - a * q ^ (j + 1)) := by
    unfold poch
    rw [Real.log_prod]
    intro j _
    exact (one_sub_pos hq0 hq1 ha0 ha1 j).ne'
  rw [← Real.exp_log (poch_pos hq0 hq1 ha0 ha1 n), hlog]
  apply Real.exp_le_exp.mpr
  have hsum_le : -(a / (1 - q)) * ∑ j ∈ range n, q ^ (j + 1) ≤
      ∑ j ∈ range n, Real.log (1 - a * q ^ (j + 1)) := by
    rw [mul_sum]
    exact sum_le_sum (fun j _ => (log_factor_bounds hq0 hq1 ha0 ha1 j).1)
  have hpart : ∑ j ∈ range n, q ^ (j + 1) ≤ q / (1 - q) := by
    rw [← tsum_geom_shift hq0 hq1]
    exact (summable_geom_shift hq0 hq1).sum_le_tsum (range n) (fun j _ => pow_nonneg hq0.le _)
  have ha_div : a / (1 - q) ≤ 1 / (1 - q) :=
    div_le_div_of_nonneg_right ha1 (by linarith)
  have hq_nonneg : 0 ≤ q / (1 - q) := div_nonneg hq0.le (by linarith)
  have hsum_nonneg : 0 ≤ ∑ j ∈ range n, q ^ (j + 1) := sum_nonneg (fun j _ => pow_nonneg hq0.le _)
  have h1 : (a / (1 - q)) * ∑ j ∈ range n, q ^ (j + 1) ≤ (1 / (1 - q)) * (q / (1 - q)) :=
    mul_le_mul ha_div hpart hsum_nonneg (by positivity)
  have h2 : (1 / (1 - q)) * (q / (1 - q)) = q / (1 - q) ^ 2 := by
    rw [div_mul_div_comm, one_mul, sq]
  linarith

private lemma pochInf_ge_exp {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.exp (-(q / (1 - q) ^ 2)) ≤ pochInf q a := by
  unfold pochInf
  apply Real.exp_le_exp.mpr
  have hs := summable_log_factor hq0 hq1 ha0 ha1
  have hgeom := (summable_geom_shift hq0 hq1).mul_left (-(a / (1 - q)))
  have hle : (∑' n : ℕ, (-(a / (1 - q))) * q ^ (n + 1)) ≤
      ∑' n : ℕ, Real.log (1 - a * q ^ (n + 1)) :=
    hgeom.tsum_le_tsum (fun n => (log_factor_bounds hq0 hq1 ha0 ha1 n).1) hs
  rw [tsum_mul_left, tsum_geom_shift hq0 hq1] at hle
  have h1 : (a / (1 - q)) * (q / (1 - q)) ≤ (1 / (1 - q)) * (q / (1 - q)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha1 (by linarith))
      (div_nonneg hq0.le (by linarith))
  have h2 : (1 / (1 - q)) * (q / (1 - q)) = q / (1 - q) ^ 2 := by
    rw [div_mul_div_comm, one_mul, sq]
  linarith

private lemma one_sub_pochInf_le {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ 1 - pochInf q a ∧ 1 - pochInf q a ≤ a * (q / (1 - q) ^ 2) := by
  have hs := summable_log_factor hq0 hq1 ha0 ha1
  have hsum_le0 : (∑' n : ℕ, Real.log (1 - a * q ^ (n + 1))) ≤ 0 :=
    tsum_nonpos (fun n => (log_factor_bounds hq0 hq1 ha0 ha1 n).2)
  have hgeom := (summable_geom_shift hq0 hq1).mul_left (-(a / (1 - q)))
  have hsum_ge : -(a * (q / (1 - q) ^ 2)) ≤ ∑' n : ℕ, Real.log (1 - a * q ^ (n + 1)) := by
    have hle := hgeom.tsum_le_tsum (fun n => (log_factor_bounds hq0 hq1 ha0 ha1 n).1) hs
    rw [tsum_mul_left, tsum_geom_shift hq0 hq1] at hle
    have heq : -(a / (1 - q)) * (q / (1 - q)) = -(a * (q / (1 - q) ^ 2)) := by
      rw [neg_mul, div_mul_div_comm, sq, mul_div_assoc]
    linarith
  refine ⟨?_, ?_⟩
  · have : pochInf q a ≤ 1 := by simpa [pochInf] using Real.exp_le_exp.mpr hsum_le0
    linarith
  · have hexp := Real.add_one_le_exp (∑' n : ℕ, Real.log (1 - a * q ^ (n + 1)))
    change (∑' n : ℕ, Real.log (1 - a * q ^ (n + 1))) + 1 ≤ pochInf q a at hexp
    linarith

private lemma hasProd_complex_euler {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasProd (fun n : ℕ => 1 - (q : ℂ) ^ (n + 1)) (pochInf q 1 : ℂ) := by
  have hs := summable_log_factor (a := 1) hq0 hq1 (by norm_num) (by norm_num)
  have hlog_sum : HasSum (fun n : ℕ => ((Real.log (1 - 1 * q ^ (n + 1)) : ℝ) : ℂ))
      ((∑' n : ℕ, Real.log (1 - 1 * q ^ (n + 1)) : ℝ) : ℂ) :=
    hs.hasSum.map (algebraMap ℝ ℂ) Complex.continuous_ofReal
  have hcexp := hlog_sum.cexp
  change HasProd (fun n : ℕ => Complex.exp ((Real.log (1 - 1 * q ^ (n + 1)) : ℝ) : ℂ))
    (Complex.exp ((∑' n : ℕ, Real.log (1 - 1 * q ^ (n + 1)) : ℝ) : ℂ)) at hcexp
  have hfn : (fun n : ℕ => Complex.exp ((Real.log (1 - 1 * q ^ (n + 1)) : ℝ) : ℂ)) =
      (fun n : ℕ => 1 - (q : ℂ) ^ (n + 1)) := by
    funext n
    rw [← Complex.ofReal_exp, Real.exp_log (one_sub_pos (a := 1) hq0 hq1 (by norm_num) (by norm_num) n)]
    push_cast
    ring
  rw [hfn, ← Complex.ofReal_exp] at hcexp
  exact hcexp

/-! ### The two-variable Rogers-Ramanujan series F(a) -/

private noncomputable def Fterm (q a : ℝ) (n : ℕ) : ℝ :=
  a ^ n * q ^ (n ^ 2) / qpoch q n

private noncomputable def Fser (q a : ℝ) : ℝ :=
  ∑' n : ℕ, Fterm q a n

private lemma pow_le_pow_of_ge {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {a b : ℕ} (h : a ≤ b) :
    q ^ b ≤ q ^ a := by
  rw [← Nat.add_sub_of_le h, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1)

private lemma Fterm_abs_le {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    |Fterm q a n| ≤ Real.exp (q / (1 - q) ^ 2) * q ^ n := by
  have hqp : 0 < qpoch q n := poch_pos hq0 hq1 (by norm_num) (by norm_num) n
  have hge : Real.exp (-(q / (1 - q) ^ 2)) ≤ qpoch q n :=
    poch_ge_exp hq0 hq1 (by norm_num) (by norm_num) n
  have hnn : 0 ≤ Fterm q a n := by
    unfold Fterm
    exact div_nonneg (mul_nonneg (pow_nonneg ha0 n) (pow_nonneg hq0.le _)) hqp.le
  rw [abs_of_nonneg hnn]
  unfold Fterm
  have ha_le : a ^ n ≤ 1 := pow_le_one₀ ha0 ha1
  have hq_le : q ^ (n ^ 2) ≤ q ^ n :=
    pow_le_pow_of_ge hq0.le hq1.le (by nlinarith)
  have hnum : a ^ n * q ^ (n ^ 2) ≤ q ^ n := by
    calc
      a ^ n * q ^ (n ^ 2) ≤ 1 * q ^ (n ^ 2) :=
        mul_le_mul_of_nonneg_right ha_le (pow_nonneg hq0.le _)
      _ = q ^ (n ^ 2) := one_mul _
      _ ≤ q ^ n := hq_le
  calc
    a ^ n * q ^ (n ^ 2) / qpoch q n ≤ q ^ n / Real.exp (-(q / (1 - q) ^ 2)) :=
      div_le_div₀ (pow_nonneg hq0.le n) hnum (Real.exp_pos _) hge
    _ = Real.exp (q / (1 - q) ^ 2) * q ^ n := by
      rw [Real.exp_neg, div_inv_eq_mul, mul_comm]

private lemma Fterm_abs_le_mul_a {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    |Fterm q a (n + 1)| ≤ a * Real.exp (q / (1 - q) ^ 2) * q ^ (n + 1) := by
  have hqp : 0 < qpoch q (n + 1) := poch_pos hq0 hq1 (by norm_num) (by norm_num) (n + 1)
  have hge : Real.exp (-(q / (1 - q) ^ 2)) ≤ qpoch q (n + 1) :=
    poch_ge_exp hq0 hq1 (by norm_num) (by norm_num) (n + 1)
  have hnn : 0 ≤ Fterm q a (n + 1) := by
    unfold Fterm
    exact div_nonneg (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hq0.le _)) hqp.le
  rw [abs_of_nonneg hnn]
  unfold Fterm
  have ha_le : a ^ (n + 1) ≤ a := by
    rw [pow_succ']
    exact mul_le_of_le_one_right ha0 (pow_le_one₀ ha0 ha1)
  have hq_le : q ^ ((n + 1) ^ 2) ≤ q ^ (n + 1) :=
    pow_le_pow_of_ge hq0.le hq1.le (by nlinarith)
  have hnum : a ^ (n + 1) * q ^ ((n + 1) ^ 2) ≤ a * q ^ (n + 1) :=
    mul_le_mul ha_le hq_le (pow_nonneg hq0.le _) ha0
  calc
    a ^ (n + 1) * q ^ ((n + 1) ^ 2) / qpoch q (n + 1)
        ≤ a * q ^ (n + 1) / Real.exp (-(q / (1 - q) ^ 2)) :=
      div_le_div₀ (mul_nonneg ha0 (pow_nonneg hq0.le _)) hnum (Real.exp_pos _) hge
    _ = a * Real.exp (q / (1 - q) ^ 2) * q ^ (n + 1) := by
      rw [Real.exp_neg, div_inv_eq_mul]; ring

private lemma summable_Fterm {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : Summable (Fterm q a) := by
  refine Summable.of_norm_bounded (g := fun n => Real.exp (q / (1 - q) ^ 2) * q ^ n)
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left _) ?_
  intro n
  simpa [Real.norm_eq_abs] using Fterm_abs_le hq0 hq1 ha0 ha1 n

private lemma Fser_rec {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Fser q a - Fser q (a * q) = a * q * Fser q (a * q ^ 2) := by
  have haq0 : 0 ≤ a * q := mul_nonneg ha0 hq0.le
  have haq1 : a * q ≤ 1 := by nlinarith
  have haq20 : 0 ≤ a * q ^ 2 := mul_nonneg ha0 (sq_nonneg q)
  have haq21 : a * q ^ 2 ≤ 1 := by nlinarith [pow_le_one₀ hq0.le hq1.le (n := 2)]
  have hs1 := summable_Fterm hq0 hq1 ha0 ha1
  have hs2 := summable_Fterm hq0 hq1 haq0 haq1
  unfold Fser
  rw [← hs1.tsum_sub hs2, (hs1.sub hs2).tsum_eq_zero_add]
  have h0 : Fterm q a 0 - Fterm q (a * q) 0 = 0 := by simp [Fterm, qpoch, poch]
  rw [h0, zero_add, ← tsum_mul_left]
  congr 1
  funext n
  have h1q : 1 - q ^ (n + 1) ≠ 0 := by
    have := one_sub_pos (a := 1) hq0 hq1 (by norm_num) (by norm_num) n
    linarith
  have hqp_ne : qpoch q n ≠ 0 := (poch_pos hq0 hq1 (by norm_num) (by norm_num) n).ne'
  unfold Fterm
  have hsucc : qpoch q (n + 1) = qpoch q n * (1 - q ^ (n + 1)) := by
    simpa [qpoch] using poch_succ q 1 n
  rw [hsucc]
  have hpow : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  rw [hpow]
  field_simp [hqp_ne, h1q]
  ring

private lemma Fser_sub_one_abs {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |Fser q a - 1| ≤ a * (Real.exp (q / (1 - q) ^ 2) * (q / (1 - q))) := by
  have hs := summable_Fterm hq0 hq1 ha0 ha1
  have h0 : Fterm q a 0 = 1 := by simp [Fterm, qpoch, poch]
  have hsub : Fser q a - 1 = ∑' n : ℕ, Fterm q a (n + 1) := by
    unfold Fser
    rw [hs.tsum_eq_zero_add, h0]
    ring
  rw [hsub]
  have hgb : Summable (fun n : ℕ => a * Real.exp (q / (1 - q) ^ 2) * q ^ (n + 1)) :=
    (summable_geom_shift hq0 hq1).mul_left _
  have hnorm := norm_tsum_le_tsum_norm (hs.comp_injective Nat.succ_injective).norm
  have hle : (∑' n : ℕ, ‖Fterm q a (n + 1)‖) ≤
      ∑' n : ℕ, a * Real.exp (q / (1 - q) ^ 2) * q ^ (n + 1) :=
    (hs.comp_injective Nat.succ_injective).norm.tsum_le_tsum
      (fun n => by simpa [Real.norm_eq_abs] using Fterm_abs_le_mul_a hq0 hq1 ha0 ha1 n) hgb
  rw [tsum_mul_left, tsum_geom_shift hq0 hq1] at hle
  calc
    |∑' n : ℕ, Fterm q a (n + 1)| = ‖∑' n : ℕ, Fterm q a (n + 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖Fterm q a (n + 1)‖ := hnorm
    _ ≤ a * Real.exp (q / (1 - q) ^ 2) * (q / (1 - q)) := hle
    _ = a * (Real.exp (q / (1 - q) ^ 2) * (q / (1 - q))) := by ring

/-! ### The Hardy-Wright / Rogers-Selberg theta-side series g(a) -/

private noncomputable def gterm (q a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    (-1 : ℝ) ^ (n + 1) * a ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) *
      (poch q a n / qpoch q (n + 1)) * (1 - a * q ^ (2 * (n + 1)))

private noncomputable def gser (q a : ℝ) : ℝ := ∑' n : ℕ, gterm q a n

private noncomputable def Rrem (q a : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * a ^ (2 * n + 1) * q ^ ((n + 1) * (5 * n + 2) / 2) * (poch q a n / qpoch q n)

private lemma exp_div2_1 (n : ℕ) :
    2 ∣ (n + 1) * (5 * (n + 1) - 1) := by
  have hsub : 5 * (n + 1) - 1 = 5 * n + 4 := by omega
  rw [hsub]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨(2 * k + 1) * (5 * k + 2), by ring⟩
  · exact ⟨(k + 1) * (10 * k + 9), by ring⟩

private lemma exp_div2_R (n : ℕ) :
    2 ∣ (n + 1) * (5 * n + 2) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨(2 * k + 1) * (5 * k + 1), by ring⟩
  · exact ⟨(k + 1) * (10 * k + 7), by ring⟩

private lemma gterm_abs_le {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    |gterm q a (n + 1)| ≤ a * Real.exp (q / (1 - q) ^ 2) * q ^ (n + 1) := by
  unfold gterm
  have hqp : 0 < qpoch q (n + 1) := poch_pos hq0 hq1 (by norm_num) (by norm_num) (n + 1)
  have hge : Real.exp (-(q / (1 - q) ^ 2)) ≤ qpoch q (n + 1) :=
    poch_ge_exp hq0 hq1 (by norm_num) (by norm_num) (n + 1)
  have hp0 : 0 < poch q a n := poch_pos hq0 hq1 ha0 ha1 n
  have hp1 : poch q a n ≤ 1 := poch_le_one hq0 hq1 ha0 ha1 n
  have h1a0 : 0 ≤ 1 - a * q ^ (2 * (n + 1)) := by
    have := one_sub_pos hq0 hq1 ha0 ha1 (2 * n + 1)
    have he : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [he]; exact this.le
  have h1a1 : 1 - a * q ^ (2 * (n + 1)) ≤ 1 := by
    have : 0 ≤ a * q ^ (2 * (n + 1)) := mul_nonneg ha0 (pow_nonneg hq0.le _)
    linarith
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (pow_nonneg ha0 _), abs_of_nonneg (pow_nonneg hq0.le _),
    abs_of_nonneg (div_nonneg hp0.le hqp.le), abs_of_nonneg h1a0]
  have ha_le : a ^ (2 * (n + 1)) ≤ a := by
    have h2 : 2 * (n + 1) = 1 + (2 * n + 1) := by omega
    rw [h2, pow_add, pow_one]
    exact mul_le_of_le_one_right ha0 (pow_le_one₀ ha0 ha1)
  have hexp_ge : n + 1 ≤ (n + 1) * (5 * (n + 1) - 1) / 2 := by
    have hsub : 5 * (n + 1) - 1 = 5 * n + 4 := by omega
    have : 2 * (n + 1) ≤ (n + 1) * (5 * (n + 1) - 1) := by rw [hsub]; nlinarith
    omega
  have hq_le : q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) ≤ q ^ (n + 1) :=
    pow_le_pow_of_ge hq0.le hq1.le hexp_ge
  have hdiv_le : poch q a n / qpoch q (n + 1) ≤ Real.exp (q / (1 - q) ^ 2) := by
    calc
      poch q a n / qpoch q (n + 1) ≤ 1 / Real.exp (-(q / (1 - q) ^ 2)) :=
        div_le_div₀ (by norm_num) hp1 (Real.exp_pos _) hge
      _ = Real.exp (q / (1 - q) ^ 2) := by rw [Real.exp_neg, div_inv_eq_mul, one_mul]
  have hprod1 : a ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) ≤ a * q ^ (n + 1) :=
    mul_le_mul ha_le hq_le (pow_nonneg hq0.le _) ha0
  have hprod2 : a ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) *
      (poch q a n / qpoch q (n + 1)) ≤ a * q ^ (n + 1) * Real.exp (q / (1 - q) ^ 2) :=
    mul_le_mul hprod1 hdiv_le (div_nonneg hp0.le hqp.le) (mul_nonneg ha0 (pow_nonneg hq0.le _))
  calc
    a ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) *
        (poch q a n / qpoch q (n + 1)) * (1 - a * q ^ (2 * (n + 1)))
        ≤ a * q ^ (n + 1) * Real.exp (q / (1 - q) ^ 2) * 1 :=
      mul_le_mul hprod2 h1a1 h1a0 (by positivity)
    _ = a * Real.exp (q / (1 - q) ^ 2) * q ^ (n + 1) := by ring

private lemma summable_gterm {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : Summable (gterm q a) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded (g := fun n => a * Real.exp (q / (1 - q) ^ 2) * q ^ (n + 1))
    ((summable_geom_shift hq0 hq1).mul_left _) ?_
  intro n
  simpa [Real.norm_eq_abs] using gterm_abs_le hq0 hq1 ha0 ha1 n

private lemma gser_sub_one_abs {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    |gser q a - 1| ≤ a * (Real.exp (q / (1 - q) ^ 2) * (q / (1 - q))) := by
  have hs := summable_gterm hq0 hq1 ha0 ha1
  have hsub : gser q a - 1 = ∑' n : ℕ, gterm q a (n + 1) := by
    unfold gser
    rw [hs.tsum_eq_zero_add]
    simp [gterm]
  rw [hsub]
  have hgb : Summable (fun n : ℕ => a * Real.exp (q / (1 - q) ^ 2) * q ^ (n + 1)) :=
    (summable_geom_shift hq0 hq1).mul_left _
  have hnorm := norm_tsum_le_tsum_norm (hs.comp_injective Nat.succ_injective).norm
  have hle : (∑' n : ℕ, ‖gterm q a (n + 1)‖) ≤
      ∑' n : ℕ, a * Real.exp (q / (1 - q) ^ 2) * q ^ (n + 1) :=
    (hs.comp_injective Nat.succ_injective).norm.tsum_le_tsum
      (fun n => by simpa [Real.norm_eq_abs] using gterm_abs_le hq0 hq1 ha0 ha1 n) hgb
  rw [tsum_mul_left, tsum_geom_shift hq0 hq1] at hle
  calc
    |∑' n : ℕ, gterm q a (n + 1)| = ‖∑' n : ℕ, gterm q a (n + 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n : ℕ, ‖gterm q a (n + 1)‖ := hnorm
    _ ≤ a * Real.exp (q / (1 - q) ^ 2) * (q / (1 - q)) := hle
    _ = a * (Real.exp (q / (1 - q) ^ 2) * (q / (1 - q))) := by ring

private lemma Rrem_tendsto_zero {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Tendsto (Rrem q a) atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ, ‖Rrem q a n‖ ≤ Real.exp (q / (1 - q) ^ 2) * q ^ (n + 1) := by
    intro n
    rw [Real.norm_eq_abs]
    unfold Rrem
    have hqp : 0 < qpoch q n := poch_pos hq0 hq1 (by norm_num) (by norm_num) n
    have hge : Real.exp (-(q / (1 - q) ^ 2)) ≤ qpoch q n :=
      poch_ge_exp hq0 hq1 (by norm_num) (by norm_num) n
    have hp0 : 0 < poch q a n := poch_pos hq0 hq1 ha0 ha1 n
    have hp1 : poch q a n ≤ 1 := poch_le_one hq0 hq1 ha0 ha1 n
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg ha0 _), abs_of_nonneg (pow_nonneg hq0.le _),
      abs_of_nonneg (div_nonneg hp0.le hqp.le)]
    have ha_le : a ^ (2 * n + 1) ≤ 1 := pow_le_one₀ ha0 ha1
    have hexp : n + 1 ≤ (n + 1) * (5 * n + 2) / 2 := by
      have : 2 * (n + 1) ≤ (n + 1) * (5 * n + 2) := by nlinarith
      omega
    have hq_le : q ^ ((n + 1) * (5 * n + 2) / 2) ≤ q ^ (n + 1) :=
      pow_le_pow_of_ge hq0.le hq1.le hexp
    have hdiv : poch q a n / qpoch q n ≤ Real.exp (q / (1 - q) ^ 2) := by
      calc
        poch q a n / qpoch q n ≤ 1 / Real.exp (-(q / (1 - q) ^ 2)) :=
          div_le_div₀ (by norm_num) hp1 (Real.exp_pos _) hge
        _ = Real.exp (q / (1 - q) ^ 2) := by rw [Real.exp_neg, div_inv_eq_mul, one_mul]
    calc
      a ^ (2 * n + 1) * q ^ ((n + 1) * (5 * n + 2) / 2) * (poch q a n / qpoch q n)
          ≤ 1 * q ^ (n + 1) * Real.exp (q / (1 - q) ^ 2) :=
        mul_le_mul (mul_le_mul ha_le hq_le (pow_nonneg hq0.le _) (by norm_num)) hdiv
          (div_nonneg hp0.le hqp.le) (by positivity)
      _ = Real.exp (q / (1 - q) ^ 2) * q ^ (n + 1) := by ring
  have h0 : Tendsto (fun n : ℕ => Real.exp (q / (1 - q) ^ 2) * q ^ (n + 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_add_atTop_nat 1)
    simpa using this.const_mul (Real.exp (q / (1 - q) ^ 2))
  exact squeeze_zero_norm hbound h0

/-! ### Exact telescoping identity for g(a) -/

private lemma gterm_telescope_zero (q a : ℝ) :
    gterm q a 0 - (1 - a * q) * gterm q (a * q) 0 = Rrem q a 0 := by
  simp [gterm, Rrem, poch, qpoch]

private lemma gterm_telescope_one {q a : ℝ} (_hq0 : 0 < q) (hq1 : q < 1) :
    gterm q a 1 - (1 - a * q) * gterm q (a * q) 1 -
      a * q * (1 - a * q) * (1 - a * q ^ 2) * gterm q (a * q ^ 2) 0 =
      Rrem q a 1 - Rrem q a 0 := by
  have h1q : 1 - q ≠ 0 := by linarith
  have hq1_val : qpoch q 1 = 1 - q := by simp [qpoch, poch]
  have hp1_val : poch q a 1 = 1 - a * q := by simp [poch]
  have hp0_val : poch q a 0 = 1 := by simp [poch]
  have hq0_val : qpoch q 0 = 1 := by simp [qpoch, poch]
  have hpaq0_val : poch q (a * q) 0 = 1 := by simp [poch]
  dsimp only [gterm, Rrem]
  rw [hq1_val, hp1_val, hp0_val, hq0_val, hpaq0_val]
  field_simp [h1q]
  ring

private lemma gterm_telescope_succ {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    gterm q a (m + 2) - (1 - a * q) * gterm q (a * q) (m + 2) -
      a * q * (1 - a * q) * (1 - a * q ^ 2) * gterm q (a * q ^ 2) (m + 1) =
      Rrem q a (m + 2) - Rrem q a (m + 1) := by
  have hqp_ne : qpoch q (m + 1) ≠ 0 :=
    (poch_pos hq0 hq1 (by norm_num) (by norm_num) (m + 1)).ne'
  have h1qn : 1 - q ^ (m + 2) ≠ 0 := by
    have := one_sub_pos (a := 1) hq0 hq1 (by norm_num) (by norm_num) (m + 1)
    linarith
  have hqsucc : qpoch q (m + 2) = qpoch q (m + 1) * (1 - q ^ (m + 2)) := by
    simpa [qpoch] using poch_succ q 1 (m + 1)
  have hpsucc : poch q a (m + 2) = poch q a (m + 1) * (1 - a * q ^ (m + 2)) :=
    poch_succ q a (m + 1)
  have hpshift1 : (1 - a * q) * poch q (a * q) (m + 1) = poch q a (m + 2) :=
    poch_mul_shift q a (m + 1)
  have hpshift2 : (1 - a * q) * (1 - a * q ^ 2) * poch q (a * q ^ 2) m = poch q a (m + 2) :=
    poch_mul_shift2 q a m
  -- Exponent relations for q: base exponent E = (m + 2) * (5 * m + 7) / 2
  set E := (m + 2) * (5 * m + 7) / 2 with hE_def
  have hEeven : 2 ∣ (m + 2) * (5 * m + 7) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + 1) * (10 * k + 7), by ring⟩
    · exact ⟨(2 * k + 3) * (5 * k + 6), by ring⟩
  obtain ⟨K, hK⟩ := hEeven
  have hEK : E = K := by rw [hE_def, hK, Nat.mul_div_cancel_left _ (by decide)]
  have hE1 : (m + 2) * (5 * (m + 2) - 1) / 2 = E + (m + 2) := by
    have hsub : 5 * (m + 2) - 1 = 5 * m + 9 := by omega
    have hmul : (m + 2) * (5 * (m + 2) - 1) = 2 * (K + (m + 2)) := by rw [hsub]; nlinarith
    rw [hmul, Nat.mul_div_cancel_left _ (by decide), hEK]
  have hE2 : (m + 1 + 1) * (5 * (m + 1) + 2) / 2 = E := by
    have hmul : (m + 1 + 1) * (5 * (m + 1) + 2) = 2 * K := by nlinarith
    rw [hmul, Nat.mul_div_cancel_left _ (by decide), hEK]
  have hE3 : (m + 2 + 1) * (5 * (m + 2) + 2) / 2 = E + 5 * (m + 2) + 1 := by
    have hmul : (m + 2 + 1) * (5 * (m + 2) + 2) = 2 * (K + 5 * (m + 2) + 1) := by nlinarith
    rw [hmul, Nat.mul_div_cancel_left _ (by decide), hEK]
  have hE4 : (m + 1) * (5 * (m + 1) - 1) / 2 + 4 * (m + 1) + 1 = E := by
    obtain ⟨J, hJ⟩ := exp_div2_1 m
    have hsub : 5 * (m + 1) - 1 = 5 * m + 4 := by omega
    have hJK : 2 * (J + 4 * (m + 1) + 1) = 2 * K := by
      rw [hsub] at hJ
      nlinarith
    rw [hJ, Nat.mul_div_cancel_left _ (by decide), hEK]
    omega
  -- Unfold gterm and Rrem carefully
  dsimp only [gterm, Rrem]
  -- Simplify powers of (a * q) and (a * q ^ 2)
  have haq_pow : (a * q) ^ (2 * (m + 2)) = a ^ (2 * (m + 2)) * q ^ (2 * (m + 2)) := mul_pow ..
  have haq2_pow : (a * q ^ 2) ^ (2 * (m + 1)) = a ^ (2 * (m + 1)) * q ^ (4 * (m + 1)) := by
    rw [mul_pow, ← pow_mul]; ring_nf
  rw [haq_pow, haq2_pow]
  -- Express all poch terms using poch q a (m + 1)
  have h1 : (1 - a * q) * ((-1 : ℝ) ^ (m + 2) * (a ^ (2 * (m + 2)) * q ^ (2 * (m + 2))) *
      q ^ ((m + 2) * (5 * (m + 2) - 1) / 2) * (poch q (a * q) (m + 1) / qpoch q (m + 2)) *
      (1 - a * q * q ^ (2 * (m + 2)))) =
      (-1 : ℝ) ^ (m + 2) * a ^ (2 * (m + 2)) * q ^ (E + 3 * (m + 2)) *
      (poch q a (m + 1) * (1 - a * q ^ (m + 2)) / qpoch q (m + 2)) *
      (1 - a * q * q ^ (2 * (m + 2))) := by
    have hqcomb : q ^ (2 * (m + 2)) * q ^ ((m + 2) * (5 * (m + 2) - 1) / 2) = q ^ (E + 3 * (m + 2)) := by
      rw [← pow_add, hE1]; congr 1; omega
    calc
      (1 - a * q) * ((-1 : ℝ) ^ (m + 2) * (a ^ (2 * (m + 2)) * q ^ (2 * (m + 2))) *
          q ^ ((m + 2) * (5 * (m + 2) - 1) / 2) * (poch q (a * q) (m + 1) / qpoch q (m + 2)) *
          (1 - a * q * q ^ (2 * (m + 2))))
          = (-1 : ℝ) ^ (m + 2) * a ^ (2 * (m + 2)) *
            (q ^ (2 * (m + 2)) * q ^ ((m + 2) * (5 * (m + 2) - 1) / 2)) *
            (((1 - a * q) * poch q (a * q) (m + 1)) / qpoch q (m + 2)) *
            (1 - a * q * q ^ (2 * (m + 2))) := by ring
      _ = _ := by rw [hqcomb, hpshift1, hpsucc]
  have h2 : a * q * (1 - a * q) * (1 - a * q ^ 2) *
      ((-1 : ℝ) ^ (m + 1) * (a ^ (2 * (m + 1)) * q ^ (4 * (m + 1))) *
        q ^ ((m + 1) * (5 * (m + 1) - 1) / 2) * (poch q (a * q ^ 2) m / qpoch q (m + 1)) *
        (1 - a * q ^ 2 * q ^ (2 * (m + 1)))) =
      (-1 : ℝ) ^ (m + 1) * a ^ (2 * m + 3) * q ^ E *
      (poch q a (m + 1) * (1 - a * q ^ (m + 2)) / qpoch q (m + 1)) *
      (1 - a * q ^ (2 * (m + 2))) := by
    have hqcomb : q * q ^ (4 * (m + 1)) * q ^ ((m + 1) * (5 * (m + 1) - 1) / 2) = q ^ E := by
      rw [← pow_succ', ← pow_add]
      congr 1; omega
    have hacomb : a * a ^ (2 * (m + 1)) = a ^ (2 * m + 3) := by
      ring
    have hq2comb : a * q ^ 2 * q ^ (2 * (m + 1)) = a * q ^ (2 * (m + 2)) := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    calc
      a * q * (1 - a * q) * (1 - a * q ^ 2) *
          ((-1 : ℝ) ^ (m + 1) * (a ^ (2 * (m + 1)) * q ^ (4 * (m + 1))) *
            q ^ ((m + 1) * (5 * (m + 1) - 1) / 2) * (poch q (a * q ^ 2) m / qpoch q (m + 1)) *
            (1 - a * q ^ 2 * q ^ (2 * (m + 1))))
          = (-1 : ℝ) ^ (m + 1) * (a * a ^ (2 * (m + 1))) *
            (q * q ^ (4 * (m + 1)) * q ^ ((m + 1) * (5 * (m + 1) - 1) / 2)) *
            (((1 - a * q) * (1 - a * q ^ 2) * poch q (a * q ^ 2) m) / qpoch q (m + 1)) *
            (1 - a * q ^ 2 * q ^ (2 * (m + 1))) := by ring
      _ = _ := by rw [hacomb, hqcomb, hpshift2, hpsucc, hq2comb]
  rw [h1, h2, hE1, hE2, hE3, hpsucc, hqsucc]
  -- Now everything is a polynomial identity in X = q ^ (m + 2), q ^ E, a, (-1) ^ (m + 1), etc.
  have hneg : (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) := by rw [pow_succ]; ring
  have hpowX2 : q ^ (2 * (m + 2)) = (q ^ (m + 2)) ^ 2 := by rw [← pow_mul, mul_comm]
  have hpowX3 : q ^ (E + 3 * (m + 2)) = q ^ E * (q ^ (m + 2)) ^ 3 := by
    rw [pow_add, mul_comm 3, pow_mul]
  have hpowX5 : q ^ (E + 5 * (m + 2) + 1) = q ^ E * q * (q ^ (m + 2)) ^ 5 := by
    rw [pow_add, pow_add, pow_one, mul_comm 5, pow_mul]; ring
  have hpowX1 : q ^ (E + (m + 2)) = q ^ E * q ^ (m + 2) := pow_add ..
  have hap1 : a ^ (2 * (m + 2)) = a ^ (2 * m + 3) * a := by
    have : 2 * (m + 2) = (2 * m + 3) + 1 := by omega
    rw [this, pow_succ]
  have hap2 : a ^ (2 * (m + 2) + 1) = a ^ (2 * m + 3) * a ^ 2 := by
    have : 2 * (m + 2) + 1 = (2 * m + 3) + 2 := by omega
    rw [this, pow_add]
  have hap0 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  rw [hneg, hpowX2, hpowX3, hpowX5, hpowX1, hap1, hap2, hap0]
  field_simp [hqp_ne, h1qn]
  ring

private lemma gser_partial_sum {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    (∑ n ∈ range (N + 1), (gterm q a n - (1 - a * q) * gterm q (a * q) n)) -
      (∑ n ∈ range N, a * q * (1 - a * q) * (1 - a * q ^ 2) * gterm q (a * q ^ 2) n) =
      Rrem q a N := by
  induction N with
  | zero =>
    simp [gterm_telescope_zero]
  | succ N ih =>
    have hA := sum_range_succ (fun n => gterm q a n - (1 - a * q) * gterm q (a * q) n) (N + 1)
    have hB := sum_range_succ (fun n => a * q * (1 - a * q) * (1 - a * q ^ 2) * gterm q (a * q ^ 2) n) N
    rw [hA, hB]
    have hstep : gterm q a (N + 1) - (1 - a * q) * gterm q (a * q) (N + 1) -
        a * q * (1 - a * q) * (1 - a * q ^ 2) * gterm q (a * q ^ 2) N =
        Rrem q a (N + 1) - Rrem q a N := by
      cases N with
      | zero => exact gterm_telescope_one hq0 hq1
      | succ m => exact gterm_telescope_succ hq0 hq1 m
    linarith

private lemma gser_rec {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    gser q a - (1 - a * q) * gser q (a * q) =
      a * q * (1 - a * q) * (1 - a * q ^ 2) * gser q (a * q ^ 2) := by
  have haq0 : 0 ≤ a * q := mul_nonneg ha0 hq0.le
  have haq1 : a * q ≤ 1 := by nlinarith
  have haq20 : 0 ≤ a * q ^ 2 := mul_nonneg ha0 (sq_nonneg q)
  have haq21 : a * q ^ 2 ≤ 1 := by nlinarith [pow_le_one₀ hq0.le hq1.le (n := 2)]
  have hs0 := summable_gterm hq0 hq1 ha0 ha1
  have hs1 := (summable_gterm hq0 hq1 haq0 haq1).mul_left (1 - a * q)
  have hs2 := (summable_gterm hq0 hq1 haq20 haq21).mul_left (a * q * (1 - a * q) * (1 - a * q ^ 2))
  have htLHS : Tendsto
      (fun N => ∑ n ∈ range (N + 1), (gterm q a n - (1 - a * q) * gterm q (a * q) n))
      atTop (𝓝 (gser q a - (1 - a * q) * gser q (a * q))) := by
    have h := (hs0.sub hs1).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rw [hs0.tsum_sub hs1, tsum_mul_left] at h
    exact h
  have htRHS : Tendsto
      (fun N => ∑ n ∈ range N, a * q * (1 - a * q) * (1 - a * q ^ 2) * gterm q (a * q ^ 2) n)
      atTop (𝓝 (a * q * (1 - a * q) * (1 - a * q ^ 2) * gser q (a * q ^ 2))) := by
    have h := hs2.hasSum.tendsto_sum_nat
    rw [tsum_mul_left] at h
    exact h
  have hdiff : Tendsto (fun N => Rrem q a N) atTop
      (𝓝 ((gser q a - (1 - a * q) * gser q (a * q)) -
        a * q * (1 - a * q) * (1 - a * q ^ 2) * gser q (a * q ^ 2))) := by
    simpa only [gser_partial_sum hq0 hq1] using htLHS.sub htRHS
  have h0 := tendsto_nhds_unique hdiff (Rrem_tendsto_zero hq0 hq1 ha0 ha1)
  linarith

/-! ### Uniqueness via iteration of D(a) = f(a) - F(a) -/

private noncomputable def fser (q a : ℝ) : ℝ := gser q a / pochInf q a

private lemma fser_rec {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    fser q a - fser q (a * q) = a * q * fser q (a * q ^ 2) := by
  have haq0 : 0 ≤ a * q := mul_nonneg ha0 hq0.le
  have haq1 : a * q ≤ 1 := by nlinarith
  have haq20 : 0 ≤ a * q ^ 2 := mul_nonneg ha0 (sq_nonneg q)
  have haq21 : a * q ^ 2 ≤ 1 := by nlinarith [pow_le_one₀ hq0.le hq1.le (n := 2)]
  have hP0 : pochInf q a ≠ 0 := (pochInf_pos q a).ne'
  have hP1 : pochInf q (a * q) ≠ 0 := (pochInf_pos q (a * q)).ne'
  have hP2 : pochInf q (a * q ^ 2) ≠ 0 := (pochInf_pos q (a * q ^ 2)).ne'
  have hrec := gser_rec hq0 hq1 ha0 ha1
  have hs1 := pochInf_eq_mul_shift hq0 hq1 ha0 ha1
  have hs2 := pochInf_eq_mul_shift2 hq0 hq1 ha0 ha1
  unfold fser
  rw [div_sub_div _ _ hP0 hP1]
  rw [eq_comm, mul_div_assoc', div_eq_div_iff hP2 (mul_ne_zero hP0 hP1)]
  calc
    a * q * gser q (a * q ^ 2) * (pochInf q a * pochInf q (a * q))
        = a * q * gser q (a * q ^ 2) * ((1 - a * q) * (1 - a * q ^ 2) * pochInf q (a * q ^ 2) * pochInf q (a * q)) := by
          rw [← hs2]
    _ = (a * q * (1 - a * q) * (1 - a * q ^ 2) * gser q (a * q ^ 2)) * pochInf q (a * q) * pochInf q (a * q ^ 2) := by
          ring
    _ = (gser q a - (1 - a * q) * gser q (a * q)) * pochInf q (a * q) * pochInf q (a * q ^ 2) := by
          rw [← hrec]
    _ = (gser q a * pochInf q (a * q) - (1 - a * q) * pochInf q (a * q) * gser q (a * q)) * pochInf q (a * q ^ 2) := by
          ring
    _ = (gser q a * pochInf q (a * q) - pochInf q a * gser q (a * q)) * pochInf q (a * q ^ 2) := by
          rw [← hs1]

private noncomputable def Dfun (q a : ℝ) : ℝ := fser q a - Fser q a

private lemma Dfun_rec {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Dfun q a - Dfun q (a * q) = a * q * Dfun q (a * q ^ 2) := by
  unfold Dfun
  have hf := fser_rec hq0 hq1 ha0 ha1
  have hF := Fser_rec hq0 hq1 ha0 ha1
  linarith

private lemma Dfun_lip {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 → |Dfun q a| ≤ M * a := by
  set E := Real.exp (q / (1 - q) ^ 2) with hE_def
  set C1 := E * (q / (1 - q)) with hC1_def
  set C2 := q / (1 - q) ^ 2 with hC2_def
  refine ⟨E * (C1 + C2) + C1, by positivity, ?_⟩
  intro a ha0 ha1
  have hPpos : 0 < pochInf q a := pochInf_pos q a
  have hPge : Real.exp (-(q / (1 - q) ^ 2)) ≤ pochInf q a := pochInf_ge_exp hq0 hq1 ha0 ha1
  have hPinv : 1 / pochInf q a ≤ E := by
    calc
      1 / pochInf q a ≤ 1 / Real.exp (-(q / (1 - q) ^ 2)) :=
        div_le_div₀ (by norm_num) le_rfl (Real.exp_pos _) hPge
      _ = E := by rw [hE_def, Real.exp_neg, div_inv_eq_mul, one_mul]
  have hf1 : |fser q a - 1| ≤ E * (C1 + C2) * a := by
    unfold fser
    rw [div_sub_one hPpos.ne', abs_div, abs_of_pos hPpos]
    have hnum : |gser q a - pochInf q a| ≤ (C1 + C2) * a := by
      have hsplit : gser q a - pochInf q a = (gser q a - 1) + (1 - pochInf q a) := by ring
      rw [hsplit]
      have hg := gser_sub_one_abs hq0 hq1 ha0 ha1
      obtain ⟨h0, h1⟩ := one_sub_pochInf_le hq0 hq1 ha0 ha1
      calc
        |(gser q a - 1) + (1 - pochInf q a)| ≤ |gser q a - 1| + |1 - pochInf q a| := abs_add_le _ _
        _ = |gser q a - 1| + (1 - pochInf q a) := by rw [abs_of_nonneg h0]
        _ ≤ a * C1 + a * C2 := add_le_add hg h1
        _ = (C1 + C2) * a := by ring
    calc
      |gser q a - pochInf q a| / pochInf q a = |gser q a - pochInf q a| * (1 / pochInf q a) := by ring
      _ ≤ (C1 + C2) * a * E := mul_le_mul hnum hPinv (by positivity) (by positivity)
      _ = E * (C1 + C2) * a := by ring
  have hF1 : |Fser q a - 1| ≤ C1 * a := by
    rw [mul_comm]
    exact Fser_sub_one_abs hq0 hq1 ha0 ha1
  have hD : Dfun q a = (fser q a - 1) - (Fser q a - 1) := by unfold Dfun; ring
  rw [hD]
  calc
    |(fser q a - 1) - (Fser q a - 1)| ≤ |fser q a - 1| + |Fser q a - 1| := abs_sub _ _
    _ ≤ E * (C1 + C2) * a + C1 * a := add_le_add hf1 hF1
    _ = (E * (C1 + C2) + C1) * a := by ring

private lemma Dfun_step_bound {q B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hB : 0 ≤ B) {k : ℕ}
    (hk : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → |Dfun q a| ≤ B * a ^ (k + 1)) :
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 → |Dfun q a| ≤ (B * q ^ (2 * k + 3) / (1 - q)) * a ^ (k + 2) := by
  intro a ha0 ha1
  have hpart : ∀ N : ℕ, Dfun q a - Dfun q (a * q ^ N) =
      ∑ j ∈ range N, a * q ^ (j + 1) * Dfun q (a * q ^ (j + 2)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ← ih]
      have haN0 : 0 ≤ a * q ^ N := mul_nonneg ha0 (pow_nonneg hq0.le _)
      have haN1 : a * q ^ N ≤ 1 := by
        calc
          a * q ^ N ≤ 1 * 1 := mul_le_mul ha1 (pow_le_one₀ hq0.le hq1.le) (pow_nonneg hq0.le _) (by norm_num)
          _ = 1 := one_mul 1
      have hrec := Dfun_rec hq0 hq1 haN0 haN1
      have h1 : a * q ^ N * q = a * q ^ (N + 1) := by rw [mul_assoc, ← pow_succ]
      have h2 : a * q ^ N * q ^ 2 = a * q ^ (N + 2) := by rw [mul_assoc, ← pow_add]
      rw [h1, h2] at hrec
      linarith
  have hterm : ∀ j : ℕ, |a * q ^ (j + 1) * Dfun q (a * q ^ (j + 2))| ≤
      B * a ^ (k + 2) * q ^ (2 * k + 3) * q ^ j := by
    intro j
    have haj20 : 0 ≤ a * q ^ (j + 2) := mul_nonneg ha0 (pow_nonneg hq0.le _)
    have haj21 : a * q ^ (j + 2) ≤ 1 := by
      calc
        a * q ^ (j + 2) ≤ 1 * 1 := mul_le_mul ha1 (pow_le_one₀ hq0.le hq1.le) (pow_nonneg hq0.le _) (by norm_num)
        _ = 1 := one_mul 1
    rw [abs_mul, abs_of_nonneg (mul_nonneg ha0 (pow_nonneg hq0.le _))]
    have hbd := hk (a * q ^ (j + 2)) haj20 haj21
    have hmul := mul_le_mul_of_nonneg_left hbd (mul_nonneg ha0 (pow_nonneg hq0.le (j + 1)))
    have hpow : a * q ^ (j + 1) * (B * (a * q ^ (j + 2)) ^ (k + 1)) =
        B * a ^ (k + 2) * q ^ (2 * k + 3) * (q ^ (k + 2)) ^ j := by
      rw [mul_pow, ← pow_mul]
      have hae : a * a ^ (k + 1) = a ^ (k + 2) := by rw [← pow_succ']
      have hqe : q ^ (j + 1) * q ^ ((j + 2) * (k + 1)) = q ^ (2 * k + 3) * (q ^ (k + 2)) ^ j := by
        rw [← pow_add, ← pow_mul, ← pow_add]
        congr 1; ring
      calc
        a * q ^ (j + 1) * (B * (a ^ (k + 1) * q ^ ((j + 2) * (k + 1))))
            = B * (a * a ^ (k + 1)) * (q ^ (j + 1) * q ^ ((j + 2) * (k + 1))) := by ring
        _ = _ := by rw [hae, hqe]; ring
    rw [hpow] at hmul
    have hqj : (q ^ (k + 2)) ^ j ≤ q ^ j := by
      apply pow_le_pow_left₀ (pow_nonneg hq0.le _)
      exact pow_le_of_le_one hq0.le hq1.le (by omega)
    exact hmul.trans (mul_le_mul_of_nonneg_left hqj (by positivity))
  have hpart_le : ∀ N : ℕ, |Dfun q a - Dfun q (a * q ^ N)| ≤
      (B * q ^ (2 * k + 3) / (1 - q)) * a ^ (k + 2) := by
    intro N
    rw [hpart N]
    calc
      |∑ j ∈ range N, a * q ^ (j + 1) * Dfun q (a * q ^ (j + 2))|
          ≤ ∑ j ∈ range N, |a * q ^ (j + 1) * Dfun q (a * q ^ (j + 2))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range N, B * a ^ (k + 2) * q ^ (2 * k + 3) * q ^ j :=
          sum_le_sum (fun j _ => hterm j)
      _ = B * a ^ (k + 2) * q ^ (2 * k + 3) * ∑ j ∈ range N, q ^ j := by rw [mul_sum]
      _ ≤ B * a ^ (k + 2) * q ^ (2 * k + 3) * (1 / (1 - q)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [one_div, ← tsum_geometric_of_lt_one hq0.le hq1]
          exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum (range N)
            (fun j _ => pow_nonneg hq0.le _)
      _ = (B * q ^ (2 * k + 3) / (1 - q)) * a ^ (k + 2) := by ring
  have ht0 : Tendsto (fun N : ℕ => Dfun q (a * q ^ N)) atTop (𝓝 0) := by
    have hbd : ∀ N : ℕ, ‖Dfun q (a * q ^ N)‖ ≤ B * q ^ N := by
      intro N
      rw [Real.norm_eq_abs]
      have haN0 : 0 ≤ a * q ^ N := mul_nonneg ha0 (pow_nonneg hq0.le _)
      have haN1 : a * q ^ N ≤ 1 := by
        calc
          a * q ^ N ≤ 1 * 1 := mul_le_mul ha1 (pow_le_one₀ hq0.le hq1.le) (pow_nonneg hq0.le _) (by norm_num)
          _ = 1 := one_mul 1
      calc
        |Dfun q (a * q ^ N)| ≤ B * (a * q ^ N) ^ (k + 1) := hk _ haN0 haN1
        _ ≤ B * (a * q ^ N) := mul_le_mul_of_nonneg_left
            (pow_le_of_le_one haN0 haN1 (Nat.succ_ne_zero k)) hB
        _ ≤ B * (1 * q ^ N) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ha1 (pow_nonneg hq0.le _)) hB
        _ = B * q ^ N := by ring
    have hg0 : Tendsto (fun N : ℕ => B * q ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul B
    exact squeeze_zero_norm hbd hg0
  have htLHS : Tendsto (fun N : ℕ => |Dfun q a - Dfun q (a * q ^ N)|) atTop (𝓝 |Dfun q a|) := by
    simpa using (tendsto_const_nhds.sub ht0).abs
  exact le_of_tendsto htLHS (Eventually.of_forall hpart_le)

private lemma Dfun_eq_zero {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Dfun q a = 0 := by
  obtain ⟨M, hM, hlip⟩ := Dfun_lip hq0 hq1
  have hind : ∀ k : ℕ, ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      |Dfun q b| ≤ M * (q / (1 - q)) ^ k * q ^ (k ^ 2) * b ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro b hb0 hb1
      simpa using hlip b hb0 hb1
    | succ k ih =>
      intro b hb0 hb1
      have hB : 0 ≤ M * (q / (1 - q)) ^ k * q ^ (k ^ 2) := by positivity
      have hstep := Dfun_step_bound hq0 hq1 hB ih b hb0 hb1
      have hcoeff : M * (q / (1 - q)) ^ k * q ^ (k ^ 2) * q ^ (2 * k + 3) / (1 - q) ≤
          M * (q / (1 - q)) ^ (k + 1) * q ^ ((k + 1) ^ 2) := by
        have heq : M * (q / (1 - q)) ^ k * q ^ (k ^ 2) * q ^ (2 * k + 3) / (1 - q) =
            M * (q / (1 - q)) ^ (k + 1) * q ^ ((k + 1) ^ 2) * q := by
          rw [pow_succ (q / (1 - q)) k]
          have hqe : q ^ (k ^ 2) * q ^ (2 * k + 3) = q ^ ((k + 1) ^ 2) * q * q := by
            rw [← pow_add, ← pow_succ, ← pow_succ]
            congr 1; ring
          calc
            M * (q / (1 - q)) ^ k * q ^ (k ^ 2) * q ^ (2 * k + 3) / (1 - q)
                = M * (q / (1 - q)) ^ k * (q ^ (k ^ 2) * q ^ (2 * k + 3)) / (1 - q) := by ring
            _ = M * (q / (1 - q)) ^ k * (q ^ ((k + 1) ^ 2) * q * q) / (1 - q) := by rw [hqe]
            _ = M * ((q / (1 - q)) ^ k * (q / (1 - q))) * q ^ ((k + 1) ^ 2) * q := by ring
        rw [heq]
        exact mul_le_of_le_one_right (by positivity) hq1.le
      exact hstep.trans (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hb0 _))
  have hbound : ∀ k : ℕ, |Dfun q a| ≤ M * (q ^ (k + 1) / (1 - q)) ^ k := by
    intro k
    have h1 := hind k a ha0 ha1
    have ha_le : a ^ (k + 1) ≤ 1 := pow_le_one₀ ha0 ha1
    have heq : M * (q / (1 - q)) ^ k * q ^ (k ^ 2) = M * (q ^ (k + 1) / (1 - q)) ^ k := by
      rw [div_pow, div_pow, ← pow_mul]
      have hqe : q ^ k * q ^ (k ^ 2) = q ^ ((k + 1) * k) := by
        rw [← pow_add]; congr 1; ring
      calc
        M * (q ^ k / (1 - q) ^ k) * q ^ (k ^ 2) = M * ((q ^ k * q ^ (k ^ 2)) / (1 - q) ^ k) := by ring
        _ = M * (q ^ ((k + 1) * k) / (1 - q) ^ k) := by rw [hqe]
    calc
      |Dfun q a| ≤ M * (q / (1 - q)) ^ k * q ^ (k ^ 2) * a ^ (k + 1) := h1
      _ ≤ M * (q / (1 - q)) ^ k * q ^ (k ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left ha_le (by positivity)
      _ = M * (q ^ (k + 1) / (1 - q)) ^ k := by rw [mul_one, heq]
  -- Show M * (q ^ (k + 1) / (1 - q)) ^ k -> 0 as k -> infty
  have ht0 : Tendsto (fun k : ℕ => M * (q ^ (k + 1) / (1 - q)) ^ k) atTop (𝓝 0) := by
    have hq_lim : Tendsto (fun k : ℕ => q ^ (k + 1) / (1 - q)) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_add_atTop_nat 1)
      simpa using h.div_const (1 - q)
    have hev : ∀ᶠ k : ℕ in atTop, q ^ (k + 1) / (1 - q) ≤ 1 / 2 :=
      (hq_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono (fun _ h => h.le)
    have hge0 : ∀ k : ℕ, 0 ≤ M * (q ^ (k + 1) / (1 - q)) ^ k := fun k => by positivity
    have hle_half : ∀ᶠ k : ℕ in atTop, M * (q ^ (k + 1) / (1 - q)) ^ k ≤ M * (1 / 2 : ℝ) ^ k :=
      hev.mono fun k hk => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hk k) hM
    have hhalf0 : Tendsto (fun k : ℕ => M * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul M
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf0
      (Eventually.of_forall hge0) hle_half
  have hle0 : |Dfun q a| ≤ 0 := ge_of_tendsto ht0 (Eventually.of_forall hbound)
  exact abs_nonpos_iff.mp hle0

private lemma pochInf_mul_Fser {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    pochInf q a * Fser q a = gser q a := by
  have hD := Dfun_eq_zero hq0 hq1 ha0 ha1
  unfold Dfun fser at hD
  have hP : pochInf q a ≠ 0 := (pochInf_pos q a).ne'
  have hEq : gser q a / pochInf q a = Fser q a := sub_eq_zero.mp hD
  rw [← hEq, mul_div_cancel₀ _ hP]

/-! ### Specializing a = q to the shift-3 theta sum over ℤ -/

private lemma one_sub_mul_gterm_at_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (1 - q) * gterm q q (n + 1) =
      (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) * (5 * (n + 1) + 3) / 2) +
      (-1 : ℝ) ^ (n + 2) * q ^ ((n + 2) * (5 * (n + 2) - 3) / 2) := by
  dsimp only [gterm]
  have hqp_ne : qpoch q (n + 1) ≠ 0 :=
    (poch_pos hq0 hq1 (by norm_num) (by norm_num) (n + 1)).ne'
  have hshift : (1 - q) * poch q q n = qpoch q (n + 1) := by
    simpa [qpoch] using poch_mul_shift q 1 n
  obtain ⟨k, hk⟩ := exp_div2_1 n
  have hsub1 : 5 * (n + 1) - 1 = 5 * n + 4 := by omega
  have hsub2 : 5 * (n + 2) - 3 = 5 * n + 7 := by omega
  have hexp1 : 2 * (n + 1) + (n + 1) * (5 * (n + 1) - 1) / 2 =
      (n + 1) * (5 * (n + 1) + 3) / 2 := by
    have hk2 : (n + 1) * (5 * (n + 1) + 3) = 2 * (k + 2 * (n + 1)) := by
      rw [hsub1] at hk; nlinarith
    rw [hk, hk2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    omega
  have hexp2 : (n + 1) * (5 * (n + 1) + 3) / 2 + (2 * (n + 1) + 1) =
      (n + 2) * (5 * (n + 2) - 3) / 2 := by
    have hk2 : (n + 1) * (5 * (n + 1) + 3) = 2 * (k + 2 * (n + 1)) := by
      rw [hsub1] at hk; nlinarith
    have hk3 : (n + 2) * (5 * (n + 2) - 3) = 2 * (k + 4 * (n + 1) + 1) := by
      rw [hsub1] at hk; rw [hsub2]; nlinarith
    rw [hk2, hk3, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    omega
  have hneg : (-1 : ℝ) ^ (n + 2) = -((-1 : ℝ) ^ (n + 1)) := by rw [pow_succ]; ring
  have hqcomb1 : q ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) =
      q ^ ((n + 1) * (5 * (n + 1) + 3) / 2) := by
    rw [← pow_add, hexp1]
  have hqcomb2 : q ^ ((n + 1) * (5 * (n + 1) + 3) / 2) * (q * q ^ (2 * (n + 1))) =
      q ^ ((n + 2) * (5 * (n + 2) - 3) / 2) := by
    rw [← pow_succ', ← pow_add, hexp2]
  calc
    (1 - q) * ((-1 : ℝ) ^ (n + 1) * q ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2) *
        (poch q q n / qpoch q (n + 1)) * (1 - q * q ^ (2 * (n + 1))))
        = (-1 : ℝ) ^ (n + 1) * (q ^ (2 * (n + 1)) * q ^ ((n + 1) * (5 * (n + 1) - 1) / 2)) *
          (((1 - q) * poch q q n) / qpoch q (n + 1)) * (1 - q * q ^ (2 * (n + 1))) := by ring
    _ = (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) * (5 * (n + 1) + 3) / 2) * 1 *
          (1 - q * q ^ (2 * (n + 1))) := by rw [hqcomb1, hshift, div_self hqp_ne]
    _ = (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) * (5 * (n + 1) + 3) / 2) -
          (-1 : ℝ) ^ (n + 1) * (q ^ ((n + 1) * (5 * (n + 1) + 3) / 2) * (q * q ^ (2 * (n + 1)))) := by ring
    _ = (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) * (5 * (n + 1) + 3) / 2) +
          (-1 : ℝ) ^ (n + 2) * q ^ ((n + 2) * (5 * (n + 2) - 3) / 2) := by rw [hqcomb2, hneg]; ring

private lemma one_sub_mul_gser_at_q_eq_int_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 - q) * gser q q = ∑' n : ℤ, (-1 : ℝ) ^ n.natAbs * q ^ (n * (5 * n - 3) / 2).toNat := by
  let θ : ℤ → ℝ := fun n => (-1 : ℝ) ^ n.natAbs * q ^ (n * (5 * n - 3) / 2).toNat
  have hpos2_val (n : ℕ) :
      θ ((n + 2 : ℕ) : ℤ) = (-1 : ℝ) ^ (n + 2) * q ^ ((n + 2) * (5 * (n + 2) - 3) / 2) := by
    have hna : ((n + 2 : ℕ) : ℤ).natAbs = n + 2 := Int.natAbs_natCast (n + 2)
    have heq : ((n + 2 : ℕ) : ℤ) * (5 * ((n + 2 : ℕ) : ℤ) - 3) =
        (((n + 2) * (5 * (n + 2) - 3) : ℕ) : ℤ) := by
      have h1 : 3 ≤ 5 * (n + 2) := by omega
      push_cast [Nat.cast_sub h1]
      ring
    have hto : (((n + 2 : ℕ) : ℤ) * (5 * ((n + 2 : ℕ) : ℤ) - 3) / 2).toNat =
        (n + 2) * (5 * (n + 2) - 3) / 2 := by
      rw [heq]
      change ((((n + 2) * (5 * (n + 2) - 3) : ℕ) : ℤ) / ((2 : ℕ) : ℤ)).toNat = _
      rw [← Int.natCast_ediv, Int.toNat_natCast]
    change (-1 : ℝ) ^ ((n + 2 : ℕ) : ℤ).natAbs *
        q ^ (((n + 2 : ℕ) : ℤ) * (5 * ((n + 2 : ℕ) : ℤ) - 3) / 2).toNat = _
    rw [hna, hto]
  have hneg_val (n : ℕ) :
      θ (-((n + 1 : ℕ) : ℤ)) = (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) * (5 * (n + 1) + 3) / 2) := by
    have hna : (-((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]
    have heq : (-((n + 1 : ℕ) : ℤ)) * (5 * (-((n + 1 : ℕ) : ℤ)) - 3) =
        (((n + 1) * (5 * (n + 1) + 3) : ℕ) : ℤ) := by
      push_cast
      ring
    have hto : ((-((n + 1 : ℕ) : ℤ)) * (5 * (-((n + 1 : ℕ) : ℤ)) - 3) / 2).toNat =
        (n + 1) * (5 * (n + 1) + 3) / 2 := by
      rw [heq]
      change ((((n + 1) * (5 * (n + 1) + 3) : ℕ) : ℤ) / ((2 : ℕ) : ℤ)).toNat = _
      rw [← Int.natCast_ediv, Int.toNat_natCast]
    change (-1 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)).natAbs *
        q ^ ((-((n + 1 : ℕ) : ℤ)) * (5 * (-((n + 1 : ℕ) : ℤ)) - 3) / 2).toNat = _
    rw [hna, hto]
  have hpos2_sum : Summable (fun n : ℕ => θ ((n + 2 : ℕ) : ℤ)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => q ^ (n + 1))
      (summable_geom_shift hq0 hq1) ?_
    intro n
    rw [hpos2_val, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hq0.le _)]
    apply pow_le_pow_of_ge hq0.le hq1.le
    have hsub : 5 * (n + 2) - 3 = 5 * n + 7 := by omega
    have : 2 * (n + 1) ≤ (n + 2) * (5 * (n + 2) - 3) := by rw [hsub]; nlinarith
    omega
  have hneg_sum : Summable (fun n : ℕ => θ (-((n + 1 : ℕ) : ℤ))) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => q ^ (n + 1))
      (summable_geom_shift hq0 hq1) ?_
    intro n
    rw [hneg_val, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hq0.le _)]
    apply pow_le_pow_of_ge hq0.le hq1.le
    have : 2 * (n + 1) ≤ (n + 1) * (5 * (n + 1) + 3) := by nlinarith
    omega
  have hnat1_sum : Summable (fun n : ℕ => θ ((n + 1 : ℕ) : ℤ)) := by
    rw [← summable_nat_add_iff 1]
    exact hpos2_sum
  have hnat_sum : Summable (fun n : ℕ => θ (n : ℤ)) := by
    rw [← summable_nat_add_iff 1]
    exact hnat1_sum
  have hsplit : ∑' n : ℤ, θ n =
      (θ 0 + θ 1) + (∑' n : ℕ, θ (-((n + 1 : ℕ) : ℤ))) + (∑' n : ℕ, θ ((n + 2 : ℕ) : ℤ)) := by
    have h1 := tsum_of_nat_of_neg_add_one hnat_sum hneg_sum
    rw [hnat_sum.tsum_eq_zero_add, hnat1_sum.tsum_eq_zero_add] at h1
    have hneg_eq : (∑' n : ℕ, θ (-((n : ℤ) + 1))) = ∑' n : ℕ, θ (-((n + 1 : ℕ) : ℤ)) := by
      congr 1
    have hpos_eq : (∑' b : ℕ, θ ((b + 1 + 1 : ℕ) : ℤ)) = ∑' n : ℕ, θ ((n + 2 : ℕ) : ℤ) := rfl
    rw [Nat.cast_zero, zero_add, Nat.cast_one, hneg_eq, hpos_eq] at h1
    linarith
  rw [hsplit]
  have h01 : θ 0 + θ 1 = 1 - q := by
    dsimp [θ]
    norm_num
    ring
  rw [h01, add_assoc, ← hneg_sum.tsum_add hpos2_sum]
  unfold gser
  rw [← tsum_mul_left, ((summable_gterm hq0 hq1 hq0.le hq1.le).mul_left (1 - q)).tsum_eq_zero_add]
  have hg0 : (1 - q) * gterm q q 0 = 1 - q := by simp [gterm]
  rw [hg0]
  congr 1
  congr 1
  funext n
  rw [one_sub_mul_gterm_at_q hq0 hq1 n, hneg_val n, hpos2_val n]

end OMA.P_arxiv_2609_28509_R1_H2

theorem OMA.solution : OMA.R_arxiv_2609_28509_R1.H2 := by
  intro x hx0 hx1
  have hreal0 := OMA.P_arxiv_2609_28509_R1_H2.pochInf_mul_Fser (a := x) hx0 hx1 hx0.le hx1.le
  have hshift := OMA.P_arxiv_2609_28509_R1_H2.pochInf_eq_mul_shift (a := 1) hx0 hx1 (by norm_num) (by norm_num)
  simp only [one_mul] at hshift
  have hreal : OMA.P_arxiv_2609_28509_R1_H2.pochInf x 1 * OMA.P_arxiv_2609_28509_R1_H2.Fser x x =
      (1 - x) * OMA.P_arxiv_2609_28509_R1_H2.gser x x := by
    rw [hshift, mul_assoc, hreal0]
  rw [OMA.P_arxiv_2609_28509_R1_H2.one_sub_mul_gser_at_q_eq_int_tsum hx0 hx1] at hreal
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
  simp only [Complex.ofReal_mul] at hcast
  have hprod : (OMA.P_arxiv_2609_28509_R1_H2.pochInf x 1 : ℂ) =
      ∏' n : ℕ, (1 - (x : ℂ) ^ (n + 1)) :=
    (OMA.P_arxiv_2609_28509_R1_H2.hasProd_complex_euler hx0 hx1).tprod_eq.symm
  have hrr : (OMA.P_arxiv_2609_28509_R1_H2.Fser x x : ℂ) =
      OMA.S_arxiv_2609_28509.rogersRamanujan (x : ℂ) 1 := by
    unfold OMA.P_arxiv_2609_28509_R1_H2.Fser OMA.S_arxiv_2609_28509.rogersRamanujan
    rw [Complex.ofReal_tsum]
    congr 1
    funext n
    unfold OMA.P_arxiv_2609_28509_R1_H2.Fterm OMA.P_arxiv_2609_28509_R1_H2.qpoch
      OMA.P_arxiv_2609_28509_R1_H2.poch OMA.S_arxiv_2609_28509.qPochhammer
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod,
      Complex.ofReal_sub, Complex.ofReal_one, one_mul, one_mul]
    congr 1
    rw [← pow_add, add_comm]
  have htheta : ((∑' n : ℤ, (-1 : ℝ) ^ n.natAbs * x ^ (n * (5 * n - 3) / 2).toNat : ℝ) : ℂ) =
      ∑' n : ℤ, (-1 : ℂ) ^ n.natAbs * (x : ℂ) ^ (n * (5 * n - 3) / 2).toNat := by
    rw [Complex.ofReal_tsum]
    congr 1
    funext n
    push_cast
    rfl
  rw [hprod, hrr, htheta] at hcast
  exact hcast
