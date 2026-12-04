import OMAReductions.R_mo_494950_R1

/-! Thin-ribbon approximation for covering the unit cube surface by `n` congruent convex sheets.
For any `n > 0` and `ε > 0`, choose a large integer `m ≥ 1` and strip width `w = 1 / (2 * m)`.
We fold a single rectangle `[0, 12 * m + 6] × [0, w]` of area `6 + 3 / m` across the bottom face,
the four lateral faces, and the top face of `[0, 1]³` using 45-degree three-panel U-turns and
half-turns across the horizontal cube edges `z = 0` and `z = 1`. Slicing the ribbon lengthwise into
`n` congruent rectangles gives `n` folded copies of area `6 / n + 3 / (m * n) < 6 / n + ε`. -/

namespace RibbonCover

open MeasureTheory Set
open scoped ENNReal MeasureTheory

noncomputable section

open OMA.S_mo_494950

private def point (a b : ℝ) : Plane := WithLp.toLp 2 ![a, b]
private def triple (a b c : ℝ) : Space := WithLp.toLp 2 ![a, b, c]
private def shift (t : ℝ) : Plane := point t 0
private def vshift (t : ℝ) : Plane := point 0 t

@[simp] private lemma point_apply_zero (a b : ℝ) : point a b 0 = a := rfl
@[simp] private lemma point_apply_one (a b : ℝ) : point a b 1 = b := rfl
@[simp] private lemma triple_apply_zero (a b c : ℝ) : triple a b c 0 = a := rfl
@[simp] private lemma triple_apply_one (a b c : ℝ) : triple a b c 1 = b := rfl
@[simp] private lemma triple_apply_two (a b c : ℝ) : triple a b c 2 = c := rfl

private lemma plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma space_ext {x y : Space} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma plane_eq_point (x : Plane) : x = point (x 0) (x 1) :=
  plane_ext rfl rfl

private lemma dist2 (x y : Plane) :
    dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma dist3 (a b c x y z : ℝ) :
    dist (triple a b c) (triple x y z) =
      Real.sqrt ((a - x) ^ 2 + (b - y) ^ 2 + (c - z) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp [triple, Fin.sum_univ_three, Real.dist_eq, sq_abs, add_assoc]

private lemma continuous_coord (i : Fin 2) : Continuous (fun p : Plane => p i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

private lemma continuous_point {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => point (f a) (g a)) := by
  unfold point
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hf
  · exact hg

private lemma continuous_triple {α : Type*} [TopologicalSpace α] {f g h : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a => triple (f a) (g a) (h a)) := by
  unfold triple
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

private lemma continuousOn_union_closed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {g : α → β} {A B : Set α} (hAc : IsClosed A) (hBc : IsClosed B)
    (hA : ContinuousOn g A) (hB : ContinuousOn g B) : ContinuousOn g (A ∪ B) := by
  intro x hx
  unfold ContinuousWithinAt
  rw [nhdsWithin_union]
  refine Filter.Tendsto.sup ?_ ?_
  · by_cases hxA : x ∈ A
    · exact hA x hxA
    · have hbot : nhdsWithin x A = ⊥ :=
        Filter.inf_eq_bot_iff.mpr
          ⟨Aᶜ, hAc.isOpen_compl.mem_nhds hxA, A, Filter.mem_principal_self A, Set.compl_inter_self A⟩
      rw [hbot]
      exact Filter.tendsto_bot
  · by_cases hxB : x ∈ B
    · exact hB x hxB
    · have hbot : nhdsWithin x B = ⊥ :=
        Filter.inf_eq_bot_iff.mpr
          ⟨Bᶜ, hBc.isOpen_compl.mem_nhds hxB, B, Filter.mem_principal_self B, Set.compl_inter_self B⟩
      rw [hbot]
      exact Filter.tendsto_bot

private def box (l w : ℝ) : Set Plane :=
  WithLp.ofLp ⁻¹' (Set.Icc (0 : Fin 2 → ℝ) ![l, w])

private lemma box_mem {l w : ℝ} {x : Plane} :
    x ∈ box l w ↔ (0 ≤ x 0 ∧ x 0 ≤ l) ∧ (0 ≤ x 1 ∧ x 1 ≤ w) := by
  change ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ ![l, w] i) ↔ _
  simp [Fin.forall_fin_two, and_assoc, and_left_comm]

private lemma point_mem_box {a b l w : ℝ} :
    point a b ∈ box l w ↔ (0 ≤ a ∧ a ≤ l) ∧ (0 ≤ b ∧ b ≤ w) :=
  box_mem

private lemma box_closed (l w : ℝ) : IsClosed (box l w) :=
  isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)

private lemma box_compact (l w : ℝ) : IsCompact (box l w) :=
  (PiLp.homeomorph 2 _).isCompact_preimage.mpr isCompact_Icc

private lemma box_convex (l w : ℝ) : Convex ℝ (box l w) :=
  (convex_Icc _ _).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap

private lemma box_interior {l w : ℝ} (hl : 0 < l) (hw : 0 < w) :
    (interior (box l w)).Nonempty := by
  let U : Set Plane := WithLp.ofLp ⁻¹' Set.univ.pi (fun i : Fin 2 => Set.Ioo (0 : ℝ) (![l, w] i))
  have hu : IsOpen U := (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).preimage
    (PiLp.continuous_ofLp 2 _)
  have sub : U ⊆ box l w := by
    intro x hx
    have h : ∀ i, 0 < x i ∧ x i < ![l, w] i := by simpa [U, Set.mem_pi] using hx
    exact box_mem.mpr ⟨⟨(h 0).1.le, (h 0).2.le⟩, ⟨(h 1).1.le, (h 1).2.le⟩⟩
  apply (show U.Nonempty from ?_).mono (interior_maximal sub hu)
  refine ⟨point (l / 2) (w / 2), ?_⟩
  simp [U, point, Set.mem_pi, Fin.forall_fin_two, hl, hw]

private lemma box_area {l w : ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w) :
    (volume (box l w)).toReal = l * w := by
  unfold box
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi, Fin.prod_univ_two, hl, hw, ENNReal.toReal_mul]

private lemma cut_fold {S R : Set Plane} {g : Plane → Space} (hg : Fold S g)
    (hR : IsClosed R) (hc : Convex ℝ R) (v : Plane) (sub : ∀ x ∈ R, x + v ∈ S) :
    Fold R (fun x => g (x + v)) := by
  classical
  obtain ⟨hg, P, hP, hgP⟩ := hg
  refine ⟨hg.comp (continuous_id.add continuous_const).continuousOn sub, ?_⟩
  let part (C : Set Plane) := R ∩ (fun x : Plane => x + v) ⁻¹' C
  refine ⟨P.image part, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Finset.mem_image]
    constructor
    · intro hx
      have hs := sub x hx
      rw [hP] at hs
      obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hs
      obtain ⟨hm, hxC⟩ := Set.mem_iUnion.mp hC
      exact ⟨part C, ⟨⟨C, hm, rfl⟩, hx, hxC⟩⟩
    · rintro ⟨_, ⟨⟨C, _, rfl⟩, hx, _⟩⟩
      exact hx
  · intro C hC
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hd, hcD, hgD⟩ := hgP D hD
    refine ⟨hR.inter (hd.preimage (continuous_id.add continuous_const)), ?_, ?_⟩
    · apply hc.inter
      intro x hx y hy a b ha hb hab
      change (a • x + b • y) + v ∈ D
      have he : a • (x + v) + b • (y + v) = (a • x + b • y) + v := by
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      rw [← he]
      exact hcD hx hy ha hb hab
    · intro x hx y hy
      exact (hgD _ hx.2 _ hy.2).trans (dist_add_right ..)

private lemma cut_mem {n : ℕ} (hn : 0 < n) {l w : ℝ} (hl : 0 < l)
    (x : Plane) (hx : x ∈ box ((n : ℝ) * l) w) :
    ∃ j : Fin n, x - shift ((j.val : ℝ) * l) ∈ box l w := by
  have split_intervals (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 0 ≤ t) (hb : t ≤ (m : ℝ) * l) :
      ∃ j : Fin m, (j.val : ℝ) * l ≤ t ∧ t ≤ (j.val : ℝ) * l + l := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : (m : ℝ) * l ≤ t
      · exact ⟨⟨m, Nat.lt_succ_self _⟩, h, by push_cast at hb; linarith⟩
      · have hm' : 0 < m := by
          by_contra! hz
          have he : m = 0 := by omega
          subst m
          exact h (by simpa using ht)
        obtain ⟨j, hj⟩ := ih hm' (le_of_not_ge h)
        exact ⟨j.castSucc, hj⟩
  obtain ⟨⟨h0, h1⟩, h2⟩ := box_mem.mp hx
  obtain ⟨j, lo, hi⟩ := split_intervals n hn (x 0) h0 h1
  refine ⟨j, box_mem.mpr ?_⟩
  change (0 ≤ x 0 - (j.val : ℝ) * l ∧ x 0 - (j.val : ℝ) * l ≤ l) ∧ (0 ≤ x 1 - 0 ∧ x 1 - 0 ≤ w)
  exact ⟨⟨by linarith, by linarith⟩, by simpa using h2⟩

private lemma feasible_of_ribbon {n : ℕ} (hn : 0 < n) {L w : ℝ} (hL : 0 < L) (hw : 0 < w)
    (G : Plane → Space) (hfold : Fold (box L w) G)
    (hcov : ∀ y ∈ surface, ∃ x ∈ box L w, G x = y) :
    (L / (n : ℝ)) * w ∈ feasible n := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl : 0 < L / (n : ℝ) := div_pos hL hnR
  refine ⟨box (L / (n : ℝ)) w, box_compact _ _, box_convex _ _, box_interior hl hw,
    box_area hl.le hw.le, fun j x => G (x + shift ((j.val : ℝ) * (L / (n : ℝ)))), ?_, ?_⟩
  · intro j
    refine cut_fold hfold (box_closed _ _) (box_convex _ _) _ ?_
    intro x hx
    obtain ⟨⟨h0, h1⟩, h2⟩ := box_mem.mp hx
    refine box_mem.mpr ⟨⟨?_, ?_⟩, ?_⟩
    · change 0 ≤ x 0 + (j.val : ℝ) * (L / (n : ℝ))
      have hj : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
      nlinarith
    · change x 0 + (j.val : ℝ) * (L / (n : ℝ)) ≤ L
      have hj : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
      have hmul : ((j.val : ℝ) + 1) * (L / (n : ℝ)) ≤ (n : ℝ) * (L / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hj hl.le
      rw [mul_div_cancel₀ _ hnR.ne'] at hmul
      linarith
    · simpa [shift] using h2
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hcov y hy
    have hLmul : L = (n : ℝ) * (L / (n : ℝ)) := (mul_div_cancel₀ L hnR.ne').symm
    rw [hLmul] at hx
    obtain ⟨j, hxj⟩ := cut_mem hn hl x hx
    refine ⟨j, x - shift ((j.val : ℝ) * (L / (n : ℝ))), hxj, ?_⟩
    simp

/-! ## Affine piecewise-isometric 2D ribbon folds -/

private def mkAff (a b c d e f : ℝ) : Plane →ᵃ[ℝ] Plane :=
  { toFun := fun p => point (a * p 0 + b * p 1 + c) (d * p 0 + e * p 1 + f)
    linear :=
      { toFun := fun p => point (a * p 0 + b * p 1) (d * p 0 + e * p 1)
        map_add' := fun x y => plane_ext (by simp; ring) (by simp; ring)
        map_smul' := fun r x => plane_ext (by simp; ring) (by simp; ring) }
    map_vadd' := fun x v => plane_ext (by simp [vadd_eq_add]; ring) (by simp [vadd_eq_add]; ring) }

private lemma mkAff_apply (a b c d e f : ℝ) (p : Plane) :
    mkAff a b c d e f p = point (a * p 0 + b * p 1 + c) (d * p 0 + e * p 1 + f) := rfl

private lemma mkAff_isometry {a b c d e f : ℝ}
    (h1 : a ^ 2 + d ^ 2 = 1) (h2 : b ^ 2 + e ^ 2 = 1) (h3 : a * b + d * e = 0) :
    Isometry (mkAff a b c d e f) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist2, dist2]
  congr 1
  simp only [mkAff_apply, point_apply_zero, point_apply_one]
  linear_combination (x 0 - y 0) ^ 2 * h1 + (x 1 - y 1) ^ 2 * h2 + 2 * (x 0 - y 0) * (x 1 - y 1) * h3

private def AffineFold2D (S : Set Plane) (f : Plane → Plane) : Prop :=
  ContinuousOn f S ∧ ∃ panels : Finset (Set Plane),
    S = ⋃ C ∈ panels, C ∧ ∀ C ∈ panels, IsClosed C ∧ Convex ℝ C ∧
      ∃ T : Plane →ᵃ[ℝ] Plane, Set.EqOn f T C ∧ Isometry T

private lemma affineFold2D_translate {S : Set Plane} {f : Plane → Plane}
    (hf : AffineFold2D S f) (v : Plane) :
    AffineFold2D S (fun p => f p + v) := by
  obtain ⟨hcont, P, hP, hpanels⟩ := hf
  refine ⟨hcont.add continuousOn_const, P, hP, ?_⟩
  intro C hC
  obtain ⟨hCl, hCv, T, hEq, hIso⟩ := hpanels C hC
  refine ⟨hCl, hCv, T + AffineMap.const ℝ Plane v, ?_, ?_⟩
  · intro x hx
    simp [hEq hx]
  · rw [isometry_iff_dist_eq]
    intro x y
    change dist (T x + v) (T y + v) = dist x y
    rw [dist_add_right, hIso.dist_eq]

private lemma linear_halfspace_closed (a b c : ℝ) :
    IsClosed {p : Plane | a * p 0 + b * p 1 ≤ c} :=
  isClosed_le ((continuous_const.mul (continuous_coord 0)).add (continuous_const.mul (continuous_coord 1)))
    continuous_const

private lemma linear_halfspace_convex (a b c : ℝ) :
    Convex ℝ {p : Plane | a * p 0 + b * p 1 ≤ c} := by
  intro x hx y hy r s hr hs hrs
  change a * (r * x 0 + s * y 0) + b * (r * x 1 + s * y 1) ≤ c
  have hx' : a * x 0 + b * x 1 ≤ c := hx
  have hy' : a * y 0 + b * y 1 ≤ c := hy
  have hlin : a * (r * x 0 + s * y 0) + b * (r * x 1 + s * y 1) =
      r * (a * x 0 + b * x 1) + s * (a * y 0 + b * y 1) := by ring
  rw [hlin]
  calc r * (a * x 0 + b * x 1) + s * (a * y 0 + b * y 1)
      ≤ r * c + s * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx' hr) (mul_le_mul_of_nonneg_left hy' hs)
    _ = c := by linear_combination c * hrs

private lemma shift_preimage_box {L₁ L₂ w : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    box (L₁ + L₂) w = box L₁ w ∪ (fun p => p - shift L₁) ⁻¹' box L₂ w := by
  ext x
  simp only [Set.mem_union, Set.mem_preimage, box_mem]
  change ((0 ≤ x 0 ∧ x 0 ≤ L₁ + L₂) ∧ (0 ≤ x 1 ∧ x 1 ≤ w)) ↔
    (((0 ≤ x 0 ∧ x 0 ≤ L₁) ∧ (0 ≤ x 1 ∧ x 1 ≤ w)) ∨
     ((0 ≤ x 0 - L₁ ∧ x 0 - L₁ ≤ L₂) ∧ (0 ≤ x 1 - 0 ∧ x 1 - 0 ≤ w)))
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    by_cases h : x 0 ≤ L₁
    · exact Or.inl ⟨⟨h0, h⟩, h2⟩
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, by simpa using h2⟩
  · rintro (⟨⟨h0, h1⟩, h2⟩ | ⟨⟨h0, h1⟩, h2⟩)
    · exact ⟨⟨h0, by linarith⟩, h2⟩
    · exact ⟨⟨by linarith, by linarith⟩, by simpa using h2⟩

private def glue2 (f₁ f₂ : Plane → Plane) (L₁ : ℝ) (p : Plane) : Plane :=
  if p 0 ≤ L₁ then f₁ p else f₂ (p - shift L₁)

private lemma glue2_eq_left {f₁ f₂ : Plane → Plane} {L₁ w : ℝ} {p : Plane}
    (hp : p ∈ box L₁ w) : glue2 f₁ f₂ L₁ p = f₁ p := by
  simp [glue2, (box_mem.mp hp).1.2]

private lemma glue2_eq_right {f₁ f₂ : Plane → Plane} {L₁ L₂ w : ℝ}
    (hseam : ∀ t, 0 ≤ t → t ≤ w → f₁ (point L₁ t) = f₂ (point 0 t))
    {p : Plane} (hp : p - shift L₁ ∈ box L₂ w) :
    glue2 f₁ f₂ L₁ p = f₂ (p - shift L₁) := by
  have hmem := box_mem.mp hp
  have hp0 : L₁ ≤ p 0 := by
    have : 0 ≤ p 0 - L₁ := hmem.1.1
    linarith
  have hp1 : 0 ≤ p 1 ∧ p 1 ≤ w := by simpa [shift] using hmem.2
  unfold glue2
  split_ifs with h
  · have heq : p 0 = L₁ := le_antisymm h hp0
    have hp_eq : p = point L₁ (p 1) := plane_ext heq rfl
    have hsub_eq : p - shift L₁ = point 0 (p 1) :=
      plane_ext (by change p 0 - L₁ = 0; linarith) (by change p 1 - 0 = p 1; ring)
    rw [hsub_eq, hp_eq]
    exact hseam (p 1) hp1.1 hp1.2
  · rfl

private lemma glue2_apply_shift {f₁ f₂ : Plane → Plane} {L₁ L₂ w : ℝ}
    (hseam : ∀ t, 0 ≤ t → t ≤ w → f₁ (point L₁ t) = f₂ (point 0 t))
    {p : Plane} (hp : p ∈ box L₂ w) :
    glue2 f₁ f₂ L₁ (p + shift L₁) = f₂ p := by
  have h := glue2_eq_right (f₁ := f₁) (f₂ := f₂) (L₁ := L₁) (L₂ := L₂) (w := w) hseam
    (p := p + shift L₁) (by simpa using hp)
  simpa using h

private lemma affineFold2D_glue {L₁ L₂ w : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    {f₁ f₂ : Plane → Plane}
    (hf₁ : AffineFold2D (box L₁ w) f₁) (hf₂ : AffineFold2D (box L₂ w) f₂)
    (hseam : ∀ t, 0 ≤ t → t ≤ w → f₁ (point L₁ t) = f₂ (point 0 t)) :
    AffineFold2D (box (L₁ + L₂) w) (glue2 f₁ f₂ L₁) := by
  classical
  obtain ⟨hc₁, P₁, hP₁, hpan₁⟩ := hf₁
  obtain ⟨hc₂, P₂, hP₂, hpan₂⟩ := hf₂
  have hsub_cont : Continuous (fun p : Plane => p - shift L₁) := continuous_id.sub continuous_const
  let B₂ : Set Plane := (fun p => p - shift L₁) ⁻¹' box L₂ w
  have hB₂_cl : IsClosed B₂ := (box_closed L₂ w).preimage hsub_cont
  have hcont : ContinuousOn (glue2 f₁ f₂ L₁) (box (L₁ + L₂) w) := by
    rw [shift_preimage_box hL₁ hL₂]
    refine continuousOn_union_closed (box_closed L₁ w) hB₂_cl ?_ ?_
    · exact hc₁.congr fun p hp => glue2_eq_left hp
    · exact (hc₂.comp hsub_cont.continuousOn (fun _ hp => hp)).congr
        fun p hp => glue2_eq_right hseam hp
  let shC (C : Set Plane) : Set Plane := (fun p => p - shift L₁) ⁻¹' C
  refine ⟨hcont, P₁ ∪ P₂.image shC, ?_, ?_⟩
  · rw [shift_preimage_box hL₁ hL₂]
    ext x
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_iUnion, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hx1 | hx2)
      · rw [hP₁] at hx1
        obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hx1
        obtain ⟨hm, hxC⟩ := Set.mem_iUnion.mp hC
        exact ⟨C, Or.inl hm, hxC⟩
      · rw [hP₂] at hx2
        obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hx2
        obtain ⟨hm, hxC⟩ := Set.mem_iUnion.mp hC
        exact ⟨shC C, Or.inr ⟨C, hm, rfl⟩, hxC⟩
    · rintro ⟨C, (hC1 | ⟨D, hD, rfl⟩), hxC⟩
      · left; rw [hP₁]; exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hC1, hxC⟩⟩
      · right; rw [hP₂]; exact Set.mem_iUnion.mpr ⟨D, Set.mem_iUnion.mpr ⟨hD, hxC⟩⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with hC1 | hC2
    · obtain ⟨hCl, hCv, T, hEq, hIso⟩ := hpan₁ C hC1
      refine ⟨hCl, hCv, T, ?_, hIso⟩
      intro x hx
      have hxB : x ∈ box L₁ w := by
        rw [hP₁]; exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hC1, hx⟩⟩
      rw [glue2_eq_left hxB]
      exact hEq hx
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC2
      obtain ⟨hCl, hCv, T, hEq, hIso⟩ := hpan₂ D hD
      let S_aff : Plane →ᵃ[ℝ] Plane := mkAff 1 0 (-L₁) 0 1 0
      have hS_eq : ∀ p : Plane, S_aff p = p - shift L₁ := fun p =>
        plane_ext (by simp [S_aff, mkAff_apply, shift]; ring) (by simp [S_aff, mkAff_apply, shift])
      have hS_iso : Isometry S_aff := mkAff_isometry (by norm_num) (by norm_num) (by norm_num)
      refine ⟨hCl.preimage hsub_cont, ?_, T.comp S_aff, ?_, hIso.comp hS_iso⟩
      · have : shC D = S_aff ⁻¹' D := by ext p; simp [shC, hS_eq]
        rw [this]
        exact hCv.affine_preimage S_aff
      · intro x hx
        have hxB : x - shift L₁ ∈ box L₂ w := by
          rw [hP₂]; exact Set.mem_iUnion.mpr ⟨D, Set.mem_iUnion.mpr ⟨hD, hx⟩⟩
        rw [glue2_eq_right hseam hxB]
        simp only [AffineMap.comp_apply, hS_eq]
        exact hEq hx

/-! ## Atomic 2D ribbon pieces -/

private def straightRight (p : Plane) : Plane := p

private lemma affineFold2D_straightRight (A w : ℝ) :
    AffineFold2D (box A w) straightRight := by
  refine ⟨continuousOn_id, {box A w}, by simp, ?_⟩
  intro C hC
  rw [Finset.mem_singleton.mp hC]
  refine ⟨box_closed A w, box_convex A w, mkAff 1 0 0 0 1 0, ?_,
    mkAff_isometry (by norm_num) (by norm_num) (by norm_num)⟩
  intro x _
  exact plane_ext (by simp [straightRight, mkAff_apply]) (by simp [straightRight, mkAff_apply])

private def straightLeft (A w : ℝ) (p : Plane) : Plane := point (A - p 0) (2 * w - p 1)

private lemma affineFold2D_straightLeft (A w : ℝ) :
    AffineFold2D (box A w) (straightLeft A w) := by
  let T := mkAff (-1) 0 A 0 (-1) (2 * w)
  have hEq : ∀ p, straightLeft A w p = T p := fun p =>
    plane_ext (by simp [straightLeft, T, mkAff_apply]; ring)
      (by simp [straightLeft, T, mkAff_apply]; ring)
  refine ⟨(continuous_point (continuous_const.sub (continuous_coord 0))
      (continuous_const.sub (continuous_coord 1))).continuousOn, {box A w}, by simp, ?_⟩
  intro C hC
  rw [Finset.mem_singleton.mp hC]
  exact ⟨box_closed A w, box_convex A w, T, fun x _ => hEq x,
    mkAff_isometry (by norm_num) (by norm_num) (by norm_num)⟩

private def turnRight (w : ℝ) (p : Plane) : Plane :=
  if p 0 ≤ p 1 then p
  else if p 0 + p 1 ≤ 2 * w then point (p 1) (p 0)
  else point (2 * w - p 0) (2 * w - p 1)

private lemma turnRight_left {w t : ℝ} (ht0 : 0 ≤ t) :
    turnRight w (point 0 t) = point 0 t := by
  simp [turnRight, ht0]

private lemma turnRight_right {w t : ℝ} (hw : 0 < w) (ht0 : 0 ≤ t) (htw : t ≤ w) :
    turnRight w (point (2 * w) t) = point 0 (2 * w - t) := by
  have h1 : ¬ ((point (2 * w) t) 0 ≤ (point (2 * w) t) 1) := by
    simp only [point_apply_zero, point_apply_one]; linarith
  unfold turnRight
  rw [if_neg h1]
  by_cases h2 : (point (2 * w) t) 0 + (point (2 * w) t) 1 ≤ 2 * w
  · rw [if_pos h2]
    have ht : t = 0 := by simp only [point_apply_zero, point_apply_one] at h2; linarith
    subst ht
    exact plane_ext (by simp) (by simp)
  · rw [if_neg h2]
    exact plane_ext (by simp) (by simp)

private lemma affineFold2D_turnRight {w : ℝ} (hw : 0 < w) :
    AffineFold2D (box (2 * w) w) (turnRight w) := by
  classical
  let B := box (2 * w) w
  let C₁ : Set Plane := B ∩ {p | 1 * p 0 + (-1) * p 1 ≤ 0}
  let C₂ : Set Plane := B ∩ {p | (-1) * p 0 + 1 * p 1 ≤ 0} ∩ {p | 1 * p 0 + 1 * p 1 ≤ 2 * w}
  let C₃ : Set Plane := B ∩ {p | (-1) * p 0 + (-1) * p 1 ≤ -(2 * w)}
  let T₁ := mkAff 1 0 0 0 1 0
  let T₂ := mkAff 0 1 0 1 0 0
  let T₃ := mkAff (-1) 0 (2 * w) 0 (-1) (2 * w)
  have hEq₁ : Set.EqOn (turnRight w) T₁ C₁ := by
    intro p hp
    have hle : p 0 ≤ p 1 := by have := hp.2; dsimp at this; linarith
    simp only [turnRight, if_pos hle]
    exact plane_ext (by simp [T₁, mkAff_apply]) (by simp [T₁, mkAff_apply])
  have hEq₂ : Set.EqOn (turnRight w) T₂ C₂ := by
    intro p hp
    have h1 : p 1 ≤ p 0 := by have := hp.1.2; dsimp at this; linarith
    have h2 : p 0 + p 1 ≤ 2 * w := by have := hp.2; dsimp at this; linarith
    unfold turnRight
    split_ifs with hlt
    · have heq : p 0 = p 1 := le_antisymm hlt h1
      exact plane_ext (by simp [T₂, mkAff_apply, heq]) (by simp [T₂, mkAff_apply, heq])
    · exact plane_ext (by simp [T₂, mkAff_apply]) (by simp [T₂, mkAff_apply])
  have hEq₃ : Set.EqOn (turnRight w) T₃ C₃ := by
    intro p hp
    have hB := box_mem.mp hp.1
    have h2 : 2 * w ≤ p 0 + p 1 := by have := hp.2; dsimp at this; linarith
    unfold turnRight
    split_ifs with hlt hle
    · have hp0 : p 0 = w := by linarith
      have hp1 : p 1 = w := by linarith
      exact plane_ext (by simp [T₃, mkAff_apply, hp0]; ring) (by simp [T₃, mkAff_apply, hp1]; ring)
    · have heq : p 0 + p 1 = 2 * w := le_antisymm hle h2
      exact plane_ext (by simp [T₃, mkAff_apply]; linarith) (by simp [T₃, mkAff_apply]; linarith)
    · exact plane_ext (by simp [T₃, mkAff_apply]; ring) (by simp [T₃, mkAff_apply]; ring)
  have hCl₁ : IsClosed C₁ := (box_closed _ _).inter (linear_halfspace_closed _ _ _)
  have hCl₂ : IsClosed C₂ := ((box_closed _ _).inter (linear_halfspace_closed _ _ _)).inter (linear_halfspace_closed _ _ _)
  have hCl₃ : IsClosed C₃ := (box_closed _ _).inter (linear_halfspace_closed _ _ _)
  have hCv₁ : Convex ℝ C₁ := (box_convex _ _).inter (linear_halfspace_convex _ _ _)
  have hCv₂ : Convex ℝ C₂ := ((box_convex _ _).inter (linear_halfspace_convex _ _ _)).inter (linear_halfspace_convex _ _ _)
  have hCv₃ : Convex ℝ C₃ := (box_convex _ _).inter (linear_halfspace_convex _ _ _)
  have hcov : B = C₁ ∪ (C₂ ∪ C₃) := by
    ext p
    simp only [C₁, C₂, C₃, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hp
      by_cases h1 : p 0 ≤ p 1
      · exact Or.inl ⟨hp, by linarith⟩
      · by_cases h2 : p 0 + p 1 ≤ 2 * w
        · exact Or.inr (Or.inl ⟨⟨hp, by linarith⟩, by linarith⟩)
        · exact Or.inr (Or.inr ⟨hp, by linarith⟩)
    · rintro (⟨hp, _⟩ | ⟨⟨hp, _⟩, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hIso₁ : Isometry T₁ := mkAff_isometry (by norm_num) (by norm_num) (by norm_num)
  have hIso₂ : Isometry T₂ := mkAff_isometry (by norm_num) (by norm_num) (by norm_num)
  have hIso₃ : Isometry T₃ := mkAff_isometry (by norm_num) (by norm_num) (by norm_num)
  have hcont : ContinuousOn (turnRight w) B := by
    rw [hcov]
    refine continuousOn_union_closed hCl₁ (hCl₂.union hCl₃) ?_
      (continuousOn_union_closed hCl₂ hCl₃ ?_ ?_)
    · exact hIso₁.continuous.continuousOn.congr hEq₁
    · exact hIso₂.continuous.continuousOn.congr hEq₂
    · exact hIso₃.continuous.continuousOn.congr hEq₃
  refine ⟨hcont, {C₁, C₂, C₃}, ?_, ?_⟩
  · change B = _; rw [hcov]; ext p; simp [or_assoc]
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · exact ⟨hCl₁, hCv₁, T₁, hEq₁, hIso₁⟩
    · exact ⟨hCl₂, hCv₂, T₂, hEq₂, hIso₂⟩
    · exact ⟨hCl₃, hCv₃, T₃, hEq₃, hIso₃⟩

private def turnLeft (w : ℝ) (p : Plane) : Plane :=
  if p 0 + p 1 ≤ w then point (-p 0) (2 * w - p 1)
  else if p 0 ≤ w + p 1 then point (p 1 - w) (w + p 0)
  else point (p 0 - 2 * w) (2 * w + p 1)

private lemma turnLeft_left {w t : ℝ} (htw : t ≤ w) :
    turnLeft w (point 0 t) = point 0 (2 * w - t) := by
  unfold turnLeft
  simp only [point_apply_zero, point_apply_one, zero_add, if_pos htw, neg_zero]

private lemma turnLeft_right {w t : ℝ} (hw : 0 < w) (ht0 : 0 ≤ t) (htw : t ≤ w) :
    turnLeft w (point (2 * w) t) = point 0 (2 * w + t) := by
  have h1 : ¬ ((point (2 * w) t) 0 + (point (2 * w) t) 1 ≤ w) := by
    simp only [point_apply_zero, point_apply_one]; linarith
  unfold turnLeft
  rw [if_neg h1]
  by_cases h2 : (point (2 * w) t) 0 ≤ w + (point (2 * w) t) 1
  · rw [if_pos h2]
    have ht : t = w := by simp only [point_apply_zero, point_apply_one] at h2; linarith
    subst ht
    exact plane_ext (by simp) (by simp; ring)
  · rw [if_neg h2]
    exact plane_ext (by simp) (by simp)

private lemma affineFold2D_turnLeft {w : ℝ} (hw : 0 < w) :
    AffineFold2D (box (2 * w) w) (turnLeft w) := by
  classical
  let B := box (2 * w) w
  let C₁ : Set Plane := B ∩ {p | 1 * p 0 + 1 * p 1 ≤ w}
  let C₂ : Set Plane := B ∩ {p | (-1) * p 0 + (-1) * p 1 ≤ -w} ∩ {p | 1 * p 0 + (-1) * p 1 ≤ w}
  let C₃ : Set Plane := B ∩ {p | (-1) * p 0 + 1 * p 1 ≤ -w}
  let T₁ := mkAff (-1) 0 0 0 (-1) (2 * w)
  let T₂ := mkAff 0 1 (-w) 1 0 w
  let T₃ := mkAff 1 0 (-(2 * w)) 0 1 (2 * w)
  have hEq₁ : Set.EqOn (turnLeft w) T₁ C₁ := by
    intro p hp
    have hle : p 0 + p 1 ≤ w := by have := hp.2; dsimp at this; linarith
    simp only [turnLeft, if_pos hle]
    exact plane_ext (by simp [T₁, mkAff_apply]) (by simp [T₁, mkAff_apply]; ring)
  have hEq₂ : Set.EqOn (turnLeft w) T₂ C₂ := by
    intro p hp
    have h1 : w ≤ p 0 + p 1 := by have := hp.1.2; dsimp at this; linarith
    have h2 : p 0 ≤ w + p 1 := by have := hp.2; dsimp at this; linarith
    unfold turnLeft
    split_ifs with hle
    · have heq : p 0 + p 1 = w := le_antisymm hle h1
      exact plane_ext (by simp [T₂, mkAff_apply]; linarith) (by simp [T₂, mkAff_apply]; linarith)
    · exact plane_ext (by simp [T₂, mkAff_apply]; ring) (by simp [T₂, mkAff_apply]; ring)
  have hEq₃ : Set.EqOn (turnLeft w) T₃ C₃ := by
    intro p hp
    have hB := box_mem.mp hp.1
    have h2 : w + p 1 ≤ p 0 := by have := hp.2; dsimp at this; linarith
    unfold turnLeft
    split_ifs with h1 h2'
    · have hp1 : p 1 = 0 := by linarith
      have hp0 : p 0 = w := by linarith
      exact plane_ext (by simp [T₃, mkAff_apply, hp0]; ring) (by simp [T₃, mkAff_apply, hp1])
    · have heq : p 0 = w + p 1 := le_antisymm h2' h2
      exact plane_ext (by simp [T₃, mkAff_apply]; linarith) (by simp [T₃, mkAff_apply]; linarith)
    · exact plane_ext (by simp [T₃, mkAff_apply]; ring) (by simp [T₃, mkAff_apply]; ring)
  have hCl₁ : IsClosed C₁ := (box_closed _ _).inter (linear_halfspace_closed _ _ _)
  have hCl₂ : IsClosed C₂ := ((box_closed _ _).inter (linear_halfspace_closed _ _ _)).inter (linear_halfspace_closed _ _ _)
  have hCl₃ : IsClosed C₃ := (box_closed _ _).inter (linear_halfspace_closed _ _ _)
  have hCv₁ : Convex ℝ C₁ := (box_convex _ _).inter (linear_halfspace_convex _ _ _)
  have hCv₂ : Convex ℝ C₂ := ((box_convex _ _).inter (linear_halfspace_convex _ _ _)).inter (linear_halfspace_convex _ _ _)
  have hCv₃ : Convex ℝ C₃ := (box_convex _ _).inter (linear_halfspace_convex _ _ _)
  have hcov : B = C₁ ∪ (C₂ ∪ C₃) := by
    ext p
    simp only [C₁, C₂, C₃, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hp
      by_cases h1 : p 0 + p 1 ≤ w
      · exact Or.inl ⟨hp, by linarith⟩
      · by_cases h2 : p 0 ≤ w + p 1
        · exact Or.inr (Or.inl ⟨⟨hp, by linarith⟩, by linarith⟩)
        · exact Or.inr (Or.inr ⟨hp, by linarith⟩)
    · rintro (⟨hp, _⟩ | ⟨⟨hp, _⟩, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hIso₁ : Isometry T₁ := mkAff_isometry (by norm_num) (by norm_num) (by norm_num)
  have hIso₂ : Isometry T₂ := mkAff_isometry (by norm_num) (by norm_num) (by norm_num)
  have hIso₃ : Isometry T₃ := mkAff_isometry (by norm_num) (by norm_num) (by norm_num)
  have hcont : ContinuousOn (turnLeft w) B := by
    rw [hcov]
    refine continuousOn_union_closed hCl₁ (hCl₂.union hCl₃) ?_
      (continuousOn_union_closed hCl₂ hCl₃ ?_ ?_)
    · exact hIso₁.continuous.continuousOn.congr hEq₁
    · exact hIso₂.continuous.continuousOn.congr hEq₂
    · exact hIso₃.continuous.continuousOn.congr hEq₃
  refine ⟨hcont, {C₁, C₂, C₃}, ?_, ?_⟩
  · change B = _; rw [hcov]; ext p; simp [or_assoc]
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl
    · exact ⟨hCl₁, hCv₁, T₁, hEq₁, hIso₁⟩
    · exact ⟨hCl₂, hCv₂, T₂, hEq₂, hIso₂⟩
    · exact ⟨hCl₃, hCv₃, T₃, hEq₃, hIso₃⟩

private def halfTurnLeftIn (w : ℝ) (p : Plane) : Plane :=
  if p 0 + p 1 ≤ w then point (-p 0) (2 * w - p 1)
  else point (p 1 - w) (w + p 0)

private lemma halfTurnLeftIn_left {w t : ℝ} (htw : t ≤ w) :
    halfTurnLeftIn w (point 0 t) = point 0 (2 * w - t) := by
  unfold halfTurnLeftIn
  simp only [point_apply_zero, point_apply_one, zero_add, if_pos htw, neg_zero]

private lemma halfTurnLeftIn_right {w t : ℝ} (ht0 : 0 ≤ t) :
    halfTurnLeftIn w (point w t) = point (t - w) (2 * w) := by
  unfold halfTurnLeftIn
  by_cases h : (point w t) 0 + (point w t) 1 ≤ w
  · rw [if_pos h]
    have ht : t = 0 := by simp only [point_apply_zero, point_apply_one] at h; linarith
    subst ht
    exact plane_ext (by simp) (by simp)
  · rw [if_neg h]
    exact plane_ext (by simp) (by simp; ring)

private lemma affineFold2D_halfTurnLeftIn (w : ℝ) :
    AffineFold2D (box w w) (halfTurnLeftIn w) := by
  classical
  let B := box w w
  let C₁ : Set Plane := B ∩ {p | 1 * p 0 + 1 * p 1 ≤ w}
  let C₂ : Set Plane := B ∩ {p | (-1) * p 0 + (-1) * p 1 ≤ -w}
  let T₁ := mkAff (-1) 0 0 0 (-1) (2 * w)
  let T₂ := mkAff 0 1 (-w) 1 0 w
  have hEq₁ : Set.EqOn (halfTurnLeftIn w) T₁ C₁ := by
    intro p hp
    have hle : p 0 + p 1 ≤ w := by have := hp.2; dsimp at this; linarith
    simp only [halfTurnLeftIn, if_pos hle]
    exact plane_ext (by simp [T₁, mkAff_apply]) (by simp [T₁, mkAff_apply]; ring)
  have hEq₂ : Set.EqOn (halfTurnLeftIn w) T₂ C₂ := by
    intro p hp
    have h1 : w ≤ p 0 + p 1 := by have := hp.2; dsimp at this; linarith
    unfold halfTurnLeftIn
    split_ifs with hle
    · have heq : p 0 + p 1 = w := le_antisymm hle h1
      exact plane_ext (by simp [T₂, mkAff_apply]; linarith) (by simp [T₂, mkAff_apply]; linarith)
    · exact plane_ext (by simp [T₂, mkAff_apply]; ring) (by simp [T₂, mkAff_apply]; ring)
  have hCl₁ : IsClosed C₁ := (box_closed _ _).inter (linear_halfspace_closed _ _ _)
  have hCl₂ : IsClosed C₂ := (box_closed _ _).inter (linear_halfspace_closed _ _ _)
  have hCv₁ : Convex ℝ C₁ := (box_convex _ _).inter (linear_halfspace_convex _ _ _)
  have hCv₂ : Convex ℝ C₂ := (box_convex _ _).inter (linear_halfspace_convex _ _ _)
  have hcov : B = C₁ ∪ C₂ := by
    ext p
    simp only [C₁, C₂, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hp
      by_cases h1 : p 0 + p 1 ≤ w
      · exact Or.inl ⟨hp, by linarith⟩
      · exact Or.inr ⟨hp, by linarith⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hIso₁ : Isometry T₁ := mkAff_isometry (by norm_num) (by norm_num) (by norm_num)
  have hIso₂ : Isometry T₂ := mkAff_isometry (by norm_num) (by norm_num) (by norm_num)
  have hcont : ContinuousOn (halfTurnLeftIn w) B := by
    rw [hcov]
    exact continuousOn_union_closed hCl₁ hCl₂
      (hIso₁.continuous.continuousOn.congr hEq₁) (hIso₂.continuous.continuousOn.congr hEq₂)
  refine ⟨hcont, {C₁, C₂}, ?_, ?_⟩
  · change B = _; rw [hcov]; ext p; simp
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact ⟨hCl₁, hCv₁, T₁, hEq₁, hIso₁⟩
    · exact ⟨hCl₂, hCv₂, T₂, hEq₂, hIso₂⟩

private def halfTurnLeftOut (w : ℝ) (p : Plane) : Plane :=
  if p 0 ≤ p 1 then point (p 1 - w) (p 0)
  else point (p 0 - w) (p 1)

private lemma halfTurnLeftOut_left {w t : ℝ} (ht0 : 0 ≤ t) :
    halfTurnLeftOut w (point 0 t) = point (t - w) 0 := by
  unfold halfTurnLeftOut
  simp [ht0]

private lemma halfTurnLeftOut_right {w t : ℝ} (htw : t ≤ w) :
    halfTurnLeftOut w (point w t) = point 0 t := by
  unfold halfTurnLeftOut
  by_cases h : (point w t) 0 ≤ (point w t) 1
  · rw [if_pos h]
    have ht : t = w := by simp only [point_apply_zero, point_apply_one] at h; linarith
    subst ht
    exact plane_ext (by simp) (by simp)
  · rw [if_neg h]
    exact plane_ext (by simp) (by simp)

private lemma affineFold2D_halfTurnLeftOut (w : ℝ) :
    AffineFold2D (box w w) (halfTurnLeftOut w) := by
  classical
  let B := box w w
  let C₁ : Set Plane := B ∩ {p | 1 * p 0 + (-1) * p 1 ≤ 0}
  let C₂ : Set Plane := B ∩ {p | (-1) * p 0 + 1 * p 1 ≤ 0}
  let T₁ := mkAff 0 1 (-w) 1 0 0
  let T₂ := mkAff 1 0 (-w) 0 1 0
  have hEq₁ : Set.EqOn (halfTurnLeftOut w) T₁ C₁ := by
    intro p hp
    have hle : p 0 ≤ p 1 := by have := hp.2; dsimp at this; linarith
    simp only [halfTurnLeftOut, if_pos hle]
    exact plane_ext (by simp [T₁, mkAff_apply]; ring) (by simp [T₁, mkAff_apply])
  have hEq₂ : Set.EqOn (halfTurnLeftOut w) T₂ C₂ := by
    intro p hp
    have h1 : p 1 ≤ p 0 := by have := hp.2; dsimp at this; linarith
    unfold halfTurnLeftOut
    split_ifs with hle
    · have heq : p 0 = p 1 := le_antisymm hle h1
      exact plane_ext (by simp [T₂, mkAff_apply, heq]; ring) (by simp [T₂, mkAff_apply, heq])
    · exact plane_ext (by simp [T₂, mkAff_apply]; ring) (by simp [T₂, mkAff_apply])
  have hCl₁ : IsClosed C₁ := (box_closed _ _).inter (linear_halfspace_closed _ _ _)
  have hCl₂ : IsClosed C₂ := (box_closed _ _).inter (linear_halfspace_closed _ _ _)
  have hCv₁ : Convex ℝ C₁ := (box_convex _ _).inter (linear_halfspace_convex _ _ _)
  have hCv₂ : Convex ℝ C₂ := (box_convex _ _).inter (linear_halfspace_convex _ _ _)
  have hcov : B = C₁ ∪ C₂ := by
    ext p
    simp only [C₁, C₂, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro hp
      by_cases h1 : p 0 ≤ p 1
      · exact Or.inl ⟨hp, by linarith⟩
      · exact Or.inr ⟨hp, by linarith⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hIso₁ : Isometry T₁ := mkAff_isometry (by norm_num) (by norm_num) (by norm_num)
  have hIso₂ : Isometry T₂ := mkAff_isometry (by norm_num) (by norm_num) (by norm_num)
  have hcont : ContinuousOn (halfTurnLeftOut w) B := by
    rw [hcov]
    exact continuousOn_union_closed hCl₁ hCl₂
      (hIso₁.continuous.continuousOn.congr hEq₁) (hIso₂.continuous.continuousOn.congr hEq₂)
  refine ⟨hcont, {C₁, C₂}, ?_, ?_⟩
  · change B = _; rw [hcov]; ext p; simp
  · intro C hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact ⟨hCl₁, hCv₁, T₁, hEq₁, hIso₁⟩
    · exact ⟨hCl₂, hCv₂, T₂, hEq₂, hIso₂⟩

/-! ## Double strips and iterated 2D zig-zag covers -/

private def halfRight (A w : ℝ) : Plane → Plane :=
  glue2 straightRight (fun p => turnRight w p + shift A) A

private lemma halfRight_fold {A w : ℝ} (hA : 0 ≤ A) (hw : 0 < w) :
    AffineFold2D (box (A + 2 * w) w) (halfRight A w) := by
  refine affineFold2D_glue hA (by linarith) (affineFold2D_straightRight A w)
    (affineFold2D_translate (affineFold2D_turnRight hw) (shift A)) ?_
  intro t ht0 _
  rw [turnRight_left ht0]
  exact plane_ext (by simp [straightRight, shift]) (by simp [straightRight, shift])

private lemma halfRight_left {A w t : ℝ} (hA : 0 ≤ A) (ht0 : 0 ≤ t) (htw : t ≤ w) :
    halfRight A w (point 0 t) = point 0 t := by
  rw [halfRight, glue2_eq_left (box_mem.mpr ⟨⟨le_rfl, hA⟩, ⟨ht0, htw⟩⟩)]
  rfl

private lemma halfRight_right {A w t : ℝ} (hw : 0 < w) (ht0 : 0 ≤ t) (htw : t ≤ w) :
    halfRight A w (point (A + 2 * w) t) = point A (2 * w - t) := by
  have hpt : point (A + 2 * w) t = point (2 * w) t + shift A :=
    plane_ext (by simp [shift]; ring) (by simp [shift])
  rw [hpt, halfRight, glue2_apply_shift (L₂ := 2 * w) (w := w) _
    (point_mem_box.mpr ⟨⟨by linarith, le_rfl⟩, ⟨ht0, htw⟩⟩)]
  · rw [turnRight_right hw ht0 htw]
    exact plane_ext (by simp [shift]) (by simp [shift])
  · intro s hs0 _
    rw [turnRight_left hs0]
    exact plane_ext (by simp [straightRight, shift]) (by simp [straightRight, shift])

private def doubleBody (A w : ℝ) : Plane → Plane :=
  glue2 (halfRight A w) (straightLeft A w) (A + 2 * w)

private lemma doubleBody_fold {A w : ℝ} (hA : 0 ≤ A) (hw : 0 < w) :
    AffineFold2D (box (A + 2 * w + A) w) (doubleBody A w) := by
  refine affineFold2D_glue (by linarith) hA (halfRight_fold hA hw) (affineFold2D_straightLeft A w) ?_
  intro t ht0 htw
  rw [halfRight_right hw ht0 htw]
  exact plane_ext (by simp [straightLeft]) (by simp [straightLeft])

private lemma doubleBody_left {A w t : ℝ} (hA : 0 ≤ A) (hw : 0 < w) (ht0 : 0 ≤ t) (htw : t ≤ w) :
    doubleBody A w (point 0 t) = point 0 t := by
  rw [doubleBody, glue2_eq_left (point_mem_box.mpr ⟨⟨le_rfl, by linarith⟩, ⟨ht0, htw⟩⟩)]
  exact halfRight_left hA ht0 htw

private lemma doubleBody_right {A w t : ℝ} (hA : 0 ≤ A) (hw : 0 < w) (ht0 : 0 ≤ t) (htw : t ≤ w) :
    doubleBody A w (point (A + 2 * w + A) t) = point 0 (2 * w - t) := by
  have hpt : point (A + 2 * w + A) t = point A t + shift (A + 2 * w) :=
    plane_ext (by simp [shift]; ring) (by simp [shift])
  rw [hpt, doubleBody, glue2_apply_shift (L₂ := A) (w := w) _
    (point_mem_box.mpr ⟨⟨hA, le_rfl⟩, ⟨ht0, htw⟩⟩)]
  · exact plane_ext (by simp [straightLeft]) (by simp [straightLeft])
  · intro s hs0 hsw
    rw [halfRight_right hw hs0 hsw]
    exact plane_ext (by simp [straightLeft]) (by simp [straightLeft])

private lemma doubleBody_covers {A w x y : ℝ} (hA : 0 ≤ A) (hw : 0 < w)
    (hx0 : 0 ≤ x) (hxA : x ≤ A) (hy0 : 0 ≤ y) (hy2 : y ≤ 2 * w) :
    ∃ p ∈ box (A + 2 * w + A) w, doubleBody A w p = point x y := by
  by_cases hy : y ≤ w
  · refine ⟨point x y, point_mem_box.mpr ⟨⟨hx0, by linarith⟩, ⟨hy0, hy⟩⟩, ?_⟩
    rw [doubleBody, glue2_eq_left (point_mem_box.mpr ⟨⟨hx0, by linarith⟩, ⟨hy0, hy⟩⟩)]
    rw [halfRight, glue2_eq_left (point_mem_box.mpr ⟨⟨hx0, hxA⟩, ⟨hy0, hy⟩⟩)]
    rfl
  · let q := point (A - x) (2 * w - y)
    have hq : q ∈ box A w := point_mem_box.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    refine ⟨q + shift (A + 2 * w), ?_, ?_⟩
    · refine box_mem.mpr ⟨⟨?_, ?_⟩, ?_⟩
      · change 0 ≤ (A - x) + (A + 2 * w); linarith
      · change (A - x) + (A + 2 * w) ≤ A + 2 * w + A; linarith
      · change 0 ≤ (2 * w - y) + 0 ∧ (2 * w - y) + 0 ≤ w; constructor <;> linarith
    · rw [doubleBody, glue2_apply_shift (L₂ := A) (w := w) _ hq]
      · exact plane_ext (by simp [straightLeft, q]) (by simp [straightLeft, q])
      · intro s hs0 hsw
        rw [halfRight_right hw hs0 hsw]
        exact plane_ext (by simp [straightLeft]) (by simp [straightLeft])

private def doubleStrip (A w : ℝ) : Plane → Plane :=
  glue2 (doubleBody A w) (turnLeft w) (A + 2 * w + A)

private lemma doubleStrip_len_eq (A w : ℝ) : A + 2 * w + A + 2 * w = 2 * A + 4 * w := by ring

private lemma doubleStrip_fold {A w : ℝ} (hA : 0 ≤ A) (hw : 0 < w) :
    AffineFold2D (box (2 * A + 4 * w) w) (doubleStrip A w) := by
  rw [← doubleStrip_len_eq A w]
  refine affineFold2D_glue (by linarith) (by linarith) (doubleBody_fold hA hw)
    (affineFold2D_turnLeft hw) ?_
  intro t ht0 htw
  rw [doubleBody_right hA hw ht0 htw, turnLeft_left htw]

private lemma doubleStrip_left {A w t : ℝ} (hA : 0 ≤ A) (hw : 0 < w) (ht0 : 0 ≤ t) (htw : t ≤ w) :
    doubleStrip A w (point 0 t) = point 0 t := by
  rw [doubleStrip, glue2_eq_left (point_mem_box.mpr ⟨⟨le_rfl, by linarith⟩, ⟨ht0, htw⟩⟩)]
  exact doubleBody_left hA hw ht0 htw

private lemma doubleStrip_right {A w t : ℝ} (hA : 0 ≤ A) (hw : 0 < w) (ht0 : 0 ≤ t) (htw : t ≤ w) :
    doubleStrip A w (point (2 * A + 4 * w) t) = point 0 (2 * w + t) := by
  have hpt : point (2 * A + 4 * w) t = point (2 * w) t + shift (A + 2 * w + A) :=
    plane_ext (by simp [shift]; ring) (by simp [shift])
  rw [hpt, doubleStrip, glue2_apply_shift (L₂ := 2 * w) (w := w) _
    (point_mem_box.mpr ⟨⟨by linarith, le_rfl⟩, ⟨ht0, htw⟩⟩)]
  · exact turnLeft_right hw ht0 htw
  · intro s hs0 hsw
    rw [doubleBody_right hA hw hs0 hsw, turnLeft_left hsw]

private lemma doubleStrip_covers {A w x y : ℝ} (hA : 0 ≤ A) (hw : 0 < w)
    (hx0 : 0 ≤ x) (hxA : x ≤ A) (hy0 : 0 ≤ y) (hy2 : y ≤ 2 * w) :
    ∃ p ∈ box (2 * A + 4 * w) w, doubleStrip A w p = point x y := by
  obtain ⟨p, hp, hpeq⟩ := doubleBody_covers hA hw hx0 hxA hy0 hy2
  refine ⟨p, ?_, ?_⟩
  · have h := box_mem.mp hp
    exact box_mem.mpr ⟨⟨h.1.1, by linarith⟩, h.2⟩
  · rw [doubleStrip, glue2_eq_left hp, hpeq]

private def openDoubleStrip (A w : ℝ) : Plane → Plane :=
  glue2 (doubleBody A w) (halfTurnLeftIn w) (A + 2 * w + A)

private lemma openDoubleStrip_len_eq (A w : ℝ) : A + 2 * w + A + w = 2 * A + 3 * w := by ring

private lemma openDoubleStrip_fold {A w : ℝ} (hA : 0 ≤ A) (hw : 0 < w) :
    AffineFold2D (box (2 * A + 3 * w) w) (openDoubleStrip A w) := by
  rw [← openDoubleStrip_len_eq A w]
  refine affineFold2D_glue (by linarith) hw.le (doubleBody_fold hA hw)
    (affineFold2D_halfTurnLeftIn w) ?_
  intro t ht0 htw
  rw [doubleBody_right hA hw ht0 htw, halfTurnLeftIn_left htw]

private lemma openDoubleStrip_left {A w t : ℝ} (hA : 0 ≤ A) (hw : 0 < w) (ht0 : 0 ≤ t) (htw : t ≤ w) :
    openDoubleStrip A w (point 0 t) = point 0 t := by
  rw [openDoubleStrip, glue2_eq_left (point_mem_box.mpr ⟨⟨le_rfl, by linarith⟩, ⟨ht0, htw⟩⟩)]
  exact doubleBody_left hA hw ht0 htw

private lemma openDoubleStrip_right {A w t : ℝ} (hA : 0 ≤ A) (hw : 0 < w) (ht0 : 0 ≤ t) (htw : t ≤ w) :
    openDoubleStrip A w (point (2 * A + 3 * w) t) = point (t - w) (2 * w) := by
  have hpt : point (2 * A + 3 * w) t = point w t + shift (A + 2 * w + A) :=
    plane_ext (by simp [shift]; ring) (by simp [shift])
  rw [hpt, openDoubleStrip, glue2_apply_shift (L₂ := w) (w := w) _
    (box_mem.mpr ⟨⟨hw.le, le_rfl⟩, ⟨ht0, htw⟩⟩)]
  · exact halfTurnLeftIn_right ht0
  · intro s hs0 hsw
    rw [doubleBody_right hA hw hs0 hsw, halfTurnLeftIn_left hsw]

private lemma openDoubleStrip_covers {A w x y : ℝ} (hA : 0 ≤ A) (hw : 0 < w)
    (hx0 : 0 ≤ x) (hxA : x ≤ A) (hy0 : 0 ≤ y) (hy2 : y ≤ 2 * w) :
    ∃ p ∈ box (2 * A + 3 * w) w, openDoubleStrip A w p = point x y := by
  obtain ⟨p, hp, hpeq⟩ := doubleBody_covers hA hw hx0 hxA hy0 hy2
  refine ⟨p, ?_, ?_⟩
  · have h := box_mem.mp hp
    exact box_mem.mpr ⟨⟨h.1.1, by linarith⟩, h.2⟩
  · rw [openDoubleStrip, glue2_eq_left hp, hpeq]

private def iterDouble (A w : ℝ) : ℕ → Plane → Plane
  | 0 => straightRight
  | k + 1 => glue2 (iterDouble A w k)
      (fun p => doubleStrip A w p + vshift (2 * (k : ℝ) * w))
      ((k : ℝ) * (2 * A + 4 * w))

private lemma iterDouble_props {A w : ℝ} (hA : 0 ≤ A) (hw : 0 < w) (k : ℕ) :
    AffineFold2D (box ((k : ℝ) * (2 * A + 4 * w)) w) (iterDouble A w k) ∧
    (∀ t, 0 ≤ t → t ≤ w → iterDouble A w k (point 0 t) = point 0 t) ∧
    (∀ t, 0 ≤ t → t ≤ w →
      iterDouble A w k (point ((k : ℝ) * (2 * A + 4 * w)) t) = point 0 (2 * (k : ℝ) * w + t)) ∧
    (0 < k → ∀ x y, 0 ≤ x → x ≤ A → 0 ≤ y → y ≤ 2 * (k : ℝ) * w →
      ∃ p ∈ box ((k : ℝ) * (2 * A + 4 * w)) w, iterDouble A w k p = point x y) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [iterDouble] using affineFold2D_straightRight 0 w
    · intro t _ _; rfl
    · intro t _ _; simp [iterDouble, straightRight]
    · intro hk; omega
  | succ k ih =>
    rcases ih with ⟨hfold, hleft, hright, hcov⟩
    have hL₁ : 0 ≤ (k : ℝ) * (2 * A + 4 * w) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hL₂ : 0 ≤ 2 * A + 4 * w := by linarith
    have hlen : ((k + 1 : ℕ) : ℝ) * (2 * A + 4 * w) =
        (k : ℝ) * (2 * A + 4 * w) + (2 * A + 4 * w) := by push_cast; ring
    have hseam : ∀ t, 0 ≤ t → t ≤ w →
        iterDouble A w k (point ((k : ℝ) * (2 * A + 4 * w)) t) =
          doubleStrip A w (point 0 t) + vshift (2 * (k : ℝ) * w) := by
      intro t ht0 htw
      rw [hright t ht0 htw, doubleStrip_left hA hw ht0 htw]
      exact plane_ext (by simp [vshift]) (by simp [vshift]; ring)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hlen]
      exact affineFold2D_glue hL₁ hL₂ hfold
        (affineFold2D_translate (doubleStrip_fold hA hw) (vshift (2 * (k : ℝ) * w))) hseam
    · intro t ht0 htw
      rw [iterDouble, glue2_eq_left (box_mem.mpr ⟨⟨le_rfl, hL₁⟩, ⟨ht0, htw⟩⟩)]
      exact hleft t ht0 htw
    · intro t ht0 htw
      have hpt : point (((k + 1 : ℕ) : ℝ) * (2 * A + 4 * w)) t =
          point (2 * A + 4 * w) t + shift ((k : ℝ) * (2 * A + 4 * w)) :=
        plane_ext (by simp [shift, hlen]; ring) (by simp [shift])
      rw [hpt, iterDouble, glue2_apply_shift (L₂ := 2 * A + 4 * w) (w := w) hseam
        (box_mem.mpr ⟨⟨hL₂, le_rfl⟩, ⟨ht0, htw⟩⟩)]
      rw [doubleStrip_right hA hw ht0 htw]
      exact plane_ext (by simp [vshift]) (by simp [vshift]; push_cast; ring)
    · intro _ x y hx0 hxA hy0 hyhi
      by_cases hlow : 0 < k ∧ y ≤ 2 * (k : ℝ) * w
      · obtain ⟨p, hp, hpeq⟩ := hcov hlow.1 x y hx0 hxA hy0 hlow.2
        refine ⟨p, ?_, ?_⟩
        · have h := box_mem.mp hp
          rw [hlen]
          exact box_mem.mpr ⟨⟨h.1.1, by linarith⟩, h.2⟩
        · rw [iterDouble, glue2_eq_left hp, hpeq]
      · have hyge : 2 * (k : ℝ) * w ≤ y := by
          by_cases hk : k = 0
          · subst hk; simpa using hy0
          · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
            have hnot : ¬ y ≤ 2 * (k : ℝ) * w := fun h => hlow ⟨hkpos, h⟩
            linarith
        have hyhi' : y - 2 * (k : ℝ) * w ≤ 2 * w := by
          push_cast at hyhi; linarith
        obtain ⟨q, hq, hqeq⟩ := doubleStrip_covers hA hw hx0 hxA (by linarith) hyhi'
        refine ⟨q + shift ((k : ℝ) * (2 * A + 4 * w)), ?_, ?_⟩
        · rw [hlen, shift_preimage_box hL₁ hL₂]
          right
          simpa using hq
        · rw [iterDouble, glue2_apply_shift (L₂ := 2 * A + 4 * w) (w := w) hseam hq, hqeq]
          exact plane_ext (by simp [vshift]) (by simp [vshift])

private def sheetExit (A w : ℝ) (m : ℕ) : Plane → Plane :=
  glue2 (iterDouble A w (m - 1))
    (fun p => openDoubleStrip A w p + vshift (2 * ((m - 1 : ℕ) : ℝ) * w))
    (((m - 1 : ℕ) : ℝ) * (2 * A + 4 * w))

private lemma sheetExit_props {A w : ℝ} (hA : 0 ≤ A) (hw : 0 < w) {m : ℕ} (hm : 1 ≤ m) :
    AffineFold2D (box ((m : ℝ) * (2 * A + 4 * w) - w) w) (sheetExit A w m) ∧
    (∀ t, 0 ≤ t → t ≤ w → sheetExit A w m (point 0 t) = point 0 t) ∧
    (∀ t, 0 ≤ t → t ≤ w →
      sheetExit A w m (point ((m : ℝ) * (2 * A + 4 * w) - w) t) =
        point (t - w) (2 * (m : ℝ) * w)) ∧
    (∀ x y, 0 ≤ x → x ≤ A → 0 ≤ y → y ≤ 2 * (m : ℝ) * w →
      ∃ p ∈ box ((m : ℝ) * (2 * A + 4 * w) - w) w, sheetExit A w m p = point x y) := by
  obtain ⟨hfold, hleft, hright, hcov⟩ := iterDouble_props hA hw (m - 1)
  have hmcast : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm]; simp
  have hL₁ : 0 ≤ ((m - 1 : ℕ) : ℝ) * (2 * A + 4 * w) := by
    have : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hL₂ : 0 ≤ 2 * A + 3 * w := by linarith
  have hlen : (m : ℝ) * (2 * A + 4 * w) - w =
      ((m - 1 : ℕ) : ℝ) * (2 * A + 4 * w) + (2 * A + 3 * w) := by
    rw [hmcast]; ring
  have hseam : ∀ t, 0 ≤ t → t ≤ w →
      iterDouble A w (m - 1) (point (((m - 1 : ℕ) : ℝ) * (2 * A + 4 * w)) t) =
        openDoubleStrip A w (point 0 t) + vshift (2 * ((m - 1 : ℕ) : ℝ) * w) := by
    intro t ht0 htw
    rw [hright t ht0 htw, openDoubleStrip_left hA hw ht0 htw]
    exact plane_ext (by simp [vshift]) (by simp [vshift]; ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlen]
    exact affineFold2D_glue hL₁ hL₂ hfold
      (affineFold2D_translate (openDoubleStrip_fold hA hw) (vshift (2 * ((m - 1 : ℕ) : ℝ) * w)))
      hseam
  · intro t ht0 htw
    rw [sheetExit, glue2_eq_left (box_mem.mpr ⟨⟨le_rfl, hL₁⟩, ⟨ht0, htw⟩⟩)]
    exact hleft t ht0 htw
  · intro t ht0 htw
    have hpt : point ((m : ℝ) * (2 * A + 4 * w) - w) t =
        point (2 * A + 3 * w) t + shift (((m - 1 : ℕ) : ℝ) * (2 * A + 4 * w)) :=
      plane_ext (by simp [shift, hlen]; ring) (by simp [shift])
    rw [hpt, sheetExit, glue2_apply_shift (L₂ := 2 * A + 3 * w) (w := w) hseam
      (box_mem.mpr ⟨⟨hL₂, le_rfl⟩, ⟨ht0, htw⟩⟩)]
    rw [openDoubleStrip_right hA hw ht0 htw]
    exact plane_ext (by simp [vshift]) (by simp [vshift, hmcast]; ring)
  · intro x y hx0 hxA hy0 hyhi
    by_cases hlow : 0 < m - 1 ∧ y ≤ 2 * ((m - 1 : ℕ) : ℝ) * w
    · obtain ⟨p, hp, hpeq⟩ := hcov hlow.1 x y hx0 hxA hy0 hlow.2
      refine ⟨p, ?_, ?_⟩
      · have h := box_mem.mp hp
        rw [hlen]
        exact box_mem.mpr ⟨⟨h.1.1, by linarith⟩, h.2⟩
      · rw [sheetExit, glue2_eq_left hp, hpeq]
    · have hyge : 2 * ((m - 1 : ℕ) : ℝ) * w ≤ y := by
        by_cases hm1 : m - 1 = 0
        · rw [hm1]; simpa using hy0
        · have hkpos : 0 < m - 1 := Nat.pos_of_ne_zero hm1
          have hnot : ¬ y ≤ 2 * ((m - 1 : ℕ) : ℝ) * w := fun h => hlow ⟨hkpos, h⟩
          linarith
      have hyhi' : y - 2 * ((m - 1 : ℕ) : ℝ) * w ≤ 2 * w := by
        rw [hmcast]; linarith
      obtain ⟨q, hq, hqeq⟩ := openDoubleStrip_covers hA hw hx0 hxA (by linarith) hyhi'
      refine ⟨q + shift (((m - 1 : ℕ) : ℝ) * (2 * A + 4 * w)), ?_, ?_⟩
      · rw [hlen, shift_preimage_box hL₁ hL₂]
        right
        simpa using hq
      · rw [sheetExit, glue2_apply_shift (L₂ := 2 * A + 3 * w) (w := w) hseam hq, hqeq]
        exact plane_ext (by simp [vshift]) (by simp [vshift])

/-! ## Lifting 2D affine folds to 3D cube-surface folds and gluing -/

private def E_bot (p : Plane) : Space := triple (p 0) (-p 1) 0
private def E_top (p : Plane) : Space := triple (p 0) (p 1 - 1) 1

private lemma E_bot_isometry : Isometry E_bot := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [E_bot, E_bot, dist3, dist2]
  congr 1; ring

private lemma E_top_isometry : Isometry E_top := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [E_top, E_top, dist3, dist2]
  congr 1; ring

private lemma fold_of_isometry_comp {S : Set Plane} {f : Plane → Plane} {E : Plane → Space}
    (hf : AffineFold2D S f) (hE : Isometry E) : Fold S (fun p => E (f p)) := by
  obtain ⟨hcont, P, hP, hpan⟩ := hf
  refine ⟨hE.continuous.comp_continuousOn hcont, P, hP, ?_⟩
  intro C hC
  obtain ⟨hCl, hCv, T, hEq, hIso⟩ := hpan C hC
  refine ⟨hCl, hCv, ?_⟩
  intro x hx y hy
  rw [hE.dist_eq, hEq hx, hEq hy, hIso.dist_eq]

private def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma clamp_zero {t : ℝ} (h : t ≤ 0) : clamp t = 0 :=
  max_eq_left (min_le_of_right_le h)

private lemma clamp_one {t : ℝ} (h : 1 ≤ t) : clamp t = 1 := by
  simp [clamp, min_eq_left h]

private lemma clamp_id {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : clamp t = t := by
  simp [clamp, min_eq_right h1, max_eq_right h0]

private def wrapLat (p : Plane) : Space :=
  triple (min (p 0) 1 - clamp (p 0 - 2)) (clamp (p 0 - 1) - max 0 (p 0 - 3)) (p 1)

private lemma continuous_wrapLat : Continuous wrapLat := by
  unfold wrapLat clamp
  refine continuous_triple ?_ ?_ (continuous_coord 1)
  · exact ((continuous_coord 0).min continuous_const).sub
      (continuous_const.max (continuous_const.min ((continuous_coord 0).sub continuous_const)))
  · exact (continuous_const.max (continuous_const.min ((continuous_coord 0).sub continuous_const))).sub
      (continuous_const.max ((continuous_coord 0).sub continuous_const))

private lemma wrapLat_band0 {p : Plane} (h : p 0 ≤ 1) :
    wrapLat p = triple (p 0) 0 (p 1) := by
  unfold wrapLat
  rw [min_eq_left h, clamp_zero (by linarith), clamp_zero (by linarith),
    max_eq_left (by linarith : p 0 - 3 ≤ 0)]
  exact space_ext (by simp) (by simp) rfl

private lemma wrapLat_band1 {p : Plane} (h1 : 1 ≤ p 0) (h2 : p 0 ≤ 2) :
    wrapLat p = triple 1 (p 0 - 1) (p 1) := by
  unfold wrapLat
  rw [min_eq_right h1, clamp_zero (by linarith), clamp_id (by linarith) (by linarith),
    max_eq_left (by linarith : p 0 - 3 ≤ 0)]
  exact space_ext (by simp) (by simp) rfl

private lemma wrapLat_band2 {p : Plane} (h1 : 2 ≤ p 0) (h2 : p 0 ≤ 3) :
    wrapLat p = triple (3 - p 0) 1 (p 1) := by
  unfold wrapLat
  rw [min_eq_right (by linarith : 1 ≤ p 0), clamp_id (by linarith) (by linarith),
    clamp_one (by linarith), max_eq_left (by linarith : p 0 - 3 ≤ 0)]
  exact space_ext (by simp; ring) (by simp) rfl

private lemma wrapLat_band3 {p : Plane} (h : 3 ≤ p 0) :
    wrapLat p = triple 0 (4 - p 0) (p 1) := by
  unfold wrapLat
  rw [min_eq_right (by linarith : 1 ≤ p 0), clamp_one (by linarith),
    clamp_one (by linarith), max_eq_right (by linarith : 0 ≤ p 0 - 3)]
  exact space_ext (by simp) (by simp; ring) rfl

private def band : Fin 4 → Set Plane
  | 0 => {p | 1 * p 0 + 0 * p 1 ≤ 1}
  | 1 => {p | (-1) * p 0 + 0 * p 1 ≤ -1} ∩ {p | 1 * p 0 + 0 * p 1 ≤ 2}
  | 2 => {p | (-1) * p 0 + 0 * p 1 ≤ -2} ∩ {p | 1 * p 0 + 0 * p 1 ≤ 3}
  | 3 => {p | (-1) * p 0 + 0 * p 1 ≤ -3}

private lemma band_closed (r : Fin 4) : IsClosed (band r) := by
  fin_cases r
  · exact linear_halfspace_closed _ _ _
  · exact (linear_halfspace_closed _ _ _).inter (linear_halfspace_closed _ _ _)
  · exact (linear_halfspace_closed _ _ _).inter (linear_halfspace_closed _ _ _)
  · exact linear_halfspace_closed _ _ _

private lemma band_convex (r : Fin 4) : Convex ℝ (band r) := by
  fin_cases r
  · exact linear_halfspace_convex _ _ _
  · exact (linear_halfspace_convex _ _ _).inter (linear_halfspace_convex _ _ _)
  · exact (linear_halfspace_convex _ _ _).inter (linear_halfspace_convex _ _ _)
  · exact linear_halfspace_convex _ _ _

private lemma band_cover (p : Plane) : ∃ r : Fin 4, p ∈ band r := by
  by_cases h1 : p 0 ≤ 1
  · exact ⟨0, by simp only [band, Set.mem_setOf_eq]; linarith⟩
  · by_cases h2 : p 0 ≤ 2
    · exact ⟨1, by simp only [band, Set.mem_inter_iff, Set.mem_setOf_eq]; exact ⟨by linarith, by linarith⟩⟩
    · by_cases h3 : p 0 ≤ 3
      · exact ⟨2, by simp only [band, Set.mem_inter_iff, Set.mem_setOf_eq]; exact ⟨by linarith, by linarith⟩⟩
      · exact ⟨3, by simp only [band, Set.mem_setOf_eq]; linarith⟩

private lemma wrapLat_dist_band (r : Fin 4) {x y : Plane} (hx : x ∈ band r) (hy : y ∈ band r) :
    dist (wrapLat x) (wrapLat y) = dist x y := by
  fin_cases r
  · have hx' : x 0 ≤ 1 := by simp only [band, Set.mem_setOf_eq] at hx; linarith
    have hy' : y 0 ≤ 1 := by simp only [band, Set.mem_setOf_eq] at hy; linarith
    rw [wrapLat_band0 hx', wrapLat_band0 hy', dist3, dist2]; congr 1; ring
  · have hx1 : 1 ≤ x 0 := by simp only [band, Set.mem_inter_iff, Set.mem_setOf_eq] at hx; linarith [hx.1]
    have hx2 : x 0 ≤ 2 := by simp only [band, Set.mem_inter_iff, Set.mem_setOf_eq] at hx; linarith [hx.2]
    have hy1 : 1 ≤ y 0 := by simp only [band, Set.mem_inter_iff, Set.mem_setOf_eq] at hy; linarith [hy.1]
    have hy2 : y 0 ≤ 2 := by simp only [band, Set.mem_inter_iff, Set.mem_setOf_eq] at hy; linarith [hy.2]
    rw [wrapLat_band1 hx1 hx2, wrapLat_band1 hy1 hy2, dist3, dist2]; congr 1; ring
  · have hx1 : 2 ≤ x 0 := by simp only [band, Set.mem_inter_iff, Set.mem_setOf_eq] at hx; linarith [hx.1]
    have hx2 : x 0 ≤ 3 := by simp only [band, Set.mem_inter_iff, Set.mem_setOf_eq] at hx; linarith [hx.2]
    have hy1 : 2 ≤ y 0 := by simp only [band, Set.mem_inter_iff, Set.mem_setOf_eq] at hy; linarith [hy.1]
    have hy2 : y 0 ≤ 3 := by simp only [band, Set.mem_inter_iff, Set.mem_setOf_eq] at hy; linarith [hy.2]
    rw [wrapLat_band2 hx1 hx2, wrapLat_band2 hy1 hy2, dist3, dist2]; congr 1; ring
  · have hx' : 3 ≤ x 0 := by simp only [band, Set.mem_setOf_eq] at hx; linarith
    have hy' : 3 ≤ y 0 := by simp only [band, Set.mem_setOf_eq] at hy; linarith
    rw [wrapLat_band3 hx', wrapLat_band3 hy', dist3, dist2]; congr 1; ring

private lemma fold_of_wrapLat_comp {S : Set Plane} {f : Plane → Plane}
    (hf : AffineFold2D S f) : Fold S (fun p => wrapLat (f p)) := by
  classical
  obtain ⟨hcont, P, hP, hpan⟩ := hf
  refine ⟨continuous_wrapLat.comp_continuousOn hcont, ?_⟩
  let pieces : Finset (Set Plane) :=
    P.biUnion fun C => (Finset.univ : Finset (Fin 4)).image fun r => C ∩ f ⁻¹' band r
  refine ⟨pieces, ?_, ?_⟩
  · ext x
    simp only [pieces, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · intro hx
      rw [hP] at hx
      obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hm, hxC⟩ := Set.mem_iUnion.mp hC
      obtain ⟨r, hr⟩ := band_cover (f x)
      exact ⟨C ∩ f ⁻¹' band r, ⟨C, hm, r, rfl⟩, hxC, hr⟩
    · rintro ⟨_, ⟨C, hm, r, rfl⟩, hxC, _⟩
      rw [hP]
      exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hm, hxC⟩⟩
  · intro D hD
    simp only [pieces, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hD
    obtain ⟨C, hC, r, rfl⟩ := hD
    obtain ⟨hCl, hCv, T, hEq, hIso⟩ := hpan C hC
    have hEqSet : C ∩ f ⁻¹' band r = C ∩ T ⁻¹' band r := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hxC, hfx⟩; exact ⟨hxC, by rwa [← hEq hxC]⟩
      · rintro ⟨hxC, hTx⟩; exact ⟨hxC, by rwa [hEq hxC]⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hEqSet]
      exact hCl.inter ((band_closed r).preimage hIso.continuous)
    · rw [hEqSet]
      exact hCv.inter ((band_convex r).affine_preimage T)
    · intro x hx y hy
      rw [wrapLat_dist_band r hx.2 hy.2, hEq hx.1, hEq hy.1, hIso.dist_eq]

private def glue3 (G₁ G₂ : Plane → Space) (L₁ : ℝ) (p : Plane) : Space :=
  if p 0 ≤ L₁ then G₁ p else G₂ (p - shift L₁)

private lemma glue3_eq_left {G₁ G₂ : Plane → Space} {L₁ w : ℝ} {p : Plane}
    (hp : p ∈ box L₁ w) : glue3 G₁ G₂ L₁ p = G₁ p := by
  simp [glue3, (box_mem.mp hp).1.2]

private lemma glue3_eq_right {G₁ G₂ : Plane → Space} {L₁ L₂ w : ℝ}
    (hseam : ∀ t, 0 ≤ t → t ≤ w → G₁ (point L₁ t) = G₂ (point 0 t))
    {p : Plane} (hp : p - shift L₁ ∈ box L₂ w) :
    glue3 G₁ G₂ L₁ p = G₂ (p - shift L₁) := by
  have hmem := box_mem.mp hp
  have hp0 : L₁ ≤ p 0 := by
    have : 0 ≤ p 0 - L₁ := hmem.1.1
    linarith
  have hp1 : 0 ≤ p 1 ∧ p 1 ≤ w := by simpa [shift] using hmem.2
  unfold glue3
  split_ifs with h
  · have heq : p 0 = L₁ := le_antisymm h hp0
    have hp_eq : p = point L₁ (p 1) := plane_ext heq rfl
    have hsub_eq : p - shift L₁ = point 0 (p 1) :=
      plane_ext (by change p 0 - L₁ = 0; linarith) (by change p 1 - 0 = p 1; ring)
    rw [hsub_eq, hp_eq]
    exact hseam (p 1) hp1.1 hp1.2
  · rfl

private lemma glue3_apply_shift {G₁ G₂ : Plane → Space} {L₁ L₂ w : ℝ}
    (hseam : ∀ t, 0 ≤ t → t ≤ w → G₁ (point L₁ t) = G₂ (point 0 t))
    {p : Plane} (hp : p ∈ box L₂ w) :
    glue3 G₁ G₂ L₁ (p + shift L₁) = G₂ p := by
  have h := glue3_eq_right (G₁ := G₁) (G₂ := G₂) (L₁ := L₁) (L₂ := L₂) (w := w) hseam
    (p := p + shift L₁) (by simpa using hp)
  simpa using h

private lemma fold_glue {L₁ L₂ w : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    {G₁ G₂ : Plane → Space}
    (hG₁ : Fold (box L₁ w) G₁) (hG₂ : Fold (box L₂ w) G₂)
    (hseam : ∀ t, 0 ≤ t → t ≤ w → G₁ (point L₁ t) = G₂ (point 0 t)) :
    Fold (box (L₁ + L₂) w) (glue3 G₁ G₂ L₁) := by
  classical
  obtain ⟨hc₁, P₁, hP₁, hpan₁⟩ := hG₁
  obtain ⟨hc₂, P₂, hP₂, hpan₂⟩ := hG₂
  have hsub_cont : Continuous (fun p : Plane => p - shift L₁) := continuous_id.sub continuous_const
  let B₂ : Set Plane := (fun p => p - shift L₁) ⁻¹' box L₂ w
  have hB₂_cl : IsClosed B₂ := (box_closed L₂ w).preimage hsub_cont
  have hcont : ContinuousOn (glue3 G₁ G₂ L₁) (box (L₁ + L₂) w) := by
    rw [shift_preimage_box hL₁ hL₂]
    refine continuousOn_union_closed (box_closed L₁ w) hB₂_cl ?_ ?_
    · exact hc₁.congr fun p hp => glue3_eq_left hp
    · exact (hc₂.comp hsub_cont.continuousOn (fun _ hp => hp)).congr
        fun p hp => glue3_eq_right hseam hp
  let shC (C : Set Plane) : Set Plane := (fun p => p - shift L₁) ⁻¹' C
  refine ⟨hcont, P₁ ∪ P₂.image shC, ?_, ?_⟩
  · rw [shift_preimage_box hL₁ hL₂]
    ext x
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_iUnion, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hx1 | hx2)
      · rw [hP₁] at hx1
        obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hx1
        obtain ⟨hm, hxC⟩ := Set.mem_iUnion.mp hC
        exact ⟨C, Or.inl hm, hxC⟩
      · rw [hP₂] at hx2
        obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hx2
        obtain ⟨hm, hxC⟩ := Set.mem_iUnion.mp hC
        exact ⟨shC C, Or.inr ⟨C, hm, rfl⟩, hxC⟩
    · rintro ⟨C, (hC1 | ⟨D, hD, rfl⟩), hxC⟩
      · left; rw [hP₁]; exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hC1, hxC⟩⟩
      · right; rw [hP₂]; exact Set.mem_iUnion.mpr ⟨D, Set.mem_iUnion.mpr ⟨hD, hxC⟩⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with hC1 | hC2
    · obtain ⟨hCl, hCv, hIso⟩ := hpan₁ C hC1
      refine ⟨hCl, hCv, ?_⟩
      intro x hx y hy
      have hxB : x ∈ box L₁ w := by rw [hP₁]; exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hC1, hx⟩⟩
      have hyB : y ∈ box L₁ w := by rw [hP₁]; exact Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hC1, hy⟩⟩
      rw [glue3_eq_left hxB, glue3_eq_left hyB]
      exact hIso x hx y hy
    · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hC2
      obtain ⟨hCl, hCv, hIso⟩ := hpan₂ D hD
      let S_aff : Plane →ᵃ[ℝ] Plane := mkAff 1 0 (-L₁) 0 1 0
      have hS_eq : ∀ p : Plane, S_aff p = p - shift L₁ := fun p =>
        plane_ext (by simp [S_aff, mkAff_apply, shift]; ring) (by simp [S_aff, mkAff_apply, shift])
      refine ⟨hCl.preimage hsub_cont, ?_, ?_⟩
      · have : shC D = S_aff ⁻¹' D := by ext p; simp [shC, hS_eq]
        rw [this]
        exact hCv.affine_preimage S_aff
      · intro x hx y hy
        have hxB : x - shift L₁ ∈ box L₂ w := by
          rw [hP₂]; exact Set.mem_iUnion.mpr ⟨D, Set.mem_iUnion.mpr ⟨hD, hx⟩⟩
        have hyB : y - shift L₁ ∈ box L₂ w := by
          rw [hP₂]; exact Set.mem_iUnion.mpr ⟨D, Set.mem_iUnion.mpr ⟨hD, hy⟩⟩
        rw [glue3_eq_right hseam hxB, glue3_eq_right hseam hyB]
        exact (hIso _ hx _ hy).trans (dist_sub_right ..)

/-! ## Full three-section ribbon covering the unit cube surface -/

private lemma full_ribbon_cover (m : ℕ) (hm : 1 ≤ m) :
    let w : ℝ := 1 / (2 * (m : ℝ))
    let L : ℝ := 12 * (m : ℝ) + 6
    ∃ G : Plane → Space, Fold (box L w) G ∧ ∀ y ∈ surface, ∃ x ∈ box L w, G x = y := by
  intro w L
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hw : 0 < w := by dsimp [w]; positivity
  have h2mw : 2 * (m : ℝ) * w = 1 := by
    dsimp [w]
    field_simp
  -- Section 1: Bottom face z = 0, length L₁ = 2*m + 2 - w
  let L₁ : ℝ := (m : ℝ) * (2 * 1 + 4 * w) - w
  have hL₁_eq : L₁ = 2 * (m : ℝ) + 2 - w := by dsimp [L₁]; linarith
  have hL₁_nonneg : 0 ≤ L₁ := by
    have hwle : w ≤ 1 / 2 := by
      dsimp [w]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  let f₁ : Plane → Plane := fun p => sheetExit 1 w m p + vshift (-1)
  obtain ⟨hf₁_fold, _, hf₁_right, hf₁_cov⟩ := sheetExit_props (A := 1) (by norm_num) hw hm
  let G₁ : Plane → Space := fun p => E_bot (f₁ p)
  have hG₁_fold : Fold (box L₁ w) G₁ :=
    fold_of_isometry_comp (affineFold2D_translate hf₁_fold (vshift (-1))) E_bot_isometry
  have hG₁_right : ∀ t, 0 ≤ t → t ≤ w → G₁ (point L₁ t) = triple (t - w) 0 0 := by
    intro t ht0 htw
    dsimp [G₁, f₁]
    rw [hf₁_right t ht0 htw, h2mw]
    unfold E_bot
    exact space_ext (by simp [vshift]) (by simp [vshift]) rfl
  -- Section 2: Four lateral faces, length L₂ = w + (m*(8+4w) - w) = 8*m + 2
  let L₂a : ℝ := w
  let L₂b : ℝ := (m : ℝ) * (2 * 4 + 4 * w) - w
  let L₂ : ℝ := L₂a + L₂b
  have hL₂_eq : L₂ = 8 * (m : ℝ) + 2 := by dsimp [L₂, L₂a, L₂b]; linarith
  have hL₂b_nonneg : 0 ≤ L₂b := by
    have hwle : w ≤ 1 / 2 := by
      dsimp [w]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    dsimp [L₂b]; linarith
  obtain ⟨hf₂b_fold, hf₂b_left, hf₂b_right, hf₂b_cov⟩ := sheetExit_props (A := 4) (by norm_num) hw hm
  have hseam₂ : ∀ t, 0 ≤ t → t ≤ w →
      halfTurnLeftOut w (point w t) = sheetExit 4 w m (point 0 t) := by
    intro t ht0 htw
    rw [halfTurnLeftOut_right htw, hf₂b_left t ht0 htw]
  let f₂ : Plane → Plane := glue2 (halfTurnLeftOut w) (sheetExit 4 w m) L₂a
  have hf₂_fold : AffineFold2D (box L₂ w) f₂ :=
    affineFold2D_glue hw.le hL₂b_nonneg (affineFold2D_halfTurnLeftOut w) hf₂b_fold hseam₂
  let G₂ : Plane → Space := fun p => wrapLat (f₂ p)
  have hG₂_fold : Fold (box L₂ w) G₂ := fold_of_wrapLat_comp hf₂_fold
  have hG₂_left : ∀ t, 0 ≤ t → t ≤ w → G₂ (point 0 t) = triple (t - w) 0 0 := by
    intro t ht0 htw
    dsimp [G₂, f₂]
    rw [glue2_eq_left (box_mem.mpr ⟨⟨le_rfl, hw.le⟩, ⟨ht0, htw⟩⟩), halfTurnLeftOut_left ht0]
    exact wrapLat_band0 (by simp; linarith)
  have hG₂_right : ∀ t, 0 ≤ t → t ≤ w → G₂ (point L₂ t) = triple (t - w) 0 1 := by
    intro t ht0 htw
    have hpt : point L₂ t = point L₂b t + shift L₂a :=
      plane_ext (by simp [shift, L₂]; ring) (by simp [shift])
    dsimp [G₂, f₂]
    rw [hpt, glue2_apply_shift (L₂ := L₂b) (w := w) hseam₂
      (box_mem.mpr ⟨⟨hL₂b_nonneg, le_rfl⟩, ⟨ht0, htw⟩⟩)]
    rw [hf₂b_right t ht0 htw, h2mw]
    exact wrapLat_band0 (by simp; linarith)
  -- Section 3: Top face z = 1, length L₃ = w + m*(2+4w) = 2*m + 2 + w
  let L₃a : ℝ := w
  let L₃b : ℝ := (m : ℝ) * (2 * 1 + 4 * w)
  let L₃ : ℝ := L₃a + L₃b
  have hL₃_eq : L₃ = 2 * (m : ℝ) + 2 + w := by dsimp [L₃, L₃a, L₃b]; linarith
  have hL₃b_nonneg : 0 ≤ L₃b := by dsimp [L₃b]; positivity
  obtain ⟨hf₃b_fold, hf₃b_left, _, hf₃b_cov⟩ := iterDouble_props (A := 1) (by norm_num) hw m
  have hseam₃ : ∀ t, 0 ≤ t → t ≤ w →
      halfTurnLeftOut w (point w t) = iterDouble 1 w m (point 0 t) := by
    intro t ht0 htw
    rw [halfTurnLeftOut_right htw, hf₃b_left t ht0 htw]
  let f₃ : Plane → Plane := fun p =>
    glue2 (halfTurnLeftOut w) (iterDouble 1 w m) L₃a p + vshift 1
  have hf₃_fold : AffineFold2D (box L₃ w) f₃ :=
    affineFold2D_translate
      (affineFold2D_glue hw.le hL₃b_nonneg (affineFold2D_halfTurnLeftOut w) hf₃b_fold hseam₃)
      (vshift 1)
  let G₃ : Plane → Space := fun p => E_top (f₃ p)
  have hG₃_fold : Fold (box L₃ w) G₃ := fold_of_isometry_comp hf₃_fold E_top_isometry
  have hG₃_left : ∀ t, 0 ≤ t → t ≤ w → G₃ (point 0 t) = triple (t - w) 0 1 := by
    intro t ht0 htw
    dsimp [G₃, f₃]
    rw [glue2_eq_left (box_mem.mpr ⟨⟨le_rfl, hw.le⟩, ⟨ht0, htw⟩⟩), halfTurnLeftOut_left ht0]
    unfold E_top
    exact space_ext (by simp [vshift]) (by simp [vshift]) rfl
  -- Glue G₁ and G₂, then glue with G₃
  have hG₁₂_seam : ∀ t, 0 ≤ t → t ≤ w → G₁ (point L₁ t) = G₂ (point 0 t) := fun t ht0 htw => by
    rw [hG₁_right t ht0 htw, hG₂_left t ht0 htw]
  let G₁₂ : Plane → Space := glue3 G₁ G₂ L₁
  have hL₂_nonneg : 0 ≤ L₂ := by linarith
  have hL₃_nonneg : 0 ≤ L₃ := by linarith
  have hG₁₂_fold : Fold (box (L₁ + L₂) w) G₁₂ :=
    fold_glue hL₁_nonneg hL₂_nonneg hG₁_fold hG₂_fold hG₁₂_seam
  have hG₁₂₃_seam : ∀ t, 0 ≤ t → t ≤ w → G₁₂ (point (L₁ + L₂) t) = G₃ (point 0 t) := by
    intro t ht0 htw
    have hpt : point (L₁ + L₂) t = point L₂ t + shift L₁ :=
      plane_ext (by simp [shift]; ring) (by simp [shift])
    dsimp only [G₁₂]
    rw [hpt, glue3_apply_shift (L₂ := L₂) (w := w) hG₁₂_seam
      (box_mem.mpr ⟨⟨hL₂_nonneg, le_rfl⟩, ⟨ht0, htw⟩⟩)]
    rw [hG₂_right t ht0 htw, hG₃_left t ht0 htw]
  let G : Plane → Space := glue3 G₁₂ G₃ (L₁ + L₂)
  have hLtot : L₁ + L₂ + L₃ = L := by dsimp [L]; linarith
  have hG_fold : Fold (box L w) G := by
    rw [← hLtot]
    exact fold_glue (by linarith) hL₃_nonneg hG₁₂_fold hG₃_fold hG₁₂₃_seam
  refine ⟨G, hG_fold, ?_⟩
  -- Coverage of all 6 faces of the unit cube surface
  intro y hy
  obtain ⟨hbnd, j, hj⟩ := hy
  have hy0 : 0 ≤ y 0 ∧ y 0 ≤ 1 := hbnd 0
  have hy1 : 0 ≤ y 1 ∧ y 1 ≤ 1 := hbnd 1
  have hy2 : 0 ≤ y 2 ∧ y 2 ≤ 1 := hbnd 2
  have cover_from_G₁ : ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      E_bot (point u (-v)) = y → ∃ x ∈ box L w, G x = y := by
    intro u v hu0 hu1 hv0 hv1 heq
    obtain ⟨p, hp, hpeq⟩ := hf₁_cov u (1 - v) hu0 hu1 (by linarith) (by linarith)
    refine ⟨p, ?_, ?_⟩
    · have h := box_mem.mp hp
      exact box_mem.mpr ⟨⟨h.1.1, by linarith⟩, h.2⟩
    · have hp12 : p ∈ box (L₁ + L₂) w := by
        have h := box_mem.mp hp
        exact box_mem.mpr ⟨⟨h.1.1, by linarith⟩, h.2⟩
      dsimp only [G]
      rw [glue3_eq_left hp12]
      dsimp only [G₁₂]
      rw [glue3_eq_left hp]
      dsimp [G₁, f₁]
      rw [hpeq]
      have hpt : point u (1 - v) + vshift (-1) = point u (-v) :=
        plane_ext (by simp [vshift]) (by simp [vshift]; ring)
      rw [hpt]
      exact heq
  have cover_from_G₂ : ∀ u v, 0 ≤ u → u ≤ 4 → 0 ≤ v → v ≤ 1 →
      wrapLat (point u v) = y → ∃ x ∈ box L w, G x = y := by
    intro u v hu0 hu4 hv0 hv1 heq
    obtain ⟨p, hp, hpeq⟩ := hf₂b_cov u v hu0 hu4 hv0 (by linarith)
    let q := p + shift L₂a
    have hq : q ∈ box L₂ w := by
      rw [show L₂ = L₂a + L₂b from rfl, shift_preimage_box hw.le hL₂b_nonneg]
      right; simpa [q, L₂a] using hp
    have hq12 : q + shift L₁ ∈ box (L₁ + L₂) w := by
      rw [shift_preimage_box hL₁_nonneg hL₂_nonneg]
      right; simpa using hq
    refine ⟨q + shift L₁, ?_, ?_⟩
    · have h := box_mem.mp hq12
      exact box_mem.mpr ⟨⟨h.1.1, by linarith⟩, h.2⟩
    · dsimp only [G]
      rw [glue3_eq_left hq12]
      dsimp only [G₁₂]
      rw [glue3_apply_shift (L₂ := L₂) (w := w) hG₁₂_seam hq]
      dsimp [G₂, f₂]
      rw [show q = p + shift L₂a from rfl, glue2_apply_shift (L₂ := L₂b) (w := w) hseam₂ hp, hpeq]
      exact heq
  have cover_from_G₃ : ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      E_top (point u (1 + v)) = y → ∃ x ∈ box L w, G x = y := by
    intro u v hu0 hu1 hv0 hv1 heq
    have hmpos : 0 < m := by omega
    obtain ⟨p, hp, hpeq⟩ := hf₃b_cov hmpos u v hu0 hu1 hv0 (by linarith)
    let q := p + shift L₃a
    have hq : q ∈ box L₃ w := by
      rw [show L₃ = L₃a + L₃b from rfl, shift_preimage_box hw.le hL₃b_nonneg]
      right; simpa [q, L₃a, L₃b] using hp
    refine ⟨q + shift (L₁ + L₂), ?_, ?_⟩
    · rw [← hLtot, shift_preimage_box (by linarith) hL₃_nonneg]
      right; simpa using hq
    · dsimp only [G]
      rw [glue3_apply_shift (L₂ := L₃) (w := w) hG₁₂₃_seam hq]
      dsimp [G₃, f₃]
      rw [show q = p + shift L₃a from rfl, glue2_apply_shift (L₂ := L₃b) (w := w) hseam₃ hp, hpeq]
      have hpt : point u v + vshift 1 = point u (1 + v) :=
        plane_ext (by simp [vshift]) (by simp [vshift]; ring)
      rw [hpt]
      exact heq
  fin_cases j
  · rcases hj with hj0 | hj1
    · exact cover_from_G₂ (4 - y 1) (y 2) (by linarith) (by linarith) hy2.1 hy2.2 (by
        rw [wrapLat_band3 (by simp; linarith)]
        exact space_ext (by simpa using hj0.symm) (by simp) rfl)
    · exact cover_from_G₂ (1 + y 1) (y 2) (by linarith) (by linarith) hy2.1 hy2.2 (by
        rw [wrapLat_band1 (by simp; linarith) (by simp; linarith)]
        exact space_ext (by simpa using hj1.symm) (by simp) rfl)
  · rcases hj with hj0 | hj1
    · exact cover_from_G₂ (y 0) (y 2) hy0.1 (by linarith) hy2.1 hy2.2 (by
        rw [wrapLat_band0 (by simp; linarith)]
        exact space_ext rfl (by simpa using hj0.symm) rfl)
    · exact cover_from_G₂ (3 - y 0) (y 2) (by linarith) (by linarith) hy2.1 hy2.2 (by
        rw [wrapLat_band2 (by simp; linarith) (by simp; linarith)]
        exact space_ext (by simp) (by simpa using hj1.symm) rfl)
  · rcases hj with hj0 | hj1
    · exact cover_from_G₁ (y 0) (y 1) hy0.1 hy0.2 hy1.1 hy1.2 (by
        unfold E_bot
        exact space_ext rfl (by simp) (by simpa using hj0.symm))
    · exact cover_from_G₃ (y 0) (y 1) hy0.1 hy0.2 hy1.1 hy1.2 (by
        unfold E_top
        exact space_ext rfl (by simp) (by simpa using hj1.symm))

private theorem thin_ribbon_h2 : OMA.R_mo_494950_R1.H2 := by
  intro n hn ε hε
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (3 / ((n : ℝ) * ε))
  let m : ℕ := max 1 m₀
  have hm1 : 1 ≤ m := le_max_left 1 m₀
  have hm_gt : 3 / ((n : ℝ) * ε) < (m : ℝ) :=
    lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_right 1 m₀)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
  let w : ℝ := 1 / (2 * (m : ℝ))
  let L : ℝ := 12 * (m : ℝ) + 6
  have hw : 0 < w := by dsimp [w]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨G, hfold, hcov⟩ := full_ribbon_cover m hm1
  refine ⟨(L / (n : ℝ)) * w, feasible_of_ribbon hn hL hw G hfold hcov, ?_⟩
  have harea : (L / (n : ℝ)) * w = 6 / (n : ℝ) + 3 / ((n : ℝ) * (m : ℝ)) := by
    dsimp [L, w]
    field_simp
    ring
  rw [harea]
  have hlt : 3 / ((n : ℝ) * (m : ℝ)) < ε := by
    rw [div_lt_iff₀ (mul_pos hnR hmR)]
    have hmul := (div_lt_iff₀ (mul_pos hnR hε)).mp hm_gt
    linarith
  linarith

end

end RibbonCover

theorem OMA.solution : OMA.R_mo_494950_R1.H2 :=
  RibbonCover.thin_ribbon_h2

