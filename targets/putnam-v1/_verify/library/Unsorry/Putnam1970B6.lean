import Mathlib

open Metric Set EuclideanGeometry Filter Topology MeasureTheory

private def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private def dot2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 0 + u 1 * v 1

private lemma dist_sq_eq (P Q : EuclideanSpace ℝ (Fin 2)) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma det2_ne_zero_of_not_collinear {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    det2 (B - A) (C - A) ≠ 0 := by
  intro hdet
  apply h
  by_cases hBA : B = A
  · rw [hBA]
    have hset : ({A, A, C} : Set (EuclideanSpace ℝ (Fin 2))) = {A, C} := by ext x; simp
    rw [hset]
    exact collinear_pair ℝ A C
  · have hu : B - A ≠ 0 := sub_ne_zero.mpr hBA
    have hne : (B - A) 0 ≠ 0 ∨ (B - A) 1 ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hu
      ext i; fin_cases i
      · exact hall.1
      · exact hall.2
    have hcol : ∃ t : ℝ, C - A = t • (B - A) := by
      dsimp only [det2] at hdet
      rcases hne with h0 | h1
      · refine ⟨(C - A) 0 / (B - A) 0, ?_⟩
        ext i; fin_cases i
        · change (C - A) 0 = (C - A) 0 / (B - A) 0 * (B - A) 0
          exact (div_mul_cancel₀ _ h0).symm
        · change (C - A) 1 = (C - A) 0 / (B - A) 0 * (B - A) 1
          field_simp [h0]
          linarith
      · refine ⟨(C - A) 1 / (B - A) 1, ?_⟩
        ext i; fin_cases i
        · change (C - A) 0 = (C - A) 1 / (B - A) 1 * (B - A) 0
          field_simp [h1]
          linarith
        · change (C - A) 1 = (C - A) 1 / (B - A) 1 * (B - A) 1
          exact (div_mul_cancel₀ _ h1).symm
    rcases hcol with ⟨t, ht⟩
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨A, B - A, ?_⟩
    intro P hP
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [vadd_eq_add]⟩
    · refine ⟨t, ?_⟩
      simp only [vadd_eq_add]
      rw [← ht]
      abel

private lemma collinear_line_param (B C : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Collinear ℝ ({B + t • (C - B), B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨B, C - B, ?_⟩
  intro P hP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
  rcases hP with rfl | rfl | rfl
  · exact ⟨t, by simp [vadd_eq_add, add_comm]⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [vadd_eq_add]⟩

private lemma exists_line_param_of_collinear {P B C : EuclideanSpace ℝ (Fin 2)}
    (hBC : B ≠ C) (hcol : Collinear ℝ ({P, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ t : ℝ, P = B + t • (C - B) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p₀, v, hv⟩
  rcases hv P (by simp) with ⟨tP, hP⟩
  rcases hv B (by simp) with ⟨tB, hB⟩
  rcases hv C (by simp) with ⟨tC, hC⟩
  have htBC : tC - tB ≠ 0 := by
    intro h
    apply hBC
    have ht : tC = tB := sub_eq_zero.mp h
    rw [hB, hC, ht]
  refine ⟨(tP - tB) / (tC - tB), ?_⟩
  rw [hP, hB, hC]
  simp only [vadd_eq_add]
  have hsub : (tC • v + p₀) - (tB • v + p₀) = (tC - tB) • v := by
    rw [add_sub_add_right_eq_sub, sub_smul]
  rw [hsub, smul_smul, div_mul_cancel₀ _ htBC, sub_smul]
  abel

private lemma dist_line_eq_of_unique_tangent {I B C : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hBC : B ≠ C)
    (huniq : ∃! P : EuclideanSpace ℝ (Fin 2), Collinear ℝ ({P, B, C} : Set _) ∧ dist I P = r) :
    |det2 (C - B) (I - B)| = dist B C * r := by
  have hd_pos : 0 < dist B C := dist_pos.mpr hBC
  have hL2 : (C - B) 0 ^ 2 + (C - B) 1 ^ 2 = dist B C ^ 2 := by
    rw [dist_sq_eq]; simp only [PiLp.sub_apply]; ring
  have hL2_pos : 0 < (C - B) 0 ^ 2 + (C - B) 1 ^ 2 := by rw [hL2]; positivity
  set v := C - B
  set t₀ : ℝ := ((I 0 - B 0) * v 0 + (I 1 - B 1) * v 1) / (v 0 ^ 2 + v 1 ^ 2)
  set d : ℝ := |det2 v (I - B)| / dist B C
  have hd_nonneg : 0 ≤ d := by positivity
  have hdist_param : ∀ t : ℝ,
      dist I (B + t • v) ^ 2 = d ^ 2 + (t - t₀) ^ 2 * dist B C ^ 2 := by
    intro t
    rw [dist_sq_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, d, t₀, det2, PiLp.sub_apply]
    rw [div_pow, sq_abs, ← hL2]
    have hvne : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := ne_of_gt hL2_pos
    field_simp [hvne]
    simp only [v, PiLp.sub_apply]
    ring
  rcases huniq with ⟨P₀, ⟨hP₀_col, hP₀_dist⟩, hP₀_uniq⟩
  have hr_nonneg : 0 ≤ r := by rw [← hP₀_dist]; exact dist_nonneg
  rcases exists_line_param_of_collinear hBC hP₀_col with ⟨tP, htP⟩
  have hd_le_r : d ≤ r := by
    have hsq : d ^ 2 ≤ r ^ 2 := by
      rw [← hP₀_dist, htP, hdist_param tP]
      have : 0 ≤ (tP - t₀) ^ 2 * dist B C ^ 2 := by positivity
      linarith
    nlinarith
  have hd_eq_r : d = r := by
    by_contra hne
    have hlt : d < r := lt_of_le_of_ne hd_le_r hne
    have hdiff_pos : 0 < r ^ 2 - d ^ 2 := by nlinarith
    set δ : ℝ := Real.sqrt (r ^ 2 - d ^ 2) / dist B C
    have hδ_pos : 0 < δ := by positivity
    let Q₁ := B + (t₀ + δ) • v
    let Q₂ := B + (t₀ - δ) • v
    have hQ1_dist : dist I Q₁ = r := by
      have hsq : dist I Q₁ ^ 2 = r ^ 2 := by
        rw [hdist_param (t₀ + δ)]
        have : (t₀ + δ - t₀) ^ 2 * dist B C ^ 2 = r ^ 2 - d ^ 2 := by
          dsimp only [δ]
          rw [add_sub_cancel_left, div_pow, Real.sq_sqrt hdiff_pos.le,
              div_mul_cancel₀ _ (pow_ne_zero 2 hd_pos.ne')]
        linarith
      nlinarith [dist_nonneg (x := I) (y := Q₁)]
    have hQ2_dist : dist I Q₂ = r := by
      have hsq : dist I Q₂ ^ 2 = r ^ 2 := by
        rw [hdist_param (t₀ - δ)]
        have : (t₀ - δ - t₀) ^ 2 * dist B C ^ 2 = r ^ 2 - d ^ 2 := by
          dsimp only [δ]
          have hsub : t₀ - δ - t₀ = -δ := by ring
          rw [hsub, neg_sq, div_pow, Real.sq_sqrt hdiff_pos.le,
              div_mul_cancel₀ _ (pow_ne_zero 2 hd_pos.ne')]
        linarith
      nlinarith [dist_nonneg (x := I) (y := Q₂)]
    have h1 : Q₁ = P₀ := hP₀_uniq Q₁ ⟨collinear_line_param B C (t₀ + δ), hQ1_dist⟩
    have h2 : Q₂ = P₀ := hP₀_uniq Q₂ ⟨collinear_line_param B C (t₀ - δ), hQ2_dist⟩
    have h12 : Q₁ = Q₂ := h1.trans h2.symm
    have hsub : (2 * δ) • v = 0 := by
      have : Q₁ - Q₂ = 0 := sub_eq_zero.mpr h12
      dsimp only [Q₁, Q₂] at this
      rw [add_sub_add_left_eq_sub, ← sub_smul] at this
      convert this using 2; ring
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hBC.symm
    rcases smul_eq_zero.mp hsub with h2δ | hv0
    · linarith
    · exact hv_ne hv0
  dsimp only [d] at hd_eq_r
  exact (div_eq_iff hd_pos.ne').mp hd_eq_r |>.trans (mul_comm _ _)

private lemma triple_combo_mem_convexHull {S : Set (EuclideanSpace ℝ (Fin 2))}
    {A B C : EuclideanSpace ℝ (Fin 2)} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1) :
    α • A + β • B + γ • C ∈ convexHull ℝ S := by
  have hA' : A ∈ convexHull ℝ S := subset_convexHull ℝ S hA
  have hB' : B ∈ convexHull ℝ S := subset_convexHull ℝ S hB
  have hC' : C ∈ convexHull ℝ S := subset_convexHull ℝ S hC
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  by_cases hαβ : α + β = 0
  · have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    have hγ1 : γ = 1 := by linarith
    simpa [hα0, hβ0, hγ1] using hC'
  · have hpos : 0 < α + β := lt_of_le_of_ne (by linarith) (Ne.symm hαβ)
    have hAB : (α / (α + β)) • A + (β / (α + β)) • B ∈ convexHull ℝ S :=
      hconv hA' hB' (div_nonneg hα hpos.le) (div_nonneg hβ hpos.le) (by field_simp [hpos.ne'])
    have hABC := hconv hAB hC' hpos.le hγ (by linarith)
    convert hABC using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']

private lemma cramer_combo {A B C P : EuclideanSpace ℝ (Fin 2)}
    (hD : det2 (B - A) (C - A) ≠ 0) :
    let D := det2 (B - A) (C - A)
    let β := det2 (P - A) (C - A) / D
    let γ := det2 (B - A) (P - A) / D
    (1 - β - γ) • A + β • B + γ • C = P := by
  intro D β γ
  ext idx
  fin_cases idx
  · have hmul : ((1 - β - γ) • A + β • B + γ • C) 0 * D = P 0 * D := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, β, γ]
      have h1 : det2 (P - A) (C - A) / D * D = det2 (P - A) (C - A) := div_mul_cancel₀ _ hD
      have h2 : det2 (B - A) (P - A) / D * D = det2 (B - A) (P - A) := div_mul_cancel₀ _ hD
      calc ((1 - det2 (P - A) (C - A) / D - det2 (B - A) (P - A) / D) * A 0 +
            det2 (P - A) (C - A) / D * B 0 + det2 (B - A) (P - A) / D * C 0) * D
          = (D - det2 (P - A) (C - A) / D * D - det2 (B - A) (P - A) / D * D) * A 0 +
            (det2 (P - A) (C - A) / D * D) * B 0 + (det2 (B - A) (P - A) / D * D) * C 0 := by ring
        _ = (D - det2 (P - A) (C - A) - det2 (B - A) (P - A)) * A 0 +
            det2 (P - A) (C - A) * B 0 + det2 (B - A) (P - A) * C 0 := by rw [h1, h2]
        _ = P 0 * D := by simp only [D, det2, PiLp.sub_apply]; ring
    exact mul_right_cancel₀ hD hmul
  · have hmul : ((1 - β - γ) • A + β • B + γ • C) 1 * D = P 1 * D := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, β, γ]
      have h1 : det2 (P - A) (C - A) / D * D = det2 (P - A) (C - A) := div_mul_cancel₀ _ hD
      have h2 : det2 (B - A) (P - A) / D * D = det2 (B - A) (P - A) := div_mul_cancel₀ _ hD
      calc ((1 - det2 (P - A) (C - A) / D - det2 (B - A) (P - A) / D) * A 1 +
            det2 (P - A) (C - A) / D * B 1 + det2 (B - A) (P - A) / D * C 1) * D
          = (D - det2 (P - A) (C - A) / D * D - det2 (B - A) (P - A) / D * D) * A 1 +
            (det2 (P - A) (C - A) / D * D) * B 1 + (det2 (B - A) (P - A) / D * D) * C 1 := by ring
        _ = (D - det2 (P - A) (C - A) - det2 (B - A) (P - A)) * A 1 +
            det2 (P - A) (C - A) * B 1 + det2 (B - A) (P - A) * C 1 := by rw [h1, h2]
        _ = P 1 * D := by simp only [D, det2, PiLp.sub_apply]; ring
    exact mul_right_cancel₀ hD hmul

private lemma same_side_zmod4 (L : ZMod 4 → EuclideanSpace ℝ (Fin 2))
    (hnoncol : ∀ i j k : ZMod 4, i ≠ j → j ≠ k → k ≠ i → ¬Collinear ℝ ({L i, L j, L k} : Set _))
    (horder : ∀ i : ZMod 4, segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ {L j | j : ZMod 4}) = ∅)
    (i : ZMod 4) :
    0 < det2 (L (i + 1) - L i) (L (i + 2) - L i) * det2 (L (i + 1) - L i) (L (i + 3) - L i) := by
  have hj_ne : det2 (L (i + 1) - L i) (L (i + 2) - L i) ≠ 0 := by
    apply det2_ne_zero_of_not_collinear
    apply hnoncol i (i + 1) (i + 2)
    · intro h; exact absurd (show (0 : ZMod 4) = 1 by linear_combination h) (by decide)
    · intro h; exact absurd (show (0 : ZMod 4) = 1 by linear_combination h) (by decide)
    · intro h; exact absurd (show (2 : ZMod 4) = 0 by linear_combination h) (by decide)
  have hk_ne : det2 (L (i + 1) - L i) (L (i + 3) - L i) ≠ 0 := by
    apply det2_ne_zero_of_not_collinear
    apply hnoncol i (i + 1) (i + 3)
    · intro h; exact absurd (show (0 : ZMod 4) = 1 by linear_combination h) (by decide)
    · intro h; exact absurd (show (0 : ZMod 4) = 2 by linear_combination h) (by decide)
    · intro h; exact absurd (show (3 : ZMod 4) = 0 by linear_combination h) (by decide)
  by_contra hle
  push_neg at hle
  have hneg : det2 (L (i + 1) - L i) (L (i + 2) - L i) * det2 (L (i + 1) - L i) (L (i + 3) - L i) < 0 :=
    lt_of_le_of_ne hle (mul_ne_zero hj_ne hk_ne)
  suffices hcontra : ∀ j' k' : ZMod 4,
      0 < det2 (L (i + 1) - L i) (L j' - L i) →
      det2 (L (i + 1) - L i) (L k' - L i) < 0 → False by
    rcases lt_or_gt_of_ne hj_ne with hj_lt | hj_gt
    · exact hcontra (i + 3) (i + 2) (by nlinarith) hj_lt
    · exact hcontra (i + 2) (i + 3) hj_gt (by nlinarith)
  intro j' k' hD1_pos hD2_neg
  set A := L i
  set B := L (i + 1)
  set C₁ := L j'
  set C₂ := L k'
  set D₁ := det2 (B - A) (C₁ - A)
  set D₂ := det2 (B - A) (C₂ - A)
  let β₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun P => det2 (P - A) (C₁ - A) / D₁
  let γ₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun P => det2 (B - A) (P - A) / D₁
  let α₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun P => 1 - β₁ P - γ₁ P
  let β₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun P => det2 (P - A) (C₂ - A) / D₂
  let γ₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun P => det2 (B - A) (P - A) / D₂
  let α₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun P => 1 - β₂ P - γ₂ P
  have hcont_det : ∀ u : EuclideanSpace ℝ (Fin 2), Continuous (fun P : EuclideanSpace ℝ (Fin 2) => det2 (P - A) u) := by
    intro u; unfold det2
    have h0 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) => (P - A) 0) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).comp (continuous_id.sub continuous_const)
    have h1 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) => (P - A) 1) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 1).comp (continuous_id.sub continuous_const)
    exact (h0.mul continuous_const).sub (h1.mul continuous_const)
  have hcont_det' : ∀ u : EuclideanSpace ℝ (Fin 2), Continuous (fun P : EuclideanSpace ℝ (Fin 2) => det2 u (P - A)) := by
    intro u; unfold det2
    have h0 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) => (P - A) 0) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).comp (continuous_id.sub continuous_const)
    have h1 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) => (P - A) 1) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 1).comp (continuous_id.sub continuous_const)
    exact (continuous_const.mul h1).sub (continuous_const.mul h0)
  have hβ1_c : Continuous β₁ := (hcont_det (C₁ - A)).div_const D₁
  have hγ1_c : Continuous γ₁ := (hcont_det' (B - A)).div_const D₁
  have hα1_c : Continuous α₁ := (continuous_const.sub hβ1_c).sub hγ1_c
  have hβ2_c : Continuous β₂ := (hcont_det (C₂ - A)).div_const D₂
  have hγ2_c : Continuous γ₂ := (hcont_det' (B - A)).div_const D₂
  have hα2_c : Continuous α₂ := (continuous_const.sub hβ2_c).sub hγ2_c
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {P | 0 < α₁ P} ∩ {P | 0 < β₁ P} ∩ {P | 0 < α₂ P} ∩ {P | 0 < β₂ P}
  have hU_open : IsOpen U :=
    (((isOpen_lt continuous_const hα1_c).inter (isOpen_lt continuous_const hβ1_c)).inter
      (isOpen_lt continuous_const hα2_c)).inter (isOpen_lt continuous_const hβ2_c)
  let M : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B
  have hMA : M - A = (1 / 2 : ℝ) • (B - A) := by
    ext idx; fin_cases idx
    · change (M - A) 0 = ((1 / 2 : ℝ) • (B - A)) 0
      simp only [M, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · change (M - A) 1 = ((1 / 2 : ℝ) • (B - A)) 1
      simp only [M, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hM_in_U : M ∈ U := by
    have hdetM1 : det2 (M - A) (C₁ - A) = (1 / 2 : ℝ) * D₁ := by
      rw [hMA]; simp only [D₁, det2, PiLp.smul_apply, smul_eq_mul]; ring
    have hdetM2 : det2 (M - A) (C₂ - A) = (1 / 2 : ℝ) * D₂ := by
      rw [hMA]; simp only [D₂, det2, PiLp.smul_apply, smul_eq_mul]; ring
    have hdetMv : det2 (B - A) (M - A) = 0 := by
      rw [hMA]; simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring
    have hβ1M : β₁ M = 1 / 2 := by dsimp only [β₁]; rw [hdetM1, mul_div_cancel_right₀ _ hD1_pos.ne']
    have hγ1M : γ₁ M = 0 := by dsimp only [γ₁]; rw [hdetMv, zero_div]
    have hα1M : α₁ M = 1 / 2 := by dsimp only [α₁]; linarith
    have hβ2M : β₂ M = 1 / 2 := by dsimp only [β₂]; rw [hdetM2, mul_div_cancel_right₀ _ hD2_neg.ne]
    have hγ2M : γ₂ M = 0 := by dsimp only [γ₂]; rw [hdetMv, zero_div]
    have hα2M : α₂ M = 1 / 2 := by dsimp only [α₂]; linarith
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · change 0 < α₁ M; linarith
    · change 0 < β₁ M; linarith
    · change 0 < α₂ M; linarith
    · change 0 < β₂ M; linarith
  have hU_sub : U ⊆ convexHull ℝ {L m | m : ZMod 4} := by
    intro P hP
    rcases hP with ⟨⟨⟨hα1P, hβ1P⟩, hα2P⟩, hβ2P⟩
    have hAi : A ∈ {L m | m : ZMod 4} := ⟨i, rfl⟩
    have hBi : B ∈ {L m | m : ZMod 4} := ⟨i + 1, rfl⟩
    have hC1 : C₁ ∈ {L m | m : ZMod 4} := ⟨j', rfl⟩
    have hC2 : C₂ ∈ {L m | m : ZMod 4} := ⟨k', rfl⟩
    by_cases hs : 0 ≤ det2 (B - A) (P - A)
    · have hγ1P : 0 ≤ γ₁ P := div_nonneg hs hD1_pos.le
      have hPeq : α₁ P • A + β₁ P • B + γ₁ P • C₁ = P := cramer_combo hD1_pos.ne'
      rw [← hPeq]
      exact triple_combo_mem_convexHull hAi hBi hC1
        hα1P.le hβ1P.le hγ1P (by dsimp only [α₁]; ring)
    · push_neg at hs
      have hγ2P : 0 ≤ γ₂ P := div_nonneg_of_nonpos hs.le hD2_neg.le
      have hPeq : α₂ P • A + β₂ P • B + γ₂ P • C₂ = P := cramer_combo hD2_neg.ne
      rw [← hPeq]
      exact triple_combo_mem_convexHull hAi hBi hC2
        hα2P.le hβ2P.le hγ2P (by dsimp only [α₂]; ring)
  have hM_int : M ∈ interior (convexHull ℝ {L m | m : ZMod 4}) :=
    mem_interior.mpr ⟨U, hU_sub, hU_open, hM_in_U⟩
  have hM_seg : M ∈ segment ℝ (L i) (L (i + 1)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have : M ∈ segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ {L m | m : ZMod 4}) :=
    ⟨hM_seg, hM_int⟩
  rw [horder i] at this
  exact this

private lemma volume_std_simplex :
    volume ({v : Fin 2 → ℝ | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 1}) = ENNReal.ofReal (1 / 2) := by
  let Δ₀ : Set (Fin 2 → ℝ) := {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 1}
  let Δ₁ : Set (Fin 2 → ℝ) := {v | v 0 ≤ 1 ∧ v 1 ≤ 1 ∧ 1 ≤ v 0 + v 1}
  let Q : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)
  have hQ_vol : volume Q = 1 := by
    dsimp only [Q]
    rw [volume_pi_pi]
    simp [Real.volume_Icc]
  have hQ_eq : Q = Δ₀ ∪ Δ₁ := by
    ext v
    simp only [Q, Δ₀, Δ₁, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hv
      have h0 := hv 0
      have h1 := hv 1
      rcases le_total (v 0 + v 1) 1 with h | h
      · left; exact ⟨h0.1, h1.1, h⟩
      · right; exact ⟨h0.2, h1.2, h⟩
    · rintro (⟨h0, h1, hsum⟩ | ⟨h0, h1, hsum⟩) i
      · fin_cases i
        · change 0 ≤ v 0 ∧ v 0 ≤ 1; exact ⟨h0, by linarith⟩
        · change 0 ≤ v 1 ∧ v 1 ≤ 1; exact ⟨h1, by linarith⟩
      · fin_cases i
        · change 0 ≤ v 0 ∧ v 0 ≤ 1; exact ⟨by linarith, h0⟩
        · change 0 ≤ v 1 ∧ v 1 ≤ 1; exact ⟨by linarith, h1⟩
  have hΔ₀_meas : MeasurableSet Δ₀ := by
    have h1 : MeasurableSet {v : Fin 2 → ℝ | 0 ≤ v 0} :=
      measurableSet_le measurable_const (measurable_pi_apply 0)
    have h2 : MeasurableSet {v : Fin 2 → ℝ | 0 ≤ v 1} :=
      measurableSet_le measurable_const (measurable_pi_apply 1)
    have h3 : MeasurableSet {v : Fin 2 → ℝ | v 0 + v 1 ≤ 1} :=
      measurableSet_le ((measurable_pi_apply 0).add (measurable_pi_apply 1)) measurable_const
    exact h1.inter (h2.inter h3)
  have hΔ₁_meas : MeasurableSet Δ₁ := by
    have h1 : MeasurableSet {v : Fin 2 → ℝ | v 0 ≤ 1} :=
      measurableSet_le (measurable_pi_apply 0) measurable_const
    have h2 : MeasurableSet {v : Fin 2 → ℝ | v 1 ≤ 1} :=
      measurableSet_le (measurable_pi_apply 1) measurable_const
    have h3 : MeasurableSet {v : Fin 2 → ℝ | 1 ≤ v 0 + v 1} :=
      measurableSet_le measurable_const ((measurable_pi_apply 0).add (measurable_pi_apply 1))
    exact h1.inter (h2.inter h3)
  have hvol_eq : volume Δ₁ = volume Δ₀ := by
    let negMap : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' ![![(-1 : ℝ), 0], ![0, -1]]
    have hdet_neg : LinearMap.det negMap = 1 := by
      rw [LinearMap.det_toLin', Matrix.det_fin_two]; norm_num
    have hneg_apply : ∀ u : Fin 2 → ℝ, negMap u = -u := fun u => by
      funext i; fin_cases i <;>
        simp [negMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hΔ₁_img : Δ₁ = (fun v : Fin 2 → ℝ => (fun _ => (1 : ℝ)) + v) '' (negMap '' Δ₀) := by
      ext v
      simp only [Δ₀, Δ₁, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h0, h1, hsum⟩
        refine ⟨-(fun i => 1 - v i), ⟨fun i => 1 - v i, ⟨by linarith, by linarith, by linarith⟩, hneg_apply _⟩, ?_⟩
        funext i; simp
      · rintro ⟨_, ⟨u, ⟨hu0, hu1, husum⟩, rfl⟩, rfl⟩
        rw [hneg_apply]
        exact ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩
    have htrans : volume ((fun v : Fin 2 → ℝ => (fun _ => (1 : ℝ)) + v) '' (negMap '' Δ₀)) =
        volume (negMap '' Δ₀) := by
      have hpre : (fun v : Fin 2 → ℝ => (fun _ => (1 : ℝ)) + v) '' (negMap '' Δ₀) =
          (fun v : Fin 2 → ℝ => -(fun _ => (1 : ℝ)) + v) ⁻¹' (negMap '' Δ₀) := by
        ext w
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩; simpa using hu
        · intro hw; exact ⟨-(fun _ => (1 : ℝ)) + w, hw, by abel⟩
      rw [hpre, measure_preimage_add]
    rw [hΔ₁_img, htrans, Measure.addHaar_image_linearMap, hdet_neg]
    simp
  have hinter_null : volume (Δ₀ ∩ Δ₁) = 0 := by
    let H : AffineSubspace ℝ (Fin 2 → ℝ) :=
      AffineSubspace.mk' (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
        (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
          LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))
    have hH_ne : H ≠ ⊤ := by
      intro htop
      have h0 : (0 : Fin 2 → ℝ) ∈ H := by rw [htop]; trivial
      rw [AffineSubspace.mem_mk'] at h0
      simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.proj_apply, vsub_eq_sub,
        Pi.zero_apply, Pi.sub_apply] at h0
      norm_num at h0
    have hsub : Δ₀ ∩ Δ₁ ⊆ (H : Set (Fin 2 → ℝ)) := by
      intro v ⟨⟨_, _, hle⟩, ⟨_, _, hge⟩⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk']
      simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.proj_apply, vsub_eq_sub,
        Pi.sub_apply]
      norm_num
      linarith
    exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume H hH_ne)
  have hadd : volume Q = volume Δ₀ + volume Δ₁ := by
    rw [hQ_eq]
    have h := measure_union_add_inter (μ := volume) Δ₀ hΔ₁_meas
    rw [hinter_null, add_zero] at h
    exact h
  rw [hQ_vol, hvol_eq] at hadd
  have htwo : (2 : ENNReal) * volume Δ₀ = 1 := by
    rw [two_mul]; exact hadd.symm
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ENNReal)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hhalf]
  have h2ne0 : (2 : ENNReal) ≠ 0 := by norm_num
  have h2netop : (2 : ENNReal) ≠ ⊤ := by norm_num
  calc volume Δ₀ = (2 : ENNReal)⁻¹ * ((2 : ENNReal) * volume Δ₀) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h2ne0 h2netop, one_mul]
    _ = (2 : ENNReal)⁻¹ := by rw [htwo, mul_one]

private lemma volume_triangle (A B C : EuclideanSpace ℝ (Fin 2)) :
    volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ENNReal.ofReal (|det2 (B - A) (C - A)| / 2) := by
  let Δ₀ : Set (Fin 2 → ℝ) := {v | 0 ≤ v 0 ∧ 0 ≤ v 1 ∧ v 0 + v 1 ≤ 1}
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![(B - A) 0, (C - A) 0], ![(B - A) 1, (C - A) 1]]
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' M
  have hdet : LinearMap.det f = det2 (B - A) (C - A) := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    simp only [M, det2, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have himg : WithLp.ofLp '' convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun v => WithLp.ofLp A + v) '' (f '' Δ₀) := by
    have hhull : convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) =
        {X | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ X = A + x • (B - A) + y • (C - A)} := by
      ext X
      constructor
      · intro hX
        let T : Set (EuclideanSpace ℝ (Fin 2)) :=
          {Y | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ Y = A + x • (B - A) + y • (C - A)}
        have hconv : Convex ℝ T := by
          intro Y hY Z hZ s t hs ht hst
          rcases hY with ⟨x1, y1, hx1, hy1, h1, rfl⟩
          rcases hZ with ⟨x2, y2, hx2, hy2, h2, rfl⟩
          refine ⟨s * x1 + t * x2, s * y1 + t * y2, by positivity, by positivity, by nlinarith, ?_⟩
          ext i; fin_cases i <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            have hs' : s = 1 - t := by linarith
            rw [hs']; ring
        have hsub : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ T := by
          intro Y hY
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
          rcases hY with rfl | rfl | rfl
          · exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by simp⟩
          · exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by simp⟩
        exact convexHull_min hsub hconv hX
      · rintro ⟨x, y, hx, hy, hxy, rfl⟩
        have heq : (1 - x - y) • A + x • B + y • C = A + x • (B - A) + y • (C - A) := by
          ext i; fin_cases i <;>
          · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
        rw [← heq]
        exact triple_combo_mem_convexHull (by simp) (by simp) (by simp) (by linarith) hx hy (by ring)
    ext w
    rw [hhull]
    simp only [Set.mem_image, Set.mem_setOf_eq, Δ₀]
    constructor
    · rintro ⟨X, ⟨x, y, hx, hy, hxy, rfl⟩, rfl⟩
      refine ⟨f ![x, y], ⟨![x, y], ⟨by simp [hx], by simp [hy], by simp [hxy]⟩, rfl⟩, ?_⟩
      funext i; fin_cases i
      · simp [f, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · simp [f, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
    · rintro ⟨_, ⟨v, ⟨hv0, hv1, hvsum⟩, rfl⟩, rfl⟩
      refine ⟨A + v 0 • (B - A) + v 1 • (C - A), ⟨v 0, v 1, hv0, hv1, hvsum, rfl⟩, ?_⟩
      funext i; fin_cases i
      · simp [f, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · simp [f, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have hvol_ofLp : volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) =
      volume (WithLp.ofLp '' convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hpre : (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (WithLp.ofLp '' convexHull ℝ ({A, B, C} : Set _)) =
        convexHull ℝ ({A, B, C} : Set _) := by
      ext P
      simp only [Set.mem_preimage, Set.mem_image]
      refine ⟨fun ⟨x, hx, hxp⟩ => ?_, fun hP => ⟨P, hP, rfl⟩⟩
      have heq : x = P := by cases x; cases P; cases hxp; rfl
      exact heq ▸ hx
    have hcomp : IsCompact (WithLp.ofLp '' convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have hfin : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))).Finite := by simp
      exact (hfin.isCompact_convexHull).image (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
    conv_lhs => rw [← hpre]
    exact hmp.measure_preimage hcomp.measurableSet.nullMeasurableSet
  rw [hvol_ofLp, himg]
  have htrans : volume ((fun v => WithLp.ofLp A + v) '' (f '' Δ₀)) = volume (f '' Δ₀) := by
    have hpre : (fun v => WithLp.ofLp A + v) '' (f '' Δ₀) =
        (fun v => (-WithLp.ofLp A) + v) ⁻¹' (f '' Δ₀) := by
      ext w
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨u, hu, rfl⟩; simpa using hu
      · intro hw; exact ⟨-WithLp.ofLp A + w, hw, by abel⟩
    rw [hpre, measure_preimage_add]
  rw [htrans, Measure.addHaar_image_linearMap, hdet, volume_std_simplex,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; ring

private lemma eq_cramer_symm {w u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hD : det2 u₂ u₁ ≠ 0) (heq : det2 u₂ w = det2 w u₁) :
    w = (det2 u₂ w / det2 u₂ u₁) • u₁ + (det2 u₂ w / det2 u₂ u₁) • u₂ := by
  ext idx
  fin_cases idx
  · have hmul : ((det2 u₂ w / det2 u₂ u₁) • u₁ + (det2 u₂ w / det2 u₂ u₁) • u₂) 0 * det2 u₂ u₁ =
        w 0 * det2 u₂ u₁ := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : det2 u₂ w / det2 u₂ u₁ * u₁ 0 * det2 u₂ u₁ = det2 u₂ w * u₁ 0 := by
        rw [mul_right_comm, div_mul_cancel₀ _ hD]
      have h2 : det2 u₂ w / det2 u₂ u₁ * u₂ 0 * det2 u₂ u₁ = det2 w u₁ * u₂ 0 := by
        rw [mul_right_comm, div_mul_cancel₀ _ hD, heq]
      calc (det2 u₂ w / det2 u₂ u₁ * u₁ 0 + det2 u₂ w / det2 u₂ u₁ * u₂ 0) * det2 u₂ u₁
          = det2 u₂ w / det2 u₂ u₁ * u₁ 0 * det2 u₂ u₁ +
            det2 u₂ w / det2 u₂ u₁ * u₂ 0 * det2 u₂ u₁ := by ring
        _ = det2 u₂ w * u₁ 0 + det2 w u₁ * u₂ 0 := by rw [h1, h2]
        _ = w 0 * det2 u₂ u₁ := by simp only [det2]; ring
    exact (mul_right_cancel₀ hD hmul).symm
  · have hmul : ((det2 u₂ w / det2 u₂ u₁) • u₁ + (det2 u₂ w / det2 u₂ u₁) • u₂) 1 * det2 u₂ u₁ =
        w 1 * det2 u₂ u₁ := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : det2 u₂ w / det2 u₂ u₁ * u₁ 1 * det2 u₂ u₁ = det2 u₂ w * u₁ 1 := by
        rw [mul_right_comm, div_mul_cancel₀ _ hD]
      have h2 : det2 u₂ w / det2 u₂ u₁ * u₂ 1 * det2 u₂ u₁ = det2 w u₁ * u₂ 1 := by
        rw [mul_right_comm, div_mul_cancel₀ _ hD, heq]
      calc (det2 u₂ w / det2 u₂ u₁ * u₁ 1 + det2 u₂ w / det2 u₂ u₁ * u₂ 1) * det2 u₂ u₁
          = det2 u₂ w / det2 u₂ u₁ * u₁ 1 * det2 u₂ u₁ +
            det2 u₂ w / det2 u₂ u₁ * u₂ 1 * det2 u₂ u₁ := by ring
        _ = det2 u₂ w * u₁ 1 + det2 w u₁ * u₂ 1 := by rw [h1, h2]
        _ = w 1 * det2 u₂ u₁ := by simp only [det2]; ring
    exact (mul_right_cancel₀ hD hmul).symm

private lemma dot2_unit_vec (A B : EuclideanSpace ℝ (Fin 2)) (hpos : 0 < dist A B) :
    dot2 ((1 / dist A B) • (A - B)) ((1 / dist A B) • (A - B)) = 1 := by
  have hsq := dist_sq_eq A B
  simp only [dot2, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hne : dist A B ≠ 0 := hpos.ne'
  calc 1 / dist A B * (A 0 - B 0) * (1 / dist A B * (A 0 - B 0)) +
      1 / dist A B * (A 1 - B 1) * (1 / dist A B * (A 1 - B 1))
      = ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) / dist A B ^ 2 := by ring
    _ = dist A B ^ 2 / dist A B ^ 2 := by rw [← hsq]
    _ = 1 := div_self (pow_ne_zero 2 hne)

private lemma convex_halfplane_ge (σ : ℝ) (v A : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {X : EuclideanSpace ℝ (Fin 2) | 0 ≤ σ * det2 v (X - A)} := by
  intro X hX Y hY s t hs ht hst
  change 0 ≤ σ * det2 v (X - A) at hX
  change 0 ≤ σ * det2 v (Y - A) at hY
  change 0 ≤ σ * det2 v ((s • X + t • Y) - A)
  have hlin : σ * det2 v ((s • X + t • Y) - A) =
      s * (σ * det2 v (X - A)) + t * (σ * det2 v (Y - A)) := by
    simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hs' : s = 1 - t := by linarith
    rw [hs']; ring
  rw [hlin]
  exact add_nonneg (mul_nonneg hs hX) (mul_nonneg ht hY)

private lemma convex_halfplane_le (σ : ℝ) (v A : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {X : EuclideanSpace ℝ (Fin 2) | σ * det2 v (X - A) ≤ 0} := by
  intro X hX Y hY s t hs ht hst
  change σ * det2 v (X - A) ≤ 0 at hX
  change σ * det2 v (Y - A) ≤ 0 at hY
  change σ * det2 v ((s • X + t • Y) - A) ≤ 0
  have hlin : σ * det2 v ((s • X + t • Y) - A) =
      s * (σ * det2 v (X - A)) + t * (σ * det2 v (Y - A)) := by
    simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hs' : s = 1 - t := by linarith
    rw [hs']; ring
  rw [hlin]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hX) (mul_nonpos_of_nonneg_of_nonpos ht hY)

private lemma pitot_of_inscribed
    (L : ZMod 4 → EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (S_def : S = {L i | i : ZMod 4})
    (hL_inj : Function.Injective L)
    (hlens : dist (L 0) (L 1) > 0 ∧ dist (L 1) (L 2) > 0 ∧ dist (L 2) (L 3) > 0 ∧ dist (L 3) (L 0) > 0)
    (σ : ℝ) (hσ_sq : σ ^ 2 = 1)
    (hσE0 : 0 < σ * det2 (L 1 - L 0) (L 3 - L 0))
    (hσE1 : 0 < σ * det2 (L 2 - L 1) (L 0 - L 1))
    (hσE2 : 0 < σ * det2 (L 3 - L 2) (L 1 - L 2))
    (hσE3 : 0 < σ * det2 (L 0 - L 3) (L 2 - L 3))
    (hσ_all : ∀ i j : ZMod 4, 0 ≤ σ * det2 (L (i + 1) - L i) (L j - L i))
    (hcircum : ∃ (O : EuclideanSpace ℝ (Fin 2)) (r : ℝ), O ∈ convexHull ℝ S ∧ r > 0 ∧ ∀ i : ZMod 4,
      ∃! I : EuclideanSpace ℝ (Fin 2), Collinear ℝ {I, L i, L (i + 1)} ∧ dist O I = r) :
    dist (L 0) (L 1) + dist (L 2) (L 3) = dist (L 1) (L 2) + dist (L 3) (L 0) := by
  have hσ_ne : σ ≠ 0 := by intro h0; rw [h0] at hσ_sq; norm_num at hσ_sq
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ_sq]
    nlinarith [abs_nonneg σ]
  have hlen_all : ∀ i : ZMod 4, 0 < dist (L i) (L (i + 1)) := by
    intro i; fin_cases i
    · exact hlens.1
    · exact hlens.2.1
    · exact hlens.2.2.1
    · exact hlens.2.2.2
  have hlen_prev : ∀ i : ZMod 4, 0 < dist (L (i - 1)) (L i) := by
    intro i
    have h := hlen_all (i - 1)
    rwa [sub_add_cancel] at h
  rcases hcircum with ⟨O, r, hO_mem, _, htan⟩
  have hO_det : ∀ i : ZMod 4, σ * det2 (L (i + 1) - L i) (O - L i) = dist (L i) (L (i + 1)) * r := by
    intro i
    have hne : L i ≠ L (i + 1) := by
      intro h
      have h1 : i = i + 1 := hL_inj h
      have h0 : (0 : ZMod 4) = 1 := by
        have := congrArg (fun x : ZMod 4 => x - i) h1
        simpa using this
      exact absurd h0 (by decide)
    have habs : |det2 (L (i + 1) - L i) (O - L i)| = dist (L i) (L (i + 1)) * r :=
      dist_line_eq_of_unique_tangent hne (htan i)
    have hO_nn : 0 ≤ σ * det2 (L (i + 1) - L i) (O - L i) := by
      have hsub : S ⊆ {X | 0 ≤ σ * det2 (L (i + 1) - L i) (X - L i)} := by
        rw [S_def]; rintro _ ⟨j, rfl⟩; exact hσ_all i j
      exact convexHull_min hsub (convex_halfplane_ge σ (L (i + 1) - L i) (L i)) hO_mem
    have habs' : |σ * det2 (L (i + 1) - L i) (O - L i)| = dist (L i) (L (i + 1)) * r := by
      rw [abs_mul, hσ_abs, one_mul, habs]
    rwa [abs_of_nonneg hO_nn] at habs'
  let t : ZMod 4 → ℝ := fun i => dot2 (O - L i) (L (i + 1) - L i) / dist (L i) (L (i + 1))
  let s : ZMod 4 → ℝ := fun i => dot2 (O - L i) (L (i - 1) - L i) / dist (L (i - 1)) (L i)
  have hts_sum : ∀ i : ZMod 4, t i + s (i + 1) = dist (L i) (L (i + 1)) := by
    intro i
    have hpos : 0 < dist (L i) (L (i + 1)) := hlen_all i
    have hsub : (i + 1) - 1 = i := add_sub_cancel_right i 1
    dsimp only [t, s]
    rw [hsub, ← add_div]
    have hnum : dot2 (O - L i) (L (i + 1) - L i) + dot2 (O - L (i + 1)) (L i - L (i + 1)) =
        dist (L i) (L (i + 1)) ^ 2 := by
      rw [dist_sq_eq]; simp only [dot2, PiLp.sub_apply]; ring
    rw [hnum, sq, mul_div_cancel_right₀ _ hpos.ne']
  have hts_eq : ∀ i : ZMod 4, t i = s i := by
    intro i
    have hlen1 : 0 < dist (L (i - 1)) (L i) := hlen_prev i
    have hlen2 : 0 < dist (L i) (L (i + 1)) := hlen_all i
    let u₁ := (1 / dist (L (i - 1)) (L i)) • (L (i - 1) - L i)
    let u₂ := (1 / dist (L i) (L (i + 1))) • (L (i + 1) - L i)
    have hdet_u2_O : σ * det2 u₂ (O - L i) = r := by
      have hlin : det2 u₂ (O - L i) = (1 / dist (L i) (L (i + 1))) * det2 (L (i + 1) - L i) (O - L i) := by
        simp only [u₂, det2, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hlin, show σ * (1 / dist (L i) (L (i + 1)) * det2 (L (i + 1) - L i) (O - L i)) =
          (1 / dist (L i) (L (i + 1))) * (σ * det2 (L (i + 1) - L i) (O - L i)) by ring,
          hO_det i]
      field_simp [hlen2.ne']
    have hdet_O_u1 : σ * det2 (O - L i) u₁ = r := by
      have hshift : det2 (O - L i) (L (i - 1) - L i) = det2 (L i - L (i - 1)) (O - L (i - 1)) := by
        simp only [det2, PiLp.sub_apply]; ring
      have hlin : det2 (O - L i) u₁ = (1 / dist (L (i - 1)) (L i)) * det2 (L i - L (i - 1)) (O - L (i - 1)) := by
        rw [← hshift]; simp only [u₁, det2, PiLp.smul_apply, smul_eq_mul]; ring
      have hprev := hO_det (i - 1)
      rw [sub_add_cancel] at hprev
      rw [hlin, show σ * (1 / dist (L (i - 1)) (L i) * det2 (L i - L (i - 1)) (O - L (i - 1))) =
          (1 / dist (L (i - 1)) (L i)) * (σ * det2 (L i - L (i - 1)) (O - L (i - 1))) by ring,
          hprev]
      field_simp [hlen1.ne']
    have hD_ne : det2 u₂ u₁ ≠ 0 := by
      have hlin : det2 u₂ u₁ =
          (1 / (dist (L i) (L (i + 1)) * dist (L (i - 1)) (L i))) *
            det2 (L (i + 1) - L i) (L (i - 1) - L i) := by
        simp only [u₁, u₂, det2, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hlin]
      apply mul_ne_zero (by positivity)
      have hσpos : 0 < σ * det2 (L (i + 1) - L i) (L (i - 1) - L i) := by
        fin_cases i
        · exact hσE0
        · exact hσE1
        · exact hσE2
        · exact hσE3
      intro h0; rw [h0, mul_zero] at hσpos; linarith
    have hdet_eq : det2 u₂ (O - L i) = det2 (O - L i) u₁ :=
      mul_left_cancel₀ hσ_ne (hdet_u2_O.trans hdet_O_u1.symm)
    set α := det2 u₂ (O - L i) / det2 u₂ u₁
    have hO_eq : O - L i = α • u₁ + α • u₂ := eq_cramer_symm hD_ne hdet_eq
    have hu1_sq : dot2 u₁ u₁ = 1 := dot2_unit_vec (L (i - 1)) (L i) hlen1
    have hu2_sq : dot2 u₂ u₂ = 1 := by
      have hpos' : 0 < dist (L (i + 1)) (L i) := by rw [dist_comm]; exact hlen2
      have h := dot2_unit_vec (L (i + 1)) (L i) hpos'
      simpa only [u₂, dist_comm (L (i + 1)) (L i)] using h
    have ht_eq : t i = dot2 (O - L i) u₂ := by
      simp only [t, u₂, dot2, PiLp.smul_apply, smul_eq_mul]; ring
    have hs_eq : s i = dot2 (O - L i) u₁ := by
      simp only [s, u₁, dot2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [ht_eq, hs_eq, hO_eq]
    have hdot_u2 : dot2 (α • u₁ + α • u₂) u₂ = α * dot2 u₁ u₂ + α * dot2 u₂ u₂ := by
      simp only [dot2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hdot_u1 : dot2 (α • u₁ + α • u₂) u₁ = α * dot2 u₁ u₁ + α * dot2 u₁ u₂ := by
      simp only [dot2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hdot_u2, hdot_u1, hu1_sq, hu2_sq]; ring
  have h0 := hts_sum 0
  have h1 := hts_sum 1
  have h2 := hts_sum 2
  have h3 := hts_sum 3
  have e0 := hts_eq 0
  have e1 := hts_eq 1
  have e2 := hts_eq 2
  have e3 := hts_eq 3
  change t 0 + s 1 = dist (L 0) (L 1) at h0
  change t 1 + s 2 = dist (L 1) (L 2) at h1
  change t 2 + s 3 = dist (L 2) (L 3) at h2
  change t 3 + s 0 = dist (L 3) (L 0) at h3
  linarith only [h0, h1, h2, h3, e0, e1, e2, e3]

private lemma quad_convexHull_eq_union
    (L : ZMod 4 → EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (S_def : S = {L i | i : ZMod 4})
    (σ : ℝ)
    (hσD0 : 0 < σ * det2 (L 1 - L 0) (L 2 - L 0))
    (hσE0 : 0 < σ * det2 (L 1 - L 0) (L 3 - L 0))
    (hσD1 : 0 < σ * det2 (L 2 - L 1) (L 3 - L 1))
    (hσE3 : 0 < σ * det2 (L 0 - L 3) (L 2 - L 3)) :
    convexHull ℝ S =
      convexHull ℝ ({L 0, L 1, L 2} : Set (EuclideanSpace ℝ (Fin 2))) ∪
      convexHull ℝ ({L 0, L 2, L 3} : Set (EuclideanSpace ℝ (Fin 2))) := by
  apply Set.Subset.antisymm
  · have hS_eq4 : S = {L 0, L 1, L 2, L 3} := by
      rw [S_def]; ext x
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> tauto
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    rw [hS_eq4]
    let Q4 : Set (EuclideanSpace ℝ (Fin 2)) :=
      {X | ∃ c0 c1 c2 c3 : ℝ, 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧
        c0 + c1 + c2 + c3 = 1 ∧ X = c0 • L 0 + c1 • L 1 + c2 • L 2 + c3 • L 3}
    have hsub_Q4 : convexHull ℝ ({L 0, L 1, L 2, L 3} : Set _) ⊆ Q4 := by
      apply convexHull_min
      · intro X hX
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
        rcases hX with rfl | rfl | rfl | rfl
        · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · intro X hX Y hY s t hs ht hst
        rcases hX with ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hasum, rfl⟩
        rcases hY with ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hbsum, rfl⟩
        refine ⟨s * a0 + t * b0, s * a1 + t * b1, s * a2 + t * b2, s * a3 + t * b3,
          by positivity, by positivity, by positivity, by positivity,
          by linear_combination s * hasum + t * hbsum + hst, ?_⟩
        simp only [smul_add, smul_smul, add_smul]; abel
    intro X hX
    rcases hsub_Q4 hX with ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hcsum, rfl⟩
    set d1 := σ * det2 (L 1 - L 0) (L 2 - L 0)
    set d3 := σ * det2 (L 0 - L 3) (L 2 - L 3)
    have hd1_pos : 0 < d1 := hσD0
    have hd3_pos : 0 < d3 := hσE3
    have hd13_pos : 0 < d1 + d3 := add_pos hd1_pos hd3_pos
    set lam := (σ * det2 (L 1 - L 0) (L 3 - L 0)) / (d1 + d3)
    have hlam_pos : 0 < lam := div_pos hσE0 hd13_pos
    have h1mlam : 1 - lam = (σ * det2 (L 2 - L 1) (L 3 - L 1)) / (d1 + d3) := by
      have hden_ne : d1 + d3 ≠ 0 := hd13_pos.ne'
      have hnum : d1 + d3 - σ * det2 (L 1 - L 0) (L 3 - L 0) = σ * det2 (L 2 - L 1) (L 3 - L 1) := by
        simp only [d1, d3, det2, PiLp.sub_apply]; ring
      dsimp only [lam]
      rw [one_sub_div hden_ne, hnum]
    have h1mlam_pos : 0 < 1 - lam := by rw [h1mlam]; exact div_pos hσD1 hd13_pos
    have hdiag_eq : (d3 / (d1 + d3)) • L 1 + (d1 / (d1 + d3)) • L 3 = (1 - lam) • L 0 + lam • L 2 := by
      ext idx
      have hden_ne : d1 + d3 ≠ 0 := hd13_pos.ne'
      have hdet_id0 : d3 * L 1 0 + d1 * L 3 0 =
          (d1 + d3 - σ * det2 (L 1 - L 0) (L 3 - L 0)) * L 0 0 +
          (σ * det2 (L 1 - L 0) (L 3 - L 0)) * L 2 0 := by
        simp only [d1, d3, det2, PiLp.sub_apply]; ring
      have hdet_id1 : d3 * L 1 1 + d1 * L 3 1 =
          (d1 + d3 - σ * det2 (L 1 - L 0) (L 3 - L 0)) * L 0 1 +
          (σ * det2 (L 1 - L 0) (L 3 - L 0)) * L 2 1 := by
        simp only [d1, d3, det2, PiLp.sub_apply]; ring
      fin_cases idx
      · change (d3 / (d1 + d3)) * L 1 0 + (d1 / (d1 + d3)) * L 3 0 = (1 - lam) * L 0 0 + lam * L 2 0
        dsimp only [lam]
        field_simp [hden_ne]
        linarith only [hdet_id0]
      · change (d3 / (d1 + d3)) * L 1 1 + (d1 / (d1 + d3)) * L 3 1 = (1 - lam) * L 0 1 + lam * L 2 1
        dsimp only [lam]
        field_simp [hden_ne]
        linarith only [hdet_id1]
    rcases le_total (c3 * d3) (c1 * d1) with hle | hle
    · left
      have hL3 : L 3 = ((d1 + d3) / d1) • ((1 - lam) • L 0 + lam • L 2) - (d3 / d1) • L 1 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => ((d1 + d3) / d1) • v) hdiag_eq
        have hden_ne : d1 + d3 ≠ 0 := hd13_pos.ne'
        simp only [smul_add, smul_smul] at h
        have h1 : (d1 + d3) / d1 * (d3 / (d1 + d3)) = d3 / d1 := by field_simp [hden_ne, hd1_pos.ne']
        have h2 : (d1 + d3) / d1 * (d1 / (d1 + d3)) = 1 := by field_simp [hden_ne, hd1_pos.ne']
        rw [h1, h2, one_smul] at h
        simp only [smul_add, smul_smul]
        rw [← h]; abel
      set w0 := c0 + c3 * ((d1 + d3) / d1) * (1 - lam)
      set w1 := c1 - c3 * (d3 / d1)
      set w2 := c2 + c3 * ((d1 + d3) / d1) * lam
      have hw0 : 0 ≤ w0 := by dsimp only [w0]; positivity
      have hw1 : 0 ≤ w1 := by
        dsimp only [w1]
        have hle' : c3 * (d3 / d1) ≤ c1 := by
          rw [← mul_div_assoc, div_le_iff₀ hd1_pos]; exact hle
        exact sub_nonneg.mpr hle'
      have hw2 : 0 ≤ w2 := by dsimp only [w2]; positivity
      have hwsum : w0 + w1 + w2 = 1 := by
        rw [← hcsum]
        dsimp only [w0, w1, w2]
        field_simp [hd1_pos.ne']
        ring
      have hXeq : c0 • L 0 + c1 • L 1 + c2 • L 2 + c3 • L 3 = w0 • L 0 + w1 • L 1 + w2 • L 2 := by
        rw [hL3]
        ext idx; fin_cases idx <;>
        · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, w0, w1, w2]
          ring
      rw [hXeq]
      exact triple_combo_mem_convexHull (by simp) (by simp) (by simp) hw0 hw1 hw2 hwsum
    · right
      have hL1 : L 1 = ((d1 + d3) / d3) • ((1 - lam) • L 0 + lam • L 2) - (d1 / d3) • L 3 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => ((d1 + d3) / d3) • v) hdiag_eq
        have hden_ne : d1 + d3 ≠ 0 := hd13_pos.ne'
        simp only [smul_add, smul_smul] at h
        have h1 : (d1 + d3) / d3 * (d3 / (d1 + d3)) = 1 := by field_simp [hden_ne, hd3_pos.ne']
        have h2 : (d1 + d3) / d3 * (d1 / (d1 + d3)) = d1 / d3 := by field_simp [hden_ne, hd3_pos.ne']
        rw [h1, h2, one_smul] at h
        simp only [smul_add, smul_smul]
        rw [← h]; abel
      set w0 := c0 + c1 * ((d1 + d3) / d3) * (1 - lam)
      set w2 := c2 + c1 * ((d1 + d3) / d3) * lam
      set w3 := c3 - c1 * (d1 / d3)
      have hw0 : 0 ≤ w0 := by dsimp only [w0]; positivity
      have hw2 : 0 ≤ w2 := by dsimp only [w2]; positivity
      have hw3 : 0 ≤ w3 := by
        dsimp only [w3]
        have hle' : c1 * (d1 / d3) ≤ c3 := by
          rw [← mul_div_assoc, div_le_iff₀ hd3_pos]; exact hle
        exact sub_nonneg.mpr hle'
      have hwsum : w0 + w2 + w3 = 1 := by
        rw [← hcsum]
        dsimp only [w0, w2, w3]
        field_simp [hd3_pos.ne']
        ring
      have hXeq : c0 • L 0 + c1 • L 1 + c2 • L 2 + c3 • L 3 = w0 • L 0 + w2 • L 2 + w3 • L 3 := by
        rw [hL1]
        ext idx; fin_cases idx <;>
        · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, w0, w2, w3]
          ring
      rw [hXeq]
      exact triple_combo_mem_convexHull (by simp) (by simp) (by simp) hw0 hw2 hw3 hwsum
  · apply Set.union_subset
    · apply convexHull_mono
      intro x hx; rw [S_def]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · apply convexHull_mono
      intro x hx; rw [S_def]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩

private lemma quad_volume_eq
    (L : ZMod 4 → EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (S_def : S = {L i | i : ZMod 4})
    (σ : ℝ) (hσ_sq : σ ^ 2 = 1)
    (hσD0 : 0 < σ * det2 (L 1 - L 0) (L 2 - L 0))
    (hσE0 : 0 < σ * det2 (L 1 - L 0) (L 3 - L 0))
    (hσE1 : 0 < σ * det2 (L 2 - L 1) (L 0 - L 1))
    (hσD1 : 0 < σ * det2 (L 2 - L 1) (L 3 - L 1))
    (hσE3 : 0 < σ * det2 (L 0 - L 3) (L 2 - L 3)) :
    (volume (convexHull ℝ S)).toReal =
      (σ * det2 (L 2 - L 1) (L 0 - L 1) + σ * det2 (L 0 - L 3) (L 2 - L 3)) / 2 := by
  have hσ_ne : σ ≠ 0 := by intro h0; rw [h0] at hσ_sq; norm_num at hσ_sq
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ_sq]
    nlinarith only [this, abs_nonneg σ]
  have hD0_ne : det2 (L 1 - L 0) (L 2 - L 0) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hσD0; exact lt_irrefl 0 hσD0
  let T₁ := convexHull ℝ ({L 0, L 1, L 2} : Set (EuclideanSpace ℝ (Fin 2)))
  let T₂ := convexHull ℝ ({L 0, L 2, L 3} : Set (EuclideanSpace ℝ (Fin 2)))
  have hS_union : convexHull ℝ S = T₁ ∪ T₂ :=
    quad_convexHull_eq_union L S S_def σ hσD0 hσE0 hσD1 hσE3
  have hT2_meas : MeasurableSet T₂ :=
    ((by simp : ({L 0, L 2, L 3} : Set (EuclideanSpace ℝ (Fin 2))).Finite).isCompact_convexHull).measurableSet
  have hinter_null : volume (T₁ ∩ T₂) = 0 := by
    let lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      { toFun := fun v => det2 (L 2 - L 0) v
        map_add' := fun u v => by simp only [det2, PiLp.add_apply]; ring
        map_smul' := fun r v => by simp only [det2, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := AffineSubspace.mk' (L 0) (LinearMap.ker lin)
    have hH_ne : H ≠ ⊤ := by
      intro htop
      have h1 : L 1 ∈ H := by rw [htop]; trivial
      rw [AffineSubspace.mem_mk'] at h1
      simp only [LinearMap.mem_ker, lin, LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub] at h1
      have hanti : det2 (L 1 - L 0) (L 2 - L 0) = -det2 (L 2 - L 0) (L 1 - L 0) := by
        simp only [det2]; ring
      rw [h1, neg_zero] at hanti
      exact hD0_ne hanti
    have hT1_le : T₁ ⊆ {X | σ * det2 (L 2 - L 0) (X - L 0) ≤ 0} := by
      apply convexHull_min
      · intro X hX
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
        rcases hX with rfl | rfl | rfl
        · simp [det2]
        · show σ * det2 (L 2 - L 0) (L 1 - L 0) ≤ 0
          have : det2 (L 2 - L 0) (L 1 - L 0) = -det2 (L 1 - L 0) (L 2 - L 0) := by simp only [det2]; ring
          rw [this]; linarith only [hσD0]
        · show σ * det2 (L 2 - L 0) (L 2 - L 0) ≤ 0
          have : det2 (L 2 - L 0) (L 2 - L 0) = 0 := by simp only [det2]; ring
          rw [this, mul_zero]
      · exact convex_halfplane_le σ (L 2 - L 0) (L 0)
    have hT2_ge : T₂ ⊆ {X | 0 ≤ σ * det2 (L 2 - L 0) (X - L 0)} := by
      apply convexHull_min
      · intro X hX
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
        rcases hX with rfl | rfl | rfl
        · simp [det2]
        · show 0 ≤ σ * det2 (L 2 - L 0) (L 2 - L 0)
          have : det2 (L 2 - L 0) (L 2 - L 0) = 0 := by simp only [det2]; ring
          rw [this, mul_zero]
        · show 0 ≤ σ * det2 (L 2 - L 0) (L 3 - L 0)
          have : det2 (L 2 - L 0) (L 3 - L 0) = det2 (L 0 - L 3) (L 2 - L 3) := by
            simp only [det2, PiLp.sub_apply]; ring
          rw [this]; exact hσE3.le
      · exact convex_halfplane_ge σ (L 2 - L 0) (L 0)
    have hsub : T₁ ∩ T₂ ⊆ (H : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro X ⟨h1, h2⟩
      have hle := hT1_le h1
      have hge := hT2_ge h2
      have h0 : σ * det2 (L 2 - L 0) (X - L 0) = 0 := le_antisymm hle hge
      have hd0 : det2 (L 2 - L 0) (X - L 0) = 0 := (mul_eq_zero.mp h0).resolve_left hσ_ne
      rw [SetLike.mem_coe, AffineSubspace.mem_mk']
      exact hd0
    exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume H hH_ne)
  have hvol_add : volume (convexHull ℝ S) = volume T₁ + volume T₂ := by
    rw [hS_union]
    have h := measure_union_add_inter (μ := volume) T₁ hT2_meas
    rw [hinter_null, add_zero] at h
    exact h
  have hvol1 : volume T₁ = ENNReal.ofReal (|det2 (L 1 - L 0) (L 2 - L 0)| / 2) :=
    volume_triangle (L 0) (L 1) (L 2)
  have hvol2 : volume T₂ = ENNReal.ofReal (|det2 (L 2 - L 0) (L 3 - L 0)| / 2) :=
    volume_triangle (L 0) (L 2) (L 3)
  have h1eq : |det2 (L 1 - L 0) (L 2 - L 0)| = σ * det2 (L 2 - L 1) (L 0 - L 1) := by
    have hshift : det2 (L 1 - L 0) (L 2 - L 0) = det2 (L 2 - L 1) (L 0 - L 1) := by
      simp only [det2, PiLp.sub_apply]; ring
    rw [hshift]
    calc |det2 (L 2 - L 1) (L 0 - L 1)|
        = |σ| * |det2 (L 2 - L 1) (L 0 - L 1)| := by rw [hσ_abs, one_mul]
      _ = |σ * det2 (L 2 - L 1) (L 0 - L 1)| := (abs_mul _ _).symm
      _ = σ * det2 (L 2 - L 1) (L 0 - L 1) := abs_of_pos hσE1
  have h2eq : |det2 (L 2 - L 0) (L 3 - L 0)| = σ * det2 (L 0 - L 3) (L 2 - L 3) := by
    have hshift : det2 (L 2 - L 0) (L 3 - L 0) = det2 (L 0 - L 3) (L 2 - L 3) := by
      simp only [det2, PiLp.sub_apply]; ring
    rw [hshift]
    calc |det2 (L 0 - L 3) (L 2 - L 3)|
        = |σ| * |det2 (L 0 - L 3) (L 2 - L 3)| := by rw [hσ_abs, one_mul]
      _ = |σ * det2 (L 0 - L 3) (L 2 - L 3)| := (abs_mul _ _).symm
      _ = σ * det2 (L 0 - L 3) (L 2 - L 3) := abs_of_pos hσE3
  have hnn1 : 0 ≤ σ * det2 (L 2 - L 1) (L 0 - L 1) / 2 := div_nonneg hσE1.le (by norm_num)
  have hnn2 : 0 ≤ σ * det2 (L 0 - L 3) (L 2 - L 3) / 2 := div_nonneg hσE3.le (by norm_num)
  rw [hvol_add, hvol1, hvol2, h1eq, h2eq,
      ← ENNReal.ofReal_add hnn1 hnn2,
      ENNReal.toReal_ofReal (add_nonneg hnn1 hnn2)]
  ring

private lemma cospherical_of_bretschneider
    (L : ZMod 4 → EuclideanSpace ℝ (Fin 2)) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (S_def : S = {L i | i : ZMod 4})
    (hlens : dist (L 0) (L 1) > 0 ∧ dist (L 1) (L 2) > 0 ∧ dist (L 2) (L 3) > 0 ∧ dist (L 3) (L 0) > 0)
    (σ : ℝ) (hσ_sq : σ ^ 2 = 1)
    (hσE1 : 0 < σ * det2 (L 2 - L 1) (L 0 - L 1))
    (hpitot : dist (L 0) (L 1) + dist (L 2) (L 3) = dist (L 1) (L 2) + dist (L 3) (L 0))
    (harea_eq : (σ * det2 (L 2 - L 1) (L 0 - L 1) + σ * det2 (L 0 - L 3) (L 2 - L 3)) / 2 =
      Real.sqrt (dist (L 0) (L 1) * dist (L 1) (L 2) * dist (L 2) (L 3) * dist (L 3) (L 0))) :
    Cospherical S := by
  set a := dist (L 0) (L 1)
  set b := dist (L 1) (L 2)
  set c := dist (L 2) (L 3)
  set d := dist (L 3) (L 0)
  have ha_pos : 0 < a := hlens.1
  have hb_pos : 0 < b := hlens.2.1
  have hc_pos : 0 < c := hlens.2.2.1
  have hd_pos : 0 < d := hlens.2.2.2
  set s1 := σ * det2 (L 2 - L 1) (L 0 - L 1) / (a * b)
  set c1 := dot2 (L 0 - L 1) (L 2 - L 1) / (a * b)
  set s3 := σ * det2 (L 0 - L 3) (L 2 - L 3) / (c * d)
  set c3 := dot2 (L 2 - L 3) (L 0 - L 3) / (c * d)
  have hs1_pos : 0 < s1 := div_pos hσE1 (mul_pos ha_pos hb_pos)
  have hsc1 : s1 ^ 2 + c1 ^ 2 = 1 := by
    dsimp only [s1, c1]
    have ha2 : (L 0 0 - L 1 0) ^ 2 + (L 0 1 - L 1 1) ^ 2 = a ^ 2 := (dist_sq_eq (L 0) (L 1)).symm
    have hb2 : (L 2 0 - L 1 0) ^ 2 + (L 2 1 - L 1 1) ^ 2 = b ^ 2 := by
      have := dist_sq_eq (L 1) (L 2); linarith only [this]
    have hab_ne : a * b ≠ 0 := (mul_pos ha_pos hb_pos).ne'
    field_simp [hab_ne]
    have hlag : (det2 (L 2 - L 1) (L 0 - L 1)) ^ 2 + (dot2 (L 0 - L 1) (L 2 - L 1)) ^ 2 =
        ((L 0 0 - L 1 0) ^ 2 + (L 0 1 - L 1 1) ^ 2) *
        ((L 2 0 - L 1 0) ^ 2 + (L 2 1 - L 1 1) ^ 2) := by
      simp only [det2, dot2, PiLp.sub_apply]; ring
    rw [ha2, hb2] at hlag
    rw [hσ_sq, one_mul]
    exact hlag
  have hsc3 : s3 ^ 2 + c3 ^ 2 = 1 := by
    dsimp only [s3, c3]
    have hc2 : (L 2 0 - L 3 0) ^ 2 + (L 2 1 - L 3 1) ^ 2 = c ^ 2 := (dist_sq_eq (L 2) (L 3)).symm
    have hd2 : (L 0 0 - L 3 0) ^ 2 + (L 0 1 - L 3 1) ^ 2 = d ^ 2 := by
      have := dist_sq_eq (L 3) (L 0); linarith only [this]
    have hcd_ne : c * d ≠ 0 := (mul_pos hc_pos hd_pos).ne'
    field_simp [hcd_ne]
    have hlag : (det2 (L 0 - L 3) (L 2 - L 3)) ^ 2 + (dot2 (L 2 - L 3) (L 0 - L 3)) ^ 2 =
        ((L 2 0 - L 3 0) ^ 2 + (L 2 1 - L 3 1) ^ 2) *
        ((L 0 0 - L 3 0) ^ 2 + (L 0 1 - L 3 1) ^ 2) := by
      simp only [det2, dot2, PiLp.sub_apply]; ring
    rw [hc2, hd2] at hlag
    rw [hσ_sq, one_mul]
    exact hlag
  have hcos_eq : a * b * c1 - c * d * c3 = a * b - c * d := by
    have hdiag1 : dist (L 0) (L 2) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b * c1) := by
      have hab_ne : a * b ≠ 0 := (mul_pos ha_pos hb_pos).ne'
      have hdot : a * b * c1 = dot2 (L 0 - L 1) (L 2 - L 1) := by
        dsimp only [c1]; field_simp [hab_ne]
      rw [hdot, dist_sq_eq (L 0) (L 2)]
      have ha2 : a ^ 2 = (L 0 0 - L 1 0) ^ 2 + (L 0 1 - L 1 1) ^ 2 := dist_sq_eq (L 0) (L 1)
      have hb2 : b ^ 2 = (L 1 0 - L 2 0) ^ 2 + (L 1 1 - L 2 1) ^ 2 := dist_sq_eq (L 1) (L 2)
      rw [ha2, hb2]; simp only [dot2, PiLp.sub_apply]; ring
    have hdiag2 : dist (L 0) (L 2) ^ 2 = c ^ 2 + d ^ 2 - 2 * (c * d * c3) := by
      have hcd_ne : c * d ≠ 0 := (mul_pos hc_pos hd_pos).ne'
      have hdot : c * d * c3 = dot2 (L 2 - L 3) (L 0 - L 3) := by
        dsimp only [c3]; field_simp [hcd_ne]
      rw [hdot, dist_sq_eq (L 0) (L 2)]
      have hc2 : c ^ 2 = (L 2 0 - L 3 0) ^ 2 + (L 2 1 - L 3 1) ^ 2 := dist_sq_eq (L 2) (L 3)
      have hd2 : d ^ 2 = (L 3 0 - L 0 0) ^ 2 + (L 3 1 - L 0 1) ^ 2 := dist_sq_eq (L 3) (L 0)
      rw [hc2, hd2]; simp only [dot2, PiLp.sub_apply]; ring
    have hpitot_sq : (a - b) ^ 2 = (d - c) ^ 2 := by
      have : a - b = d - c := by linarith only [hpitot]
      rw [this]
    linarith only [hdiag1, hdiag2, hpitot_sq]
  have harea_sq : (a * b * s1 + c * d * s3) ^ 2 = 4 * a * b * c * d := by
    have hab_ne : a * b ≠ 0 := (mul_pos ha_pos hb_pos).ne'
    have hcd_ne : c * d ≠ 0 := (mul_pos hc_pos hd_pos).ne'
    have hs1' : a * b * s1 = σ * det2 (L 2 - L 1) (L 0 - L 1) := by
      dsimp only [s1]; field_simp [hab_ne]
    have hs3' : c * d * s3 = σ * det2 (L 0 - L 3) (L 2 - L 3) := by
      dsimp only [s3]; field_simp [hcd_ne]
    have hK : (a * b * s1 + c * d * s3) / 2 = Real.sqrt (a * b * c * d) := by
      rw [hs1', hs3', harea_eq]
    have hsq : ((a * b * s1 + c * d * s3) / 2) ^ 2 = a * b * c * d := by
      rw [hK, Real.sq_sqrt (by positivity)]
    linarith only [hsq]
  have hbret : s1 * s3 - c1 * c3 = 1 := by
    have hid : (a * b * s1 + c * d * s3) ^ 2 + (a * b * c1 - c * d * c3) ^ 2 =
        a ^ 2 * b ^ 2 * (s1 ^ 2 + c1 ^ 2) + c ^ 2 * d ^ 2 * (s3 ^ 2 + c3 ^ 2) +
        2 * (a * b * c * d) * (s1 * s3 - c1 * c3) := by ring
    rw [harea_sq, hcos_eq, hsc1, hsc3] at hid
    have habcd_pos : 0 < a * b * c * d := by positivity
    nlinarith only [hid, habcd_pos]
  have hs13 : s1 = s3 ∧ c1 = -c3 := by
    have hzero : (s1 - s3) ^ 2 + (c1 + c3) ^ 2 = 0 := by
      have : (s1 - s3) ^ 2 + (c1 + c3) ^ 2 = (s1 ^ 2 + c1 ^ 2) + (s3 ^ 2 + c3 ^ 2) - 2 * (s1 * s3 - c1 * c3) := by
        ring
      linarith only [this, hsc1, hsc3, hbret]
    constructor <;> nlinarith only [hzero, sq_nonneg (s1 - s3), sq_nonneg (c1 + c3)]
  let eVec : EuclideanSpace ℝ (Fin 2) := L 2 - L 0
  let nVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-eVec 1, eVec 0]
  set h : ℝ := -(σ * c1) / (2 * s1)
  let Oc : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (L 0 + L 2) + h • nVec
  have hdist_diff : ∀ X : EuclideanSpace ℝ (Fin 2),
      dist X Oc ^ 2 - dist (L 0) Oc ^ 2 =
        dot2 (X - L 0) (X - L 2) - 2 * h * det2 (L 2 - L 0) (X - L 0) := by
    intro X
    rw [dist_sq_eq X Oc, dist_sq_eq (L 0) Oc]
    simp only [Oc, nVec, eVec, dot2, det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hdist2 : dist (L 2) Oc = dist (L 0) Oc := by
    have hsq := hdist_diff (L 2)
    have hdot0 : dot2 (L 2 - L 0) (L 2 - L 2) = 0 := by simp [dot2]
    have hdet0 : det2 (L 2 - L 0) (L 2 - L 0) = 0 := by simp only [det2]; ring
    rw [hdot0, hdet0, mul_zero, sub_zero] at hsq
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_eq_zero.mp hsq)
  have hdist1 : dist (L 1) Oc = dist (L 0) Oc := by
    have hsq := hdist_diff (L 1)
    have hab_ne : a * b ≠ 0 := (mul_pos ha_pos hb_pos).ne'
    have hdot1 : dot2 (L 1 - L 0) (L 1 - L 2) = a * b * c1 := by
      have : a * b * c1 = dot2 (L 0 - L 1) (L 2 - L 1) := by dsimp only [c1]; field_simp [hab_ne]
      rw [this]; simp only [dot2, PiLp.sub_apply]; ring
    have hdet1 : det2 (L 2 - L 0) (L 1 - L 0) = -(σ * (a * b * s1)) := by
      have hs1' : a * b * s1 = σ * det2 (L 2 - L 1) (L 0 - L 1) := by dsimp only [s1]; field_simp [hab_ne]
      have hshift : det2 (L 2 - L 0) (L 1 - L 0) = -det2 (L 2 - L 1) (L 0 - L 1) := by
        simp only [det2, PiLp.sub_apply]; ring
      rw [hs1', hshift]
      calc -det2 (L 2 - L 1) (L 0 - L 1) = -(σ ^ 2 * det2 (L 2 - L 1) (L 0 - L 1)) := by rw [hσ_sq, one_mul]
        _ = -(σ * (σ * det2 (L 2 - L 1) (L 0 - L 1))) := by ring
    rw [hdot1, hdet1] at hsq
    have hcancel : a * b * c1 - 2 * h * -(σ * (a * b * s1)) = 0 := by
      dsimp only [h]
      field_simp [hs1_pos.ne']
      linear_combination -(a * b * c1) * hσ_sq
    rw [hcancel] at hsq
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_eq_zero.mp hsq)
  have hdist3 : dist (L 3) Oc = dist (L 0) Oc := by
    have hsq := hdist_diff (L 3)
    have hcd_ne : c * d ≠ 0 := (mul_pos hc_pos hd_pos).ne'
    have hdot3 : dot2 (L 3 - L 0) (L 3 - L 2) = -(c * d * c1) := by
      have : c * d * c3 = dot2 (L 2 - L 3) (L 0 - L 3) := by dsimp only [c3]; field_simp [hcd_ne]
      have h1 : dot2 (L 3 - L 0) (L 3 - L 2) = dot2 (L 2 - L 3) (L 0 - L 3) := by
        simp only [dot2, PiLp.sub_apply]; ring
      rw [h1, ← this, hs13.2]; ring
    have hdet3 : det2 (L 2 - L 0) (L 3 - L 0) = σ * (c * d * s1) := by
      have hs3' : c * d * s3 = σ * det2 (L 0 - L 3) (L 2 - L 3) := by dsimp only [s3]; field_simp [hcd_ne]
      have hshift : det2 (L 2 - L 0) (L 3 - L 0) = det2 (L 0 - L 3) (L 2 - L 3) := by
        simp only [det2, PiLp.sub_apply]; ring
      rw [hs13.1, hs3', hshift]
      calc det2 (L 0 - L 3) (L 2 - L 3) = σ ^ 2 * det2 (L 0 - L 3) (L 2 - L 3) := by rw [hσ_sq, one_mul]
        _ = σ * (σ * det2 (L 0 - L 3) (L 2 - L 3)) := by ring
    rw [hdot3, hdet3] at hsq
    have hcancel : -(c * d * c1) - 2 * h * (σ * (c * d * s1)) = 0 := by
      dsimp only [h]
      field_simp [hs1_pos.ne']
      linear_combination (c * d * c1) * hσ_sq
    rw [hcancel] at hsq
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_eq_zero.mp hsq)
  refine ⟨Oc, dist (L 0) Oc, ?_⟩
  rw [S_def]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · rfl
  · exact hdist1
  · exact hdist2
  · exact hdist3

theorem putnam_1970_b6 (L : ZMod 4 → (EuclideanSpace ℝ (Fin 2)))
(S : Set (EuclideanSpace ℝ (Fin 2)))
(S_def : S = {L i | i : ZMod 4})
(hSquad : S.ncard = 4 ∧ ∀ s ⊆ S, s.ncard = 3 → ¬ Collinear ℝ s)
(hlens : dist (L 0) (L 1) > 0 ∧ dist (L 1) (L 2) > 0 ∧ dist (L 2) (L 3) > 0 ∧ dist (L 3) (L 0) > 0)
(horder : ∀ i : ZMod 4, segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ S) = ∅)
(hcircum : ∃ (O: EuclideanSpace ℝ (Fin 2)) (r : ℝ), O ∈ convexHull ℝ S ∧ r > 0 ∧ ∀ i : ZMod 4,
∃! I : EuclideanSpace ℝ (Fin 2), Collinear ℝ {I, L i, L (i + 1)} ∧ dist O I = r)
(harea : (MeasureTheory.volume (convexHull ℝ S)).toReal =
Real.sqrt (dist (L 0) (L 1) * dist (L 1) (L 2) * dist (L 2) (L 3) * dist (L 3) (L 0)))
: Cospherical S := by
  -- Step 1: L is injective and no 3 vertices are collinear
  have hS_eq_img : S = ((Finset.univ.image L : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
    rw [S_def]; ext x; simp
  have hL_inj : Function.Injective L := by
    have hcard_img : (Finset.univ.image L).card = 4 := by
      have h1 : S.ncard = (Finset.univ.image L).card := by
        rw [hS_eq_img, Set.ncard_coe_finset]
      omega
    have hcard_eq : (Finset.univ.image L).card = (Finset.univ : Finset (ZMod 4)).card := by
      rw [hcard_img]; decide
    have hinjOn := Finset.injOn_of_card_image_eq hcard_eq
    intro i j hij
    exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hnoncol : ∀ i j k : ZMod 4, i ≠ j → j ≠ k → k ≠ i →
      ¬Collinear ℝ ({L i, L j, L k} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro i j k hij hjk hki
    apply hSquad.2 {L i, L j, L k}
    · intro x hx
      rw [S_def]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨i, rfl⟩
      · exact ⟨j, rfl⟩
      · exact ⟨k, rfl⟩
    · have h1 : L i ≠ L j := fun h => hij (hL_inj h)
      have h2 : L j ≠ L k := fun h => hjk (hL_inj h)
      have h3 : L i ≠ L k := fun h => hki.symm (hL_inj h)
      have hfin : ({L i, L j, L k} : Set (EuclideanSpace ℝ (Fin 2))) =
          (({L i, L j, L k} : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
        ext x; simp
      rw [hfin, Set.ncard_coe_finset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
      · simp [h2]
      · simp [h1, h3]
  -- Step 2: Uniform orientation sign σ across all 4 edges
  have horder' : ∀ i : ZMod 4, segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ {L j | j : ZMod 4}) = ∅ := by
    rw [← S_def]; exact horder
  have hss : ∀ i : ZMod 4,
      0 < det2 (L (i + 1) - L i) (L (i + 2) - L i) * det2 (L (i + 1) - L i) (L (i + 3) - L i) :=
    same_side_zmod4 L hnoncol horder'
  have hDE_shift : ∀ i : ZMod 4,
      det2 (L (i + 2) - L (i + 1)) (L i - L (i + 1)) = det2 (L (i + 1) - L i) (L (i + 2) - L i) := by
    intro i; simp only [det2, PiLp.sub_apply]; ring
  set D0 := det2 (L 1 - L 0) (L 2 - L 0)
  have hD0_ne : D0 ≠ 0 :=
    det2_ne_zero_of_not_collinear (hnoncol 0 1 2 (by decide) (by decide) (by decide))
  set σ : ℝ := if 0 < D0 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by
    dsimp only [σ]; split_ifs <;> norm_num
  have hσD0 : 0 < σ * det2 (L 1 - L 0) (L 2 - L 0) := by
    dsimp only [σ, D0]
    split_ifs with h
    · linarith
    · have hlt : det2 (L 1 - L 0) (L 2 - L 0) < 0 := lt_of_le_of_ne (not_lt.mp h) hD0_ne
      linarith
  have hσE0 : 0 < σ * det2 (L 1 - L 0) (L 3 - L 0) := by
    have h0 := hss 0
    have h1 : (0 + 1 : ZMod 4) = 1 := rfl
    have h2 : (0 + 2 : ZMod 4) = 2 := rfl
    have h3 : (0 + 3 : ZMod 4) = 3 := rfl
    rw [h1, h2, h3] at h0
    have hprod : (σ * det2 (L 1 - L 0) (L 2 - L 0)) * (σ * det2 (L 1 - L 0) (L 3 - L 0)) =
        det2 (L 1 - L 0) (L 2 - L 0) * det2 (L 1 - L 0) (L 3 - L 0) := by
      calc _ = σ ^ 2 * (det2 (L 1 - L 0) (L 2 - L 0) * det2 (L 1 - L 0) (L 3 - L 0)) := by ring
        _ = _ := by rw [hσ_sq, one_mul]
    nlinarith
  have hσE1 : 0 < σ * det2 (L 2 - L 1) (L 0 - L 1) := by
    have h := hDE_shift 0
    have h1 : (0 + 1 : ZMod 4) = 1 := rfl
    have h2 : (0 + 2 : ZMod 4) = 2 := rfl
    rw [h1, h2] at h; rw [h]; exact hσD0
  have hσD1 : 0 < σ * det2 (L 2 - L 1) (L 3 - L 1) := by
    have h1 := hss 1
    have ha : (1 + 1 : ZMod 4) = 2 := rfl
    have hb : (1 + 2 : ZMod 4) = 3 := rfl
    have hc : (1 + 3 : ZMod 4) = 0 := rfl
    rw [ha, hb, hc] at h1
    have hprod : (σ * det2 (L 2 - L 1) (L 3 - L 1)) * (σ * det2 (L 2 - L 1) (L 0 - L 1)) =
        det2 (L 2 - L 1) (L 3 - L 1) * det2 (L 2 - L 1) (L 0 - L 1) := by
      calc _ = σ ^ 2 * (det2 (L 2 - L 1) (L 3 - L 1) * det2 (L 2 - L 1) (L 0 - L 1)) := by ring
        _ = _ := by rw [hσ_sq, one_mul]
    nlinarith
  have hσE2 : 0 < σ * det2 (L 3 - L 2) (L 1 - L 2) := by
    have h := hDE_shift 1
    have h1 : (1 + 1 : ZMod 4) = 2 := rfl
    have h2 : (1 + 2 : ZMod 4) = 3 := rfl
    rw [h1, h2] at h; rw [h]; exact hσD1
  have hσD2 : 0 < σ * det2 (L 3 - L 2) (L 0 - L 2) := by
    have h2 := hss 2
    have ha : (2 + 1 : ZMod 4) = 3 := rfl
    have hb : (2 + 2 : ZMod 4) = 0 := rfl
    have hc : (2 + 3 : ZMod 4) = 1 := rfl
    rw [ha, hb, hc] at h2
    have hprod : (σ * det2 (L 3 - L 2) (L 0 - L 2)) * (σ * det2 (L 3 - L 2) (L 1 - L 2)) =
        det2 (L 3 - L 2) (L 0 - L 2) * det2 (L 3 - L 2) (L 1 - L 2) := by
      calc _ = σ ^ 2 * (det2 (L 3 - L 2) (L 0 - L 2) * det2 (L 3 - L 2) (L 1 - L 2)) := by ring
        _ = _ := by rw [hσ_sq, one_mul]
    nlinarith
  have hσE3 : 0 < σ * det2 (L 0 - L 3) (L 2 - L 3) := by
    have h := hDE_shift 2
    have h1 : (2 + 1 : ZMod 4) = 3 := rfl
    have h2 : (2 + 2 : ZMod 4) = 0 := rfl
    rw [h1, h2] at h; rw [h]; exact hσD2
  have hσD3 : 0 < σ * det2 (L 0 - L 3) (L 1 - L 3) := by
    have h := hDE_shift 3
    have h1 : (3 + 1 : ZMod 4) = 0 := rfl
    have h2 : (3 + 2 : ZMod 4) = 1 := rfl
    rw [h1, h2] at h
    have hsym : det2 (L 0 - L 3) (L 1 - L 3) = det2 (L 1 - L 0) (L 3 - L 0) := by
      simp only [det2, PiLp.sub_apply]; ring
    rw [hsym]; exact hσE0
  have hσ_all : ∀ i j : ZMod 4, 0 ≤ σ * det2 (L (i + 1) - L i) (L j - L i) := by
    intro i j
    by_cases hji : j = i
    · subst hji; simp [det2]
    · by_cases hji1 : j = i + 1
      · subst hji1
        have h0 : det2 (L (i + 1) - L i) (L (i + 1) - L i) = 0 := by simp only [det2]; ring
        rw [h0, mul_zero]
      · fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl hji | exact absurd rfl hji1
          | exact hσD0.le | exact hσE0.le | exact hσD1.le | exact hσE1.le
          | exact hσD2.le | exact hσE2.le | exact hσD3.le | exact hσE3.le
  have hpitot : dist (L 0) (L 1) + dist (L 2) (L 3) = dist (L 1) (L 2) + dist (L 3) (L 0) :=
    pitot_of_inscribed L S S_def hL_inj hlens σ hσ_sq hσE0 hσE1 hσE2 hσE3 hσ_all hcircum
  have hvol_S : (volume (convexHull ℝ S)).toReal =
      (σ * det2 (L 2 - L 1) (L 0 - L 1) + σ * det2 (L 0 - L 3) (L 2 - L 3)) / 2 :=
    quad_volume_eq L S S_def σ hσ_sq hσD0 hσE0 hσE1 hσD1 hσE3
  exact cospherical_of_bretschneider L S S_def hlens σ hσ_sq hσE1 hpitot (hvol_S.symm.trans harea)
