import Mathlib

open Set Function Filter Topology

theorem putnam_1964_b6 (D : Set (EuclideanSpace ℝ (Fin 2)))
    (hD : D = {v : EuclideanSpace ℝ (Fin 2) | dist 0 v ≤ 1})
    (cong : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) → Prop)
    (hcong : ∀ A B, cong A B ↔ ∃ f : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)), B = f '' A ∧ ∀ v w : EuclideanSpace ℝ (Fin 2), dist v w = dist (f v) (f w))
    : (¬∃ A B : Set (EuclideanSpace ℝ (Fin 2)), cong A B ∧ A ∩ B = ∅ ∧ A ∪ B = D) := by
  rintro ⟨A, B, hAB, hdisj, hunion⟩
  obtain ⟨f, hB, hf⟩ := (hcong A B).mp hAB
  have hmemD : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ D ↔ ‖x‖ ≤ 1 := by
    intro x
    rw [hD]
    simp [dist_zero_left]
  have h0D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ D := by
    rw [hmemD]
    simp
  have hAD : A ⊆ D := by
    intro x hx
    rw [← hunion]
    exact Or.inl hx
  have hBD : B ⊆ D := by
    intro x hx
    rw [← hunion]
    exact Or.inr hx
  set o' : EuclideanSpace ℝ (Fin 2) := f 0
  by_cases ho' : o' = 0
  · have h0U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A ∪ B := by
      rw [hunion]
      exact h0D
    rcases h0U with h0A | h0B
    · have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B := by
        rw [hB]
        exact ⟨0, h0A, ho'⟩
      have : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A ∩ B := ⟨h0A, h0B⟩
      rw [hdisj] at this
      exact this
    · rw [hB] at h0B
      obtain ⟨a, haA, hfa⟩ := h0B
      have hda : dist a 0 = 0 := by
        rw [hf a 0, hfa]
        change dist 0 o' = 0
        rw [ho', dist_self]
      have ha0 : a = 0 := dist_eq_zero.mp hda
      rw [ha0] at haA
      have h0B' : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B := by
        rw [hB]
        exact ⟨0, haA, ho'⟩
      have : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A ∩ B := ⟨haA, h0B'⟩
      rw [hdisj] at this
      exact this
  · have ho'_norm : 0 < ‖o'‖ := norm_pos_iff.mpr ho'
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(o' 1), o' 0]
    have hw_norm_sq : ‖w‖ ^ 2 = ‖o'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [w]
      ring
    have hw_norm : ‖w‖ = ‖o'‖ := by
      nlinarith [norm_nonneg w, norm_nonneg o']
    have hw_inner : inner ℝ o' w = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [w]
      ring
    let v : EuclideanSpace ℝ (Fin 2) := (‖o'‖⁻¹) • w
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg o')), hw_norm,
        inv_mul_cancel₀ (ne_of_gt ho'_norm)]
    have hv_inner : inner ℝ o' v = 0 := by
      rw [inner_smul_right, hw_inner, mul_zero]
    have hmemA : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → inner ℝ o' u = 0 → u ∈ A := by
      intro u hu_norm hu_inner
      have huD : u ∈ D := by
        rw [hmemD, hu_norm]
      have huU : u ∈ A ∪ B := by
        rw [hunion]
        exact huD
      rcases huU with huA | huB
      · exact huA
      · exfalso
        rw [hB] at huB
        obtain ⟨a, haA, rfl⟩ := huB
        have ha_norm : ‖a‖ ≤ 1 := (hmemD a).mp (hAD haA)
        have hdist : dist o' (f a) ≤ 1 := by
          have : dist o' (f a) = dist 0 a := (hf 0 a).symm
          rw [this, dist_zero_left]
          exact ha_norm
        have hsq : ‖o' - f a‖ ^ 2 = ‖o'‖ ^ 2 + 1 := by
          rw [norm_sub_sq_real, hu_inner, hu_norm]
          ring
        have hdist_eq : ‖o' - f a‖ = dist o' (f a) := (dist_eq_norm o' (f a)).symm
        rw [hdist_eq] at hsq
        nlinarith [hdist, dist_nonneg (x := o') (y := f a), ho'_norm]
    have hvA : v ∈ A := hmemA v hv_norm hv_inner
    have hnvA : -v ∈ A := hmemA (-v) (by rw [norm_neg, hv_norm]) (by rw [inner_neg_right, hv_inner, neg_zero])
    set p : EuclideanSpace ℝ (Fin 2) := f v
    set q : EuclideanSpace ℝ (Fin 2) := f (-v)
    have hp_norm : ‖p‖ ≤ 1 := (hmemD p).mp (hBD (by rw [hB]; exact ⟨v, hvA, rfl⟩))
    have hq_norm : ‖q‖ ≤ 1 := (hmemD q).mp (hBD (by rw [hB]; exact ⟨-v, hnvA, rfl⟩))
    have hpq_dist : ‖p - q‖ = 2 := by
      rw [← dist_eq_norm, ← hf v (-v), dist_eq_norm]
      have : v - -v = (2 : ℝ) • v := by module
      rw [this, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hv_norm, mul_one]
    have hpara1 : ‖p + q‖ ^ 2 + ‖p - q‖ ^ 2 = 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    have hpq_zero : p + q = 0 := by
      have : ‖p + q‖ ^ 2 ≤ 0 := by
        nlinarith [hp_norm, hq_norm, norm_nonneg p, norm_nonneg q, hpq_dist, hpara1]
      have h0 : ‖p + q‖ = 0 := by nlinarith [norm_nonneg (p + q)]
      exact norm_eq_zero.mp h0
    have hq_eq : q = -p := eq_neg_of_add_eq_zero_right hpq_zero
    have hp_sq : ‖p‖ ^ 2 = 1 := by
      have : ‖p + q‖ = 0 := by rw [hpq_zero, norm_zero]
      nlinarith [hp_norm, hq_norm, norm_nonneg p, norm_nonneg q, hpq_dist, hpara1, this]
    have ho'p : ‖o' - p‖ = 1 := by
      rw [← dist_eq_norm, ← hf 0 v, dist_zero_left, hv_norm]
    have ho'np : ‖o' + p‖ = 1 := by
      have : o' + p = o' - q := by rw [hq_eq, sub_neg_eq_add]
      rw [this, ← dist_eq_norm, ← hf 0 (-v), dist_zero_left, norm_neg, hv_norm]
    have hpara2 : ‖o' + p‖ ^ 2 + ‖o' - p‖ ^ 2 = 2 * ‖o'‖ ^ 2 + 2 * ‖p‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    nlinarith [ho'_norm, hp_sq, ho'p, ho'np, hpara2]
