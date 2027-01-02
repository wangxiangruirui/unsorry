import Mathlib

open scoped Real

private def toC (v : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨v 0, v 1⟩

private def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma toC_norm (v : EuclideanSpace ℝ (Fin 2)) : ‖toC v‖ = ‖v‖ := by
  have h1 : ‖toC v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [toC]; ring
  have h2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (toC v), norm_nonneg v]

private lemma toC_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : toC v ≠ 0 := by
  intro h0
  have := toC_norm v
  rw [h0, norm_zero] at this
  exact hv (norm_eq_zero.mp this.symm)

private lemma toC_div_re_im {u v : EuclideanSpace ℝ (Fin 2)} (_hu : u ≠ 0) :
    (toC v / toC u).re = inner ℝ u v / ‖u‖ ^ 2 ∧
    (toC v / toC u).im = det2 u v / ‖u‖ ^ 2 := by
  have hnsq : Complex.normSq (toC u) = ‖u‖ ^ 2 := by
    rw [← Complex.sq_norm, toC_norm]
  have hinner : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  constructor
  · rw [Complex.div_re, hnsq, hinner]; simp [toC]; ring
  · rw [Complex.div_im, hnsq, det2]; simp [toC]; ring

private lemma inner_and_det2_of_arg {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0) :
    inner ℝ u v = ‖u‖ * ‖v‖ * Real.cos (Complex.arg (toC v / toC u)) ∧
    det2 u v = ‖u‖ * ‖v‖ * Real.sin (Complex.arg (toC v / toC u)) := by
  have hdiv_ne : toC v / toC u ≠ 0 := div_ne_zero (toC_ne_zero hv) (toC_ne_zero hu)
  have hnorm_div : ‖toC v / toC u‖ = ‖v‖ / ‖u‖ := by
    rw [norm_div, toC_norm, toC_norm]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hcos := Complex.cos_arg hdiv_ne
  have hsin := Complex.sin_arg (toC v / toC u)
  rw [hnorm_div, (toC_div_re_im hu).1] at hcos
  rw [hnorm_div, (toC_div_re_im hu).2] at hsin
  constructor
  · rw [hcos]; field_simp [ne_of_gt hu_pos]
  · rw [hsin]; field_simp [ne_of_gt hu_pos]

private lemma arg_pos_of_det2_pos {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0)
    (hdet : 0 < det2 u v) : 0 < Complex.arg (toC v / toC u) ∧ Complex.arg (toC v / toC u) < π := by
  have hsin : 0 < Real.sin (Complex.arg (toC v / toC u)) := by
    have h := (inner_and_det2_of_arg hu hv).2
    have hpos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)
    nlinarith
  have hrange := Complex.arg_mem_Ioc (toC v / toC u)
  constructor
  · by_contra hle
    push_neg at hle
    have hneg : Real.sin (Complex.arg (toC v / toC u)) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (le_of_lt hrange.1)
    linarith
  · by_contra hge
    push_neg at hge
    have heq : Complex.arg (toC v / toC u) = π := le_antisymm hrange.2 hge
    rw [heq, Real.sin_pi] at hsin
    linarith

private lemma cos_le_neg_half_of_angle {θ : ℝ} (h1 : 2 * π / 3 ≤ θ) (h2 : θ ≤ π) :
    Real.cos θ ≤ -1 / 2 := by
  have hanti := Real.strictAntiOn_cos.antitoneOn
    (Set.mem_Icc.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩)
    (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], h2⟩) h1
  have hval : Real.cos (2 * π / 3) = -1 / 2 := by
    have : 2 * π / 3 = π - π / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  linarith

private lemma exists_obtuse_of_three_rays_ccw {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {O P Q R : EuclideanSpace ℝ (Fin 2)}
    (hPA : P ∈ A) (hQA : Q ∈ A) (hRA : R ∈ A)
    (hPO : P ≠ O) (hQO : Q ≠ O) (hRO : R ≠ O)
    (hPQ : P ≠ Q) (hQR : Q ≠ R) (hRP : R ≠ P)
    (hd12 : 0 < det2 (P - O) (Q - O)) (hd23 : 0 < det2 (Q - O) (R - O)) (hd31 : 0 < det2 (R - O) (P - O)) :
    ∃ X ∈ A, ∃ Y ∈ A, X ≠ O ∧ Y ≠ O ∧ X ≠ Y ∧
      2 * inner ℝ (X - O) (Y - O) + ‖X - O‖ * ‖Y - O‖ ≤ 0 := by
  set v₁ := P - O; set v₂ := Q - O; set v₃ := R - O
  have hv₁ : v₁ ≠ 0 := sub_ne_zero.mpr hPO
  have hv₂ : v₂ ≠ 0 := sub_ne_zero.mpr hQO
  have hv₃ : v₃ ≠ 0 := sub_ne_zero.mpr hRO
  set θ₁ := Complex.arg (toC v₂ / toC v₁)
  set θ₂ := Complex.arg (toC v₃ / toC v₂)
  set θ₃ := Complex.arg (toC v₁ / toC v₃)
  have hθ₁ := arg_pos_of_det2_pos hv₁ hv₂ hd12
  have hθ₂ := arg_pos_of_det2_pos hv₂ hv₃ hd23
  have hθ₃ := arg_pos_of_det2_pos hv₃ hv₁ hd31
  have hsum_2pi : θ₁ + θ₂ + θ₃ = 2 * π := by
    have hprod : Complex.exp (Complex.I * (θ₁ + θ₂ + θ₃)) = 1 := by
      have hz1 := Complex.norm_mul_exp_arg_mul_I (toC v₂ / toC v₁)
      have hz2 := Complex.norm_mul_exp_arg_mul_I (toC v₃ / toC v₂)
      have hz3 := Complex.norm_mul_exp_arg_mul_I (toC v₁ / toC v₃)
      have h123 : (toC v₂ / toC v₁) * (toC v₃ / toC v₂) * (toC v₁ / toC v₃) = 1 := by
        field_simp [toC_ne_zero hv₁, toC_ne_zero hv₂, toC_ne_zero hv₃]
      have hn123 : ‖toC v₂ / toC v₁‖ * ‖toC v₃ / toC v₂‖ * ‖toC v₁ / toC v₃‖ = 1 := by
        simp only [norm_div, toC_norm]
        field_simp [ne_of_gt (norm_pos_iff.mpr hv₁), ne_of_gt (norm_pos_iff.mpr hv₂),
          ne_of_gt (norm_pos_iff.mpr hv₃)]
      have hcomb : ((‖toC v₂ / toC v₁‖ * ‖toC v₃ / toC v₂‖ * ‖toC v₁ / toC v₃‖ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ₁ + θ₂ + θ₃)) = 1 := by
        have hexp : Complex.exp (Complex.I * (θ₁ + θ₂ + θ₃)) =
            Complex.exp (θ₁ * Complex.I) * Complex.exp (θ₂ * Complex.I) * Complex.exp (θ₃ * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
        rw [hexp]
        push_cast
        calc (‖toC v₂ / toC v₁‖ : ℂ) * ‖toC v₃ / toC v₂‖ * ‖toC v₁ / toC v₃‖ *
              (Complex.exp (θ₁ * Complex.I) * Complex.exp (θ₂ * Complex.I) * Complex.exp (θ₃ * Complex.I))
            = (‖toC v₂ / toC v₁‖ * Complex.exp (θ₁ * Complex.I)) *
              (‖toC v₃ / toC v₂‖ * Complex.exp (θ₂ * Complex.I)) *
              (‖toC v₁ / toC v₃‖ * Complex.exp (θ₃ * Complex.I)) := by ring
          _ = (toC v₂ / toC v₁) * (toC v₃ / toC v₂) * (toC v₁ / toC v₃) := by rw [hz1, hz2, hz3]
          _ = 1 := h123
      rw [hn123, Complex.ofReal_one, one_mul] at hcomb
      exact hcomb
    rw [Complex.exp_eq_one_iff] at hprod
    obtain ⟨k, hk⟩ := hprod
    have hre : θ₁ + θ₂ + θ₃ = k * (2 * π) := by
      have hmul : Complex.I * ((θ₁ + θ₂ + θ₃ : ℝ) : ℂ) = Complex.I * ((k * (2 * π) : ℝ) : ℂ) := by
        push_cast; linear_combination hk
      exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero hmul
    have hk1 : k = 1 := by
      have hk_pos : (0 : ℝ) < k := by nlinarith [Real.pi_pos, hθ₁.1, hθ₂.1, hθ₃.1]
      have hk_lt2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos, hθ₁.2, hθ₂.2, hθ₃.2]
      have h1 : (0 : ℤ) < k := by exact_mod_cast hk_pos
      have h2 : k < (2 : ℤ) := by exact_mod_cast hk_lt2
      omega
    rw [hk1] at hre; simpa using hre
  have hmax : 2 * π / 3 ≤ θ₁ ∨ 2 * π / 3 ≤ θ₂ ∨ 2 * π / 3 ≤ θ₃ := by
    by_contra hall; push_neg at hall; linarith
  rcases hmax with h | h | h
  · refine ⟨P, hPA, Q, hQA, hPO, hQO, hPQ, ?_⟩
    change 2 * inner ℝ v₁ v₂ + ‖v₁‖ * ‖v₂‖ ≤ 0
    rw [(inner_and_det2_of_arg hv₁ hv₂).1]
    have hc := cos_le_neg_half_of_angle h (le_of_lt hθ₁.2)
    nlinarith [mul_nonneg (norm_nonneg v₁) (norm_nonneg v₂)]
  · refine ⟨Q, hQA, R, hRA, hQO, hRO, hQR, ?_⟩
    change 2 * inner ℝ v₂ v₃ + ‖v₂‖ * ‖v₃‖ ≤ 0
    rw [(inner_and_det2_of_arg hv₂ hv₃).1]
    have hc := cos_le_neg_half_of_angle h (le_of_lt hθ₂.2)
    nlinarith [mul_nonneg (norm_nonneg v₂) (norm_nonneg v₃)]
  · refine ⟨R, hRA, P, hPA, hRO, hPO, hRP, ?_⟩
    change 2 * inner ℝ v₃ v₁ + ‖v₃‖ * ‖v₁‖ ≤ 0
    rw [(inner_and_det2_of_arg hv₃ hv₁).1]
    have hc := cos_le_neg_half_of_angle h (le_of_lt hθ₃.2)
    nlinarith [mul_nonneg (norm_nonneg v₃) (norm_nonneg v₁)]

private lemma exists_obtuse_of_three_rays {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {O P Q R : EuclideanSpace ℝ (Fin 2)} {wP wQ wR : ℝ}
    (hPA : P ∈ A) (hQA : Q ∈ A) (hRA : R ∈ A)
    (hPO : P ≠ O) (hQO : Q ≠ O) (hRO : R ≠ O)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hQR : Q ≠ R)
    (hw1 : 0 < wP) (hw2 : 0 < wQ) (hw3 : 0 < wR)
    (hw_sum : wP • (P - O) + (wQ • (Q - O) + wR • (R - O)) = 0) :
    ∃ X ∈ A, ∃ Y ∈ A, X ≠ O ∧ Y ≠ O ∧ X ≠ Y ∧
      2 * inner ℝ (X - O) (Y - O) + ‖X - O‖ * ‖Y - O‖ ≤ 0 := by
  set v₁ := P - O; set v₂ := Q - O; set v₃ := R - O
  have hv₁ : v₁ ≠ 0 := sub_ne_zero.mpr hPO
  have hv₂ : v₂ ≠ 0 := sub_ne_zero.mpr hQO
  have hv₃ : v₃ ≠ 0 := sub_ne_zero.mpr hRO
  have hdet_zero_case : det2 v₁ v₂ = 0 →
      ∃ X ∈ A, ∃ Y ∈ A, X ≠ O ∧ Y ≠ O ∧ X ≠ Y ∧
        2 * inner ℝ (X - O) (Y - O) + ‖X - O‖ * ‖Y - O‖ ≤ 0 := by
    intro hd0
    have harg := (inner_and_det2_of_arg hv₁ hv₂).2
    rw [hd0] at harg
    have hsin0 : Real.sin (Complex.arg (toC v₂ / toC v₁)) = 0 := by
      have hpos : 0 < ‖v₁‖ * ‖v₂‖ := mul_pos (norm_pos_iff.mpr hv₁) (norm_pos_iff.mpr hv₂)
      nlinarith
    have hcos_pm : Real.cos (Complex.arg (toC v₂ / toC v₁)) = 1 ∨
                   Real.cos (Complex.arg (toC v₂ / toC v₁)) = -1 := by
      have hsq := Real.sin_sq_add_cos_sq (Complex.arg (toC v₂ / toC v₁))
      rw [hsin0] at hsq
      have : (Real.cos (Complex.arg (toC v₂ / toC v₁)) - 1) *
             (Real.cos (Complex.arg (toC v₂ / toC v₁)) + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases hcos_pm with hc1 | hcm1
    · have hv2_eq : v₂ = (‖v₂‖ / ‖v₁‖) • v₁ := by
        have hre := (toC_div_re_im (v := v₂) hv₁).1
        have him := (toC_div_re_im (v := v₂) hv₁).2
        have hinner := (inner_and_det2_of_arg hv₁ hv₂).1
        rw [hc1, mul_one] at hinner
        have hdiv : toC v₂ / toC v₁ = ((‖v₂‖ / ‖v₁‖ : ℝ) : ℂ) := by
          apply Complex.ext
          · rw [hre, hinner]; simp; field_simp [ne_of_gt (norm_pos_iff.mpr hv₁)]
          · rw [him, hd0]; simp
        have hmul : toC v₂ = ((‖v₂‖ / ‖v₁‖ : ℝ) : ℂ) * toC v₁ :=
          (div_eq_iff (toC_ne_zero hv₁)).mp hdiv
        ext i; fin_cases i
        · have := congr_arg Complex.re hmul; simpa [toC] using this
        · have := congr_arg Complex.im hmul; simpa [toC] using this
      set c := wP + wQ * (‖v₂‖ / ‖v₁‖)
      have hc_pos : 0 < c := by
        have hpos : 0 < ‖v₂‖ / ‖v₁‖ := div_pos (norm_pos_iff.mpr hv₂) (norm_pos_iff.mpr hv₁)
        nlinarith
      have hv3_eq : v₃ = (-(c / wR)) • v₁ := by
        have h1 : wR • v₃ = (-c) • v₁ := by
          have hsum' : c • v₁ + wR • v₃ = 0 := by
            rw [hv2_eq, smul_smul] at hw_sum
            calc c • v₁ + wR • v₃ = wP • v₁ + (wQ * (‖v₂‖ / ‖v₁‖)) • v₁ + wR • v₃ := by
                  simp only [c, add_smul]
              _ = wP • v₁ + ((wQ * (‖v₂‖ / ‖v₁‖)) • v₁ + wR • v₃) := by abel
              _ = 0 := hw_sum
          have := eq_neg_of_add_eq_zero_right hsum'
          simpa [neg_smul] using this
        have h2 := congr_arg (fun v => wR⁻¹ • v) h1
        simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt hw3), one_smul] at h2
        rw [h2]; congr 1; ring
      refine ⟨P, hPA, R, hRA, hPO, hRO, hPR, ?_⟩
      change 2 * inner ℝ v₁ v₃ + ‖v₁‖ * ‖v₃‖ ≤ 0
      have hrat : 0 < c / wR := div_pos hc_pos hw3
      rw [hv3_eq, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonpos (by linarith), neg_neg]
      nlinarith [sq_nonneg ‖v₁‖]
    · refine ⟨P, hPA, Q, hQA, hPO, hQO, hPQ, ?_⟩
      change 2 * inner ℝ v₁ v₂ + ‖v₁‖ * ‖v₂‖ ≤ 0
      rw [(inner_and_det2_of_arg hv₁ hv₂).1, hcm1]
      nlinarith [mul_nonneg (norm_nonneg v₁) (norm_nonneg v₂)]
  have hdet_rel1 : wQ * det2 v₁ v₂ + wR * det2 v₁ v₃ = 0 := by
    have h0 : det2 v₁ (wP • v₁ + (wQ • v₂ + wR • v₃)) = 0 := by
      rw [hw_sum]; simp [det2]
    have hexp : det2 v₁ (wP • v₁ + (wQ • v₂ + wR • v₃)) =
        wQ * det2 v₁ v₂ + wR * det2 v₁ v₃ := by
      simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    linarith
  have hdet_rel2 : wP * det2 v₃ v₁ + wQ * det2 v₃ v₂ = 0 := by
    have h0 : det2 v₃ (wP • v₁ + (wQ • v₂ + wR • v₃)) = 0 := by
      rw [hw_sum]; simp [det2]
    have hexp : det2 v₃ (wP • v₁ + (wQ • v₂ + wR • v₃)) =
        wP * det2 v₃ v₁ + wQ * det2 v₃ v₂ := by
      simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    linarith
  rcases lt_trichotomy (det2 v₁ v₂) 0 with hd | hd | hd
  · have hd13 : 0 < det2 v₁ v₃ := by nlinarith
    have hd32 : 0 < det2 v₃ v₂ := by
      have hanti : det2 v₃ v₁ = -det2 v₁ v₃ := by simp [det2]; ring
      nlinarith
    have hd21 : 0 < det2 v₂ v₁ := by
      have hanti : det2 v₂ v₁ = -det2 v₁ v₂ := by simp [det2]; ring
      linarith
    exact exists_obtuse_of_three_rays_ccw hPA hRA hQA hPO hRO hQO hPR hQR.symm hPQ.symm hd13 hd32 hd21
  · exact hdet_zero_case hd
  · have hd13 : det2 v₁ v₃ < 0 := by nlinarith
    have hd31 : 0 < det2 v₃ v₁ := by
      have hanti : det2 v₃ v₁ = -det2 v₁ v₃ := by simp [det2]; ring
      linarith
    have hd23 : 0 < det2 v₂ v₃ := by
      have hanti : det2 v₃ v₂ = -det2 v₂ v₃ := by simp [det2]; ring
      nlinarith
    exact exists_obtuse_of_three_rays_ccw hPA hQA hRA hPO hQO hRO hPQ hQR hPR.symm hd hd23 hd31

private lemma exists_obtuse_of_pos_comb {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {O : EuclideanSpace ℝ (Fin 2)} (_hO : O ∈ A)
    (hmem : O ∈ convexHull ℝ ((A.erase O : Finset (EuclideanSpace ℝ (Fin 2))) : Set _)) :
    ∃ P ∈ A, ∃ Q ∈ A, P ≠ O ∧ Q ≠ O ∧ P ≠ Q ∧
      2 * inner ℝ (P - O) (Q - O) + ‖P - O‖ * ‖Q - O‖ ≤ 0 := by
  -- From O ∈ convexHull (A.erase O), extract positive combination ∑ x ∈ s, w x • (x - O) = 0
  rw [Finset.convexHull_eq] at hmem
  obtain ⟨w₀, hw₀_nn, hw₀_sum, hw₀_comb⟩ := hmem
  let s₀ := (A.erase O).filter (fun x => 0 < w₀ x)
  have hs₀_sub : s₀ ⊆ A.erase O := Finset.filter_subset _ _
  have hs₀_ne : s₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ x ∈ A.erase O, w₀ x = 0 := by
      intro x hx
      have hnot : x ∉ s₀ := hemp ▸ Finset.notMem_empty x
      have hle : w₀ x ≤ 0 := by
        by_contra hgt; push_neg at hgt
        exact hnot (Finset.mem_filter.mpr ⟨hx, hgt⟩)
      exact le_antisymm hle (hw₀_nn x hx)
    have hsum0 : ∑ x ∈ A.erase O, w₀ x = 0 := Finset.sum_eq_zero hall0
    linarith
  have hs₀_zero : ∑ x ∈ s₀, w₀ x • (x - O) = 0 := by
    have h1 : ∑ x ∈ A.erase O, w₀ x • (x - O) = 0 := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw₀_sum] at hw₀_comb
      dsimp only [id] at hw₀_comb
      calc ∑ x ∈ A.erase O, w₀ x • (x - O)
          = ∑ x ∈ A.erase O, (w₀ x • x - w₀ x • O) := by
            apply Finset.sum_congr rfl; intro x _; rw [smul_sub]
        _ = (∑ x ∈ A.erase O, w₀ x • x) - (∑ x ∈ A.erase O, w₀ x • O) := Finset.sum_sub_distrib _ _
        _ = O - (∑ x ∈ A.erase O, w₀ x) • O := by rw [hw₀_comb, ← Finset.sum_smul]
        _ = O - (1 : ℝ) • O := by rw [hw₀_sum]
        _ = 0 := by simp
    rw [← h1]
    apply Finset.sum_subset hs₀_sub
    intro x hx hnot
    have hle : w₀ x ≤ 0 := by
      by_contra hgt; push_neg at hgt
      exact hnot (Finset.mem_filter.mpr ⟨hx, hgt⟩)
    rw [le_antisymm hle (hw₀_nn x hx), zero_smul]
  -- Minimize cardinality of nonempty s ⊆ A.erase O admitting positive combination summing to 0
  let P_pred : ℕ → Prop := fun k =>
    ∃ s : Finset (EuclideanSpace ℝ (Fin 2)), s ⊆ A.erase O ∧ s.Nonempty ∧ s.card = k ∧
      ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ, (∀ x ∈ s, 0 < w x) ∧ ∑ x ∈ s, w x • (x - O) = 0
  have hex : ∃ k, P_pred k :=
    ⟨s₀.card, s₀, hs₀_sub, hs₀_ne, rfl, w₀, fun x hx => (Finset.mem_filter.mp hx).2, hs₀_zero⟩
  classical
  let kmin := Nat.find hex
  obtain ⟨s, hs_sub, hs_ne, hs_card, w, hw_pos, hw_sum⟩ := Nat.find_spec hex
  have hk_min : ∀ k < kmin, ¬P_pred k := fun k hk => Nat.find_min hex hk
  -- Prove s.card ≤ 3 (Carathéodory in ℝ²)
  have hs_le3 : s.card ≤ 3 := by
    by_contra hgt
    push_neg at hgt
    have h4 : 4 ≤ s.card := hgt
    obtain ⟨x₁, hx₁, s₁, hs₁_eq, hs₁_card⟩ : ∃ x₁ ∈ s, ∃ s₁, s₁ = s.erase x₁ ∧ 3 ≤ s₁.card := by
      obtain ⟨x₁, hx₁⟩ := hs_ne
      exact ⟨x₁, hx₁, s.erase x₁, rfl, by rw [Finset.card_erase_of_mem hx₁]; omega⟩
    obtain ⟨x₂, hx₂, hx₂₁⟩ : ∃ x₂ ∈ s₁, x₂ ≠ x₁ := by
      obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by omega : 0 < s₁.card)
      exact ⟨x₂, hx₂, (Finset.mem_erase.mp (hs₁_eq ▸ hx₂)).1⟩
    let s₂ := s₁.erase x₂
    have hs₂_card : 2 ≤ s₂.card := by rw [Finset.card_erase_of_mem hx₂]; omega
    obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp (by omega : 0 < s₂.card)
    have hx₃_s₁ : x₃ ∈ s₁ := (Finset.mem_erase.mp hx₃).2
    have hx₃₂ : x₃ ≠ x₂ := (Finset.mem_erase.mp hx₃).1
    have hx₃₁ : x₃ ≠ x₁ := (Finset.mem_erase.mp (hs₁_eq ▸ hx₃_s₁)).1
    let s₃ := s₂.erase x₃
    have hs₃_card : 1 ≤ s₃.card := by rw [Finset.card_erase_of_mem hx₃]; omega
    obtain ⟨x₄, hx₄⟩ := Finset.card_pos.mp (by omega : 0 < s₃.card)
    have hx₄₃ : x₄ ≠ x₃ := (Finset.mem_erase.mp hx₄).1
    have hx₄_s₂ : x₄ ∈ s₂ := (Finset.mem_erase.mp hx₄).2
    have hx₄₂ : x₄ ≠ x₂ := (Finset.mem_erase.mp hx₄_s₂).1
    have hx₄_s₁ : x₄ ∈ s₁ := (Finset.mem_erase.mp hx₄_s₂).2
    have hx₄₁ : x₄ ≠ x₁ := (Finset.mem_erase.mp (hs₁_eq ▸ hx₄_s₁)).1
    have hx₂s : x₂ ∈ s := (Finset.mem_erase.mp (hs₁_eq ▸ hx₂)).2
    have hx₃s : x₃ ∈ s := (Finset.mem_erase.mp (hs₁_eq ▸ hx₃_s₁)).2
    have hx₄s : x₄ ∈ s := (Finset.mem_erase.mp (hs₁_eq ▸ hx₄_s₁)).2
    -- Construct nonzero linear relation c₁ (x₁ - O) + c₂ (x₂ - O) + c₃ (x₃ - O) = 0
    let v₁ := x₁ - O
    let v₂ := x₂ - O
    let v₃ := x₃ - O
    have hdep : ∃ c₁ c₂ c₃ : ℝ, (0 < c₁ ∨ 0 < c₂ ∨ 0 < c₃) ∧
        c₁ • v₁ + c₂ • v₂ + c₃ • v₃ = 0 := by
      let d₁ := det2 v₂ v₃
      let d₂ := det2 v₃ v₁
      let d₃ := det2 v₁ v₂
      have hcramer : d₁ • v₁ + d₂ • v₂ + d₃ • v₃ = 0 := by
        ext i; fin_cases i <;> simp [d₁, d₂, d₃, det2] <;> ring
      by_cases hnz : d₁ ≠ 0 ∨ d₂ ≠ 0 ∨ d₃ ≠ 0
      · by_cases hpos : 0 < d₁ ∨ 0 < d₂ ∨ 0 < d₃
        · exact ⟨d₁, d₂, d₃, hpos, hcramer⟩
        · push_neg at hpos
          refine ⟨-d₁, -d₂, -d₃, ?_, by
            calc (-d₁) • v₁ + (-d₂) • v₂ + (-d₃) • v₃
                = -(d₁ • v₁ + d₂ • v₂ + d₃ • v₃) := by module
              _ = 0 := by rw [hcramer, neg_zero]⟩
          rcases hnz with h | h | h
          · left; have := lt_of_le_of_ne hpos.1 h; linarith
          · right; left; have := lt_of_le_of_ne hpos.2.1 h; linarith
          · right; right; have := lt_of_le_of_ne hpos.2.2 h; linarith
      · push_neg at hnz
        have hv1_ne : v₁ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp (hs_sub hx₁)).1
        by_cases hv10 : v₁ 0 ≠ 0
        · have hdep12 : (v₂ 0) • v₁ + (-v₁ 0) • v₂ = 0 := by
            ext i; fin_cases i
            · simp; ring
            · simp; have : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = 0 := hnz.2.2; linarith
          by_cases hpos : 0 < v₂ 0 ∨ 0 < -v₁ 0
          · exact ⟨v₂ 0, -v₁ 0, 0, by rcases hpos with h | h; exact Or.inl h; exact Or.inr (Or.inl h),
              by simpa using hdep12⟩
          · push_neg at hpos
            have hlt : 0 < v₁ 0 := lt_of_le_of_ne (by linarith) hv10.symm
            exact ⟨-v₂ 0, v₁ 0, 0, Or.inr (Or.inl hlt), by
              rw [zero_smul, add_zero, neg_smul]
              have h := congr_arg Neg.neg hdep12
              simp only [neg_add, neg_smul, neg_neg, neg_zero] at h
              exact h⟩
        · push_neg at hv10
          have hv11 : v₁ 1 ≠ 0 := by
            intro h1
            apply hv1_ne; ext i; fin_cases i; exact hv10; exact h1
          have hdep12 : (v₂ 1) • v₁ + (-v₁ 1) • v₂ = 0 := by
            ext i; fin_cases i
            · simp; have : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = 0 := hnz.2.2; linarith
            · simp; ring
          by_cases hpos : 0 < v₂ 1 ∨ 0 < -v₁ 1
          · exact ⟨v₂ 1, -v₁ 1, 0, by rcases hpos with h | h; exact Or.inl h; exact Or.inr (Or.inl h),
              by simpa using hdep12⟩
          · push_neg at hpos
            have hlt : 0 < v₁ 1 := lt_of_le_of_ne (by linarith) hv11.symm
            exact ⟨-v₂ 1, v₁ 1, 0, Or.inr (Or.inl hlt), by
              rw [zero_smul, add_zero, neg_smul]
              have h := congr_arg Neg.neg hdep12
              simp only [neg_add, neg_smul, neg_neg, neg_zero] at h
              exact h⟩
    obtain ⟨c₁, c₂, c₃, hc_pos, hc_eq⟩ := hdep
    let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
      if x = x₁ then c₁ else if x = x₂ then c₂ else if x = x₃ then c₃ else 0
    have hc_sum : ∑ x ∈ s, c x • (x - O) = 0 := by
      let T : Finset (EuclideanSpace ℝ (Fin 2)) := {x₁, x₂, x₃}
      have hT_sub : T ⊆ s := by
        intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      rw [← Finset.sum_subset hT_sub (fun x _ hxT => by
        simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hxT
        simp [c, hxT.1, hxT.2.1, hxT.2.2])]
      rw [Finset.sum_insert (by simp [hx₂₁.symm, hx₃₁.symm]),
        Finset.sum_insert (by simp [hx₃₂.symm]), Finset.sum_singleton]
      simp only [c, if_pos rfl, if_neg hx₂₁, if_neg hx₃₁, if_neg hx₃₂]
      simpa [add_assoc, v₁, v₂, v₃] using hc_eq
    let posSet := s.filter (fun x => 0 < c x)
    have hpos_ne : posSet.Nonempty := by
      rcases hc_pos with h | h | h
      · exact ⟨x₁, Finset.mem_filter.mpr ⟨hx₁, by simp [c, h]⟩⟩
      · exact ⟨x₂, Finset.mem_filter.mpr ⟨hx₂s, by simp [c, hx₂₁, h]⟩⟩
      · exact ⟨x₃, Finset.mem_filter.mpr ⟨hx₃s, by simp [c, hx₃₁, hx₃₂, h]⟩⟩
    let t := (posSet.image (fun x => w x / c x)).min' (hpos_ne.image (fun x => w x / c x))
    obtain ⟨xmin, hxmin_pos, hxmin_eq⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (posSet.image (fun x => w x / c x)) (hpos_ne.image _))
    have hxmin_s : xmin ∈ s := (Finset.mem_filter.mp hxmin_pos).1
    have hc_xmin : 0 < c xmin := (Finset.mem_filter.mp hxmin_pos).2
    have ht_eq : t = w xmin / c xmin := hxmin_eq.symm
    have ht_pos : 0 < t := by rw [ht_eq]; exact div_pos (hw_pos xmin hxmin_s) hc_xmin
    let w' : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => w x - t * c x
    have hw'_nn : ∀ x ∈ s, 0 ≤ w' x := by
      intro x hx
      by_cases hcx : 0 < c x
      · have hle : t ≤ w x / c x :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hcx⟩, rfl⟩)
        have hmul : t * c x ≤ w x := (le_div_iff₀ hcx).mp hle
        simp only [w']; linarith
      · push_neg at hcx
        have : t * c x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hcx
        simp only [w']; linarith [hw_pos x hx]
    have hw'_xmin : w' xmin = 0 := by
      dsimp only [w']
      rw [ht_eq, div_mul_cancel₀ _ (ne_of_gt hc_xmin), sub_self]
    have hw'_x4 : 0 < w' x₄ := by
      have hcx4 : c x₄ = 0 := by simp [c, hx₄₁, hx₄₂, hx₄₃]
      simp only [w', hcx4, mul_zero, sub_zero]
      exact hw_pos x₄ hx₄s
    let s' := s.filter (fun x => 0 < w' x)
    have hs'_sub : s' ⊆ s.erase xmin := by
      intro x hx
      have hxs := (Finset.mem_filter.mp hx).1
      have hwx := (Finset.mem_filter.mp hx).2
      refine Finset.mem_erase.mpr ⟨?_, hxs⟩
      intro heq; rw [heq, hw'_xmin] at hwx; exact lt_irrefl 0 hwx
    have hs'_card_lt : s'.card < kmin := by
      change s'.card < Nat.find hex
      rw [← hs_card]
      exact lt_of_le_of_lt (Finset.card_le_card hs'_sub) (Finset.card_erase_lt_of_mem hxmin_s)
    have hw'_sum : ∑ x ∈ s', w' x • (x - O) = 0 := by
      have hfull : ∑ x ∈ s, w' x • (x - O) = 0 := by
        calc ∑ x ∈ s, w' x • (x - O)
            = ∑ x ∈ s, (w x • (x - O) - (t * c x) • (x - O)) := by
              apply Finset.sum_congr rfl; intro x _; simp only [w', sub_smul]
          _ = (∑ x ∈ s, w x • (x - O)) - ∑ x ∈ s, t • (c x • (x - O)) := by
              rw [Finset.sum_sub_distrib]
              congr 1; apply Finset.sum_congr rfl; intro x _; rw [mul_smul]
          _ = 0 - t • (∑ x ∈ s, c x • (x - O)) := by rw [hw_sum, ← Finset.smul_sum]
          _ = 0 := by rw [hc_sum, smul_zero, sub_zero]
      rw [← hfull]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnot
      have hle : w' x ≤ 0 := by
        by_contra hgt; push_neg at hgt
        exact hnot (Finset.mem_filter.mpr ⟨hx, hgt⟩)
      rw [le_antisymm hle (hw'_nn x hx), zero_smul]
    exact hk_min s'.card hs'_card_lt
      ⟨s', Finset.Subset.trans (Finset.filter_subset _ _) hs_sub,
       ⟨x₄, Finset.mem_filter.mpr ⟨hx₄s, hw'_x4⟩⟩, rfl,
       w', fun x hx => (Finset.mem_filter.mp hx).2, hw'_sum⟩
  -- Now s.card ∈ {1, 2, 3}
  have hs_pos : 1 ≤ s.card := Finset.card_pos.mpr hs_ne
  interval_cases hsc : s.card
  · -- card = 1: impossible
    obtain ⟨P, rfl⟩ := Finset.card_eq_one.mp hsc
    rw [Finset.sum_singleton] at hw_sum
    have hPO : P - O = 0 := (smul_eq_zero.mp hw_sum).resolve_left (ne_of_gt (hw_pos P (by simp)))
    have hPne : P ≠ O := (Finset.mem_erase.mp (hs_sub (by simp))).1
    exact absurd (sub_eq_zero.mp hPO) hPne
  · -- card = 2: opposite rays
    obtain ⟨P, Q, hPQ, rfl⟩ := Finset.card_eq_two.mp hsc
    have hP_mem : P ∈ A.erase O := hs_sub (by simp)
    have hQ_mem : Q ∈ A.erase O := hs_sub (by simp)
    rw [Finset.sum_pair hPQ] at hw_sum
    have hwP : 0 < w P := hw_pos P (by simp)
    have hwQ : 0 < w Q := hw_pos Q (by simp)
    have hQO : Q - O = (-(w P / w Q)) • (P - O) := by
      have h1 : w Q • (Q - O) = (-w P) • (P - O) := by
        have := eq_neg_of_add_eq_zero_right hw_sum
        simpa [neg_smul] using this
      have h2 := congr_arg (fun v => (w Q)⁻¹ • v) h1
      simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt hwQ), one_smul] at h2
      rw [h2]; congr 1; ring
    refine ⟨P, (Finset.mem_erase.mp hP_mem).2, Q, (Finset.mem_erase.mp hQ_mem).2,
      (Finset.mem_erase.mp hP_mem).1, (Finset.mem_erase.mp hQ_mem).1, hPQ, ?_⟩
    have hrat_pos : 0 < w P / w Q := div_pos hwP hwQ
    rw [hQO, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonpos (by linarith), neg_neg]
    nlinarith [sq_nonneg ‖P - O‖]
  · -- card = 3: three rays positively spanning 0
    obtain ⟨P, Q, R, hPQ, hPR, hQR, rfl⟩ := Finset.card_eq_three.mp hsc
    have hP_mem : P ∈ A.erase O := hs_sub (by simp)
    have hQ_mem : Q ∈ A.erase O := hs_sub (by simp)
    have hR_mem : R ∈ A.erase O := hs_sub (by simp)
    rw [Finset.sum_insert (by simp [hPQ, hPR]), Finset.sum_pair hQR] at hw_sum
    exact exists_obtuse_of_three_rays
      (Finset.mem_erase.mp hP_mem).2 (Finset.mem_erase.mp hQ_mem).2 (Finset.mem_erase.mp hR_mem).2
      (Finset.mem_erase.mp hP_mem).1 (Finset.mem_erase.mp hQ_mem).1 (Finset.mem_erase.mp hR_mem).1
      hPQ hPR hQR (hw_pos P (by simp)) (hw_pos Q (by simp)) (hw_pos R (by simp)) hw_sum

private noncomputable def polarAng (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 ≤ Complex.arg (toC v) then Complex.arg (toC v) else Complex.arg (toC v) + 2 * π

private lemma polarAng_mem (v : EuclideanSpace ℝ (Fin 2)) : polarAng v ∈ Set.Ico 0 (2 * π) := by
  have h := Complex.arg_mem_Ioc (toC v)
  simp only [polarAng]
  split_ifs with h0
  · exact ⟨h0, by linarith [h.2, Real.pi_pos]⟩
  · push_neg at h0
    exact ⟨by linarith [h.1, Real.pi_pos], by linarith⟩

private lemma polarAng_exp (v : EuclideanSpace ℝ (Fin 2)) :
    (‖v‖ : ℂ) * Complex.exp (Complex.I * polarAng v) = toC v := by
  have h := Complex.norm_mul_exp_arg_mul_I (toC v)
  rw [toC_norm] at h
  simp only [polarAng]
  split_ifs with h0
  · rw [mul_comm Complex.I]; exact h
  · have : Complex.I * ((Complex.arg (toC v) + 2 * π : ℝ) : ℂ) =
        Complex.arg (toC v) * Complex.I + 2 * π * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact h

private lemma convex_six_delta_lt_pi
    (P : Fin 6 → EuclideanSpace ℝ (Fin 2)) (G : EuclideanSpace ℝ (Fin 2))
    (emb : Fin 6 ↪o ℝ)
    (hPang : ∀ i : Fin 6, polarAng (P i - G) = emb i)
    (hv_ne : ∀ i : Fin 6, P i - G ≠ 0)
    (hv_sum : ∑ i : Fin 6, (P i - G) = 0)
    (i : Fin 6) :
    (if i.val + 1 < 6 then emb (i + 1) - emb i else emb 0 + 2 * π - emb i) < π := by
  let v : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun j => P j - G
  let δ : Fin 6 → ℝ := fun j =>
    if j.val + 1 < 6 then emb (j + 1) - emb j else emb 0 + 2 * π - emb j
  change δ i < π
  by_contra hge
  push_neg at hge
  have hdet_nn : ∀ j : Fin 6, 0 ≤ det2 (v (i + 1)) (v j) := by
    intro j
    have hdiff_mem : ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ π ∧
        toC (v j) / toC (v (i + 1)) = ((‖v j‖ / ‖v (i + 1)‖ : ℝ) : ℂ) * Complex.exp (Complex.I * φ) := by
      have h1 := polarAng_exp (v (i + 1))
      have h2 := polarAng_exp (v j)
      rw [show polarAng (v (i + 1)) = emb (i + 1) from hPang (i + 1)] at h1
      rw [show polarAng (v j) = emb j from hPang j] at h2
      have hne : toC (v (i + 1)) ≠ 0 := toC_ne_zero (hv_ne (i + 1))
      have hnp : (‖v (i + 1)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr (hv_ne (i + 1))))
      by_cases hlt : emb (i + 1) ≤ emb j
      · refine ⟨emb j - emb (i + 1), by linarith, ?_, ?_⟩
        · by_cases hi : i.val + 1 < 6
          · simp only [δ, if_pos hi] at hge
            have h0 := polarAng_mem (P i - G); rw [hPang i] at h0
            have hj := polarAng_mem (P j - G); rw [hPang j] at hj
            linarith [h0.1, hj.2]
          · have hi5 : i = 5 := Fin.ext (by omega)
            have hi1 : i + 1 = 0 := by rw [hi5]; decide
            dsimp only [δ] at hge
            rw [if_neg hi, hi5] at hge
            rw [hi1]
            have hj5 : emb j ≤ emb 5 := emb.monotone (show j ≤ 5 from by omega)
            linarith
        · rw [div_eq_iff hne, ← h1, ← h2]
          have hexp : Complex.exp (Complex.I * ((emb j - emb (i + 1) : ℝ) : ℂ)) * Complex.exp (Complex.I * emb (i + 1)) =
              Complex.exp (Complex.I * emb j) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc (‖v j‖ : ℂ) * Complex.exp (Complex.I * emb j)
              = (‖v j‖ : ℂ) * (Complex.exp (Complex.I * ((emb j - emb (i + 1) : ℝ) : ℂ)) * Complex.exp (Complex.I * emb (i + 1))) := by
                  rw [hexp]
            _ = ((‖v j‖ / ‖v (i + 1)‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((emb j - emb (i + 1) : ℝ) : ℂ)) *
                  ((‖v (i + 1)‖ : ℂ) * Complex.exp (Complex.I * emb (i + 1))) := by
                  push_cast; field_simp [hnp]
      · push_neg at hlt
        have hi : i.val + 1 < 6 := by
          by_contra hnot
          have hi5 : i = 5 := Fin.ext (by omega)
          have hi1 : i + 1 = 0 := by rw [hi5]; decide
          rw [hi1] at hlt
          have h0j : emb 0 ≤ emb j := emb.monotone (Nat.zero_le _)
          linarith
        have hj_lt : j < i + 1 := emb.lt_iff_lt.mp hlt
        have hji : j ≤ i := by
          change j.val < (i.val + 1) % 6 at hj_lt
          rw [Nat.mod_eq_of_lt hi] at hj_lt
          change j.val ≤ i.val; omega
        have hemb_le : emb j ≤ emb i := emb.monotone hji
        simp only [δ, if_pos hi] at hge
        refine ⟨emb j + 2 * π - emb (i + 1), ?_, ?_, ?_⟩
        · have hj0 := polarAng_mem (P j - G); rw [hPang j] at hj0
          have hi1 := polarAng_mem (P (i + 1) - G); rw [hPang (i + 1)] at hi1
          linarith [hj0.1, hi1.2]
        · linarith
        · rw [div_eq_iff hne, ← h1, ← h2]
          have hexp : Complex.exp (Complex.I * ((emb j + 2 * π - emb (i + 1) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * emb (i + 1)) = Complex.exp (Complex.I * emb j) := by
            rw [← Complex.exp_add]
            have harg : Complex.I * ((emb j + 2 * π - emb (i + 1) : ℝ) : ℂ) + Complex.I * emb (i + 1) =
                Complex.I * emb j + 2 * π * Complex.I := by push_cast; ring
            rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          calc (‖v j‖ : ℂ) * Complex.exp (Complex.I * emb j)
              = (‖v j‖ : ℂ) * (Complex.exp (Complex.I * ((emb j + 2 * π - emb (i + 1) : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * emb (i + 1))) := by rw [hexp]
            _ = ((‖v j‖ / ‖v (i + 1)‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((emb j + 2 * π - emb (i + 1) : ℝ) : ℂ)) *
                  ((‖v (i + 1)‖ : ℂ) * Complex.exp (Complex.I * emb (i + 1))) := by
                  push_cast; field_simp [hnp]
    obtain ⟨φ, hφ0, hφpi, hφeq⟩ := hdiff_mem
    have him := (toC_div_re_im (v := v j) (hv_ne (i + 1))).2
    have him2 : (toC (v j) / toC (v (i + 1))).im = (‖v j‖ / ‖v (i + 1)‖) * Real.sin φ := by
      rw [hφeq]
      have heq : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := mul_comm _ _
      rw [heq, Complex.exp_mul_I]
      simp [Complex.mul_im, ← Complex.ofReal_sin]
    have hdet_eq : det2 (v (i + 1)) (v j) = ‖v (i + 1)‖ * ‖v j‖ * Real.sin φ := by
      have hpos : 0 < ‖v (i + 1)‖ := norm_pos_iff.mpr (hv_ne (i + 1))
      have h1 : det2 (v (i + 1)) (v j) / ‖v (i + 1)‖ ^ 2 = (‖v j‖ / ‖v (i + 1)‖) * Real.sin φ :=
        him.symm.trans him2
      field_simp [ne_of_gt hpos] at h1
      linarith
    rw [hdet_eq]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi)
  have hsum_det : ∑ j : Fin 6, det2 (v (i + 1)) (v j) = 0 := by
    have hlin : ∑ j : Fin 6, det2 (v (i + 1)) (v j) = det2 (v (i + 1)) (∑ j : Fin 6, v j) := by
      simp only [det2, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h0 : (∑ j : Fin 6, v j) 0 = ∑ j : Fin 6, v j 0 := by
        simp only [Finset.sum_apply, WithLp.ofLp_sum]
      have h1 : (∑ j : Fin 6, v j) 1 = ∑ j : Fin 6, v j 1 := by
        simp only [Finset.sum_apply, WithLp.ofLp_sum]
      rw [h0, h1]
    rw [hlin, hv_sum]; simp [det2]
  have hall0 : ∀ j : Fin 6, det2 (v (i + 1)) (v j) = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hdet_nn k)).mp hsum_det j (Finset.mem_univ j)
  have htwo : ∀ j : Fin 6, emb j = emb (i + 1) ∨ emb j = emb (i + 1) + π ∨ emb j = emb (i + 1) - π := by
    intro j
    have hd := hall0 j
    have hsin0 : Real.sin (Complex.arg (toC (v j) / toC (v (i + 1)))) = 0 := by
      have h := (inner_and_det2_of_arg (hv_ne (i + 1)) (hv_ne j)).2
      rw [hd] at h
      have hpos : 0 < ‖v (i + 1)‖ * ‖v j‖ := mul_pos (norm_pos_iff.mpr (hv_ne (i + 1))) (norm_pos_iff.mpr (hv_ne j))
      nlinarith
    have harg_eq : Complex.arg (toC (v j) / toC (v (i + 1))) = 0 ∨
                   Complex.arg (toC (v j) / toC (v (i + 1))) = π := by
      have hr := Complex.arg_mem_Ioc (toC (v j) / toC (v (i + 1)))
      rcases lt_trichotomy (Complex.arg (toC (v j) / toC (v (i + 1)))) 0 with h | h | h
      · exfalso
        have hneg : Real.sin (Complex.arg (toC (v j) / toC (v (i + 1)))) < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt h hr.1
        linarith
      · exact Or.inl h
      · right
        by_contra hne
        have hlt : Complex.arg (toC (v j) / toC (v (i + 1))) < π := lt_of_le_of_ne hr.2 hne
        have hpos : 0 < Real.sin (Complex.arg (toC (v j) / toC (v (i + 1)))) :=
          Real.sin_pos_of_pos_of_lt_pi h hlt
        linarith
    have h1 := polarAng_exp (v (i + 1)); rw [show polarAng (v (i + 1)) = emb (i + 1) from hPang (i + 1)] at h1
    have h2 := polarAng_exp (v j); rw [show polarAng (v j) = emb j from hPang j] at h2
    have h3 := Complex.norm_mul_exp_arg_mul_I (toC (v j) / toC (v (i + 1)))
    have hne : toC (v (i + 1)) ≠ 0 := toC_ne_zero (hv_ne (i + 1))
    have hnorm : ‖toC (v j) / toC (v (i + 1))‖ = ‖v j‖ / ‖v (i + 1)‖ := by rw [norm_div, toC_norm, toC_norm]
    have hnp : (‖v j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr (hv_ne j)))
    have hni : (‖v (i + 1)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr (hv_ne (i + 1))))
    rcases harg_eq with ha0 | hapi
    · rw [ha0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, hnorm] at h3
      have hmul : toC (v j) = ((‖v j‖ / ‖v (i + 1)‖ : ℝ) : ℂ) * toC (v (i + 1)) :=
        (div_eq_iff hne).mp h3.symm
      rw [← h1, ← h2] at hmul
      have hexp : Complex.exp (Complex.I * emb j) = Complex.exp (Complex.I * emb (i + 1)) := by
        apply mul_left_cancel₀ hnp
        rw [hmul]; push_cast; field_simp [hni]
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨k, hk⟩ := hexp
      have hre : emb j = emb (i + 1) + k * (2 * π) := by
        have hmul' : Complex.I * (emb j : ℂ) = Complex.I * ((emb (i + 1) + k * (2 * π) : ℝ) : ℂ) := by
          push_cast; linear_combination hk
        exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero hmul'
      have hm1 := polarAng_mem (P j - G); rw [hPang j] at hm1
      have hm2 := polarAng_mem (P (i + 1) - G); rw [hPang (i + 1)] at hm2
      have hk0 : k = 0 := by
        by_contra hk_ne
        rcases lt_or_gt_of_ne hk_ne with hlt' | hgt'
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt'
          nlinarith [Real.pi_pos, hm1.1, hm2.2]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt'
          nlinarith [Real.pi_pos, hm1.2, hm2.1]
      left; rw [hk0] at hre; simpa using hre
    · rw [hapi, Complex.exp_pi_mul_I, hnorm] at h3
      have hmul : toC (v j) = -((‖v j‖ / ‖v (i + 1)‖ : ℝ) : ℂ) * toC (v (i + 1)) := by
        have := (div_eq_iff hne).mp h3.symm; linear_combination this
      rw [← h1, ← h2] at hmul
      have hexp : Complex.exp (Complex.I * emb j) = Complex.exp (Complex.I * (emb (i + 1) + π)) := by
        apply mul_left_cancel₀ hnp
        rw [hmul]
        have : Complex.I * ((emb (i + 1) : ℂ) + π) = Complex.I * emb (i + 1) + π * Complex.I := by
          ring
        rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
        push_cast; field_simp [hni]
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨k, hk⟩ := hexp
      have hre : emb j = emb (i + 1) + π + k * (2 * π) := by
        have hmul' : Complex.I * (emb j : ℂ) = Complex.I * ((emb (i + 1) + π + k * (2 * π) : ℝ) : ℂ) := by
          push_cast; linear_combination hk
        exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero hmul'
      have hm1 := polarAng_mem (P j - G); rw [hPang j] at hm1
      have hm2 := polarAng_mem (P (i + 1) - G); rw [hPang (i + 1)] at hm2
      have hk_cases : k = 0 ∨ k = -1 := by
        have hlo : (-2 : ℝ) < k := by nlinarith [Real.pi_pos, hm1.1, hm2.2]
        have hhi : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hm1.2, hm2.1]
        have h1' : (-2 : ℤ) < k := by exact_mod_cast hlo
        have h2' : k < (1 : ℤ) := by exact_mod_cast hhi
        omega
      rcases hk_cases with rfl | rfl
      · right; left; simpa using hre
      · right; right; push_cast at hre; linarith
  classical
  have hsub : (Finset.univ.image emb) ⊆ {emb (i + 1), emb (i + 1) + π, emb (i + 1) - π} := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact htwo j
  have hcard6 : (Finset.univ.image emb).card = 6 := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_fin]
  have hcard3 : ({emb (i + 1), emb (i + 1) + π, emb (i + 1) - π} : Finset ℝ).card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  have := Finset.card_le_card hsub
  omega

private lemma convex_six_angle_obtuse
    {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (P : Fin 6 → EuclideanSpace ℝ (Fin 2)) (G : EuclideanSpace ℝ (Fin 2))
    (δ : Fin 6 → ℝ)
    (hPA : ∀ i, P i ∈ A) (hP_inj : Function.Injective P)
    (hv_ne : ∀ i : Fin 6, P i - G ≠ 0)
    (hδ_pos : ∀ i : Fin 6, 0 < δ i) (hδ_lt_pi : ∀ i : Fin 6, δ i < π)
    (hδ_sum : ∑ i : Fin 6, δ i = 2 * π)
    (hδ_exp : ∀ i : Fin 6, toC (P (i + 1) - G) / toC (P i - G) =
      ((‖P (i + 1) - G‖ / ‖P i - G‖ : ℝ) : ℂ) * Complex.exp (Complex.I * δ i))
    (hdet_consec : ∀ i : Fin 6, 0 < det2 (P i - G) (P (i + 1) - G))
    (hconv_turn : ∀ i : Fin 6, 0 < det2 (P (i + 1) - P i) (P (i + 2) - P (i + 1))) :
    ∃ O ∈ A, ∃ P' ∈ A, ∃ Q' ∈ A, P' ≠ O ∧ Q' ≠ O ∧ P' ≠ Q' ∧
      2 * inner ℝ (P' - O) (Q' - O) + ‖P' - O‖ * ‖Q' - O‖ ≤ 0 := by
  let v : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun i => P i - G
  have hP_ne_succ : ∀ i : Fin 6, P (i + 1) - P i ≠ 0 := fun i h0 => by
    have h := hdet_consec i
    have : v (i + 1) = v i := by simp only [v]; exact sub_left_inj.mpr (sub_eq_zero.mp h0)
    rw [show P (i + 1) - G = P i - G from this] at h
    simp [det2] at h; linarith
  have hG_ne : ∀ i : Fin 6, G - P i ≠ 0 := fun i h0 =>
    hv_ne i (sub_eq_zero.mpr (sub_eq_zero.mp h0).symm)
  let α_ang : Fin 6 → ℝ := fun i => Complex.arg (toC (G - P i) / toC (P (i + 1) - P i))
  let β_ang : Fin 6 → ℝ := fun i => Complex.arg (toC (P i - P (i + 1)) / toC (G - P (i + 1)))
  have hα_range : ∀ i : Fin 6, 0 < α_ang i ∧ α_ang i < π := by
    intro i
    apply arg_pos_of_det2_pos (hP_ne_succ i) (hG_ne i)
    have : det2 (P (i + 1) - P i) (G - P i) = det2 (P i - G) (P (i + 1) - G) := by
      simp only [det2, PiLp.sub_apply]; ring
    rw [this]; exact hdet_consec i
  have hβ_range : ∀ i : Fin 6, 0 < β_ang i ∧ β_ang i < π := by
    intro i
    apply arg_pos_of_det2_pos (hG_ne (i + 1))
      (by intro h0; exact hP_ne_succ i (sub_eq_zero.mpr (sub_eq_zero.mp h0).symm))
    have : det2 (G - P (i + 1)) (P i - P (i + 1)) = det2 (P i - G) (P (i + 1) - G) := by
      simp only [det2, PiLp.sub_apply]; ring
    rw [this]; exact hdet_consec i
  have htri_sum : ∀ i : Fin 6, α_ang i + β_ang i + δ i = π := by
    intro i
    have hz1 := Complex.norm_mul_exp_arg_mul_I (toC (G - P i) / toC (P (i + 1) - P i))
    have hz2 := Complex.norm_mul_exp_arg_mul_I (toC (P i - P (i + 1)) / toC (G - P (i + 1)))
    have hz3 := hδ_exp i
    have hG1 : toC (G - P i) = -toC (v i) := by apply Complex.ext <;> simp [toC, v]
    have hG2 : toC (G - P (i + 1)) = -toC (v (i + 1)) := by apply Complex.ext <;> simp [toC, v]
    have hP12 : toC (P i - P (i + 1)) = -toC (P (i + 1) - P i) := by apply Complex.ext <;> simp [toC]
    have hprod_z : (toC (G - P i) / toC (P (i + 1) - P i)) *
        (toC (P i - P (i + 1)) / toC (G - P (i + 1))) * (toC (v (i + 1)) / toC (v i)) = -1 := by
      rw [hG1, hG2, hP12]
      have hne1 : toC (v i) ≠ 0 := toC_ne_zero (hv_ne i)
      have hne2 : toC (v (i + 1)) ≠ 0 := toC_ne_zero (hv_ne (i + 1))
      have hne3 : toC (P (i + 1) - P i) ≠ 0 := toC_ne_zero (hP_ne_succ i)
      field_simp [hne1, hne2, hne3]
    have hprod_n : ‖toC (G - P i) / toC (P (i + 1) - P i)‖ *
        ‖toC (P i - P (i + 1)) / toC (G - P (i + 1))‖ * (‖v (i + 1)‖ / ‖v i‖) = 1 := by
      simp only [norm_div, toC_norm]
      have hn1 : ‖G - P i‖ = ‖v i‖ := by rw [show G - P i = -v i by simp only [v]; abel, norm_neg]
      have hn2 : ‖G - P (i + 1)‖ = ‖v (i + 1)‖ := by rw [show G - P (i + 1) = -v (i + 1) by simp only [v]; abel, norm_neg]
      have hn3 : ‖P i - P (i + 1)‖ = ‖P (i + 1) - P i‖ := norm_sub_rev _ _
      rw [hn1, hn2, hn3]
      have hne1 : ‖v i‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr (hv_ne i))
      have hne2 : ‖v (i + 1)‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr (hv_ne (i + 1)))
      have hne3 : ‖P (i + 1) - P i‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr (hP_ne_succ i))
      field_simp [hne1, hne2, hne3]
    have hexp_neg1 : Complex.exp (Complex.I * (α_ang i + β_ang i + δ i)) = -1 := by
      have hexp : Complex.exp (Complex.I * (α_ang i + β_ang i + δ i)) =
          Complex.exp (α_ang i * Complex.I) * Complex.exp (β_ang i * Complex.I) * Complex.exp (Complex.I * δ i) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have hcomb : ((‖toC (G - P i) / toC (P (i + 1) - P i)‖ *
          ‖toC (P i - P (i + 1)) / toC (G - P (i + 1))‖ * (‖v (i + 1)‖ / ‖v i‖) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (α_ang i + β_ang i + δ i)) = -1 := by
        rw [hexp]
        push_cast
        calc (‖toC (G - P i) / toC (P (i + 1) - P i)‖ : ℂ) *
              ‖toC (P i - P (i + 1)) / toC (G - P (i + 1))‖ * (‖v (i + 1)‖ / ‖v i‖) *
              (Complex.exp (α_ang i * Complex.I) * Complex.exp (β_ang i * Complex.I) * Complex.exp (Complex.I * δ i))
            = (‖toC (G - P i) / toC (P (i + 1) - P i)‖ * Complex.exp (α_ang i * Complex.I)) *
              (‖toC (P i - P (i + 1)) / toC (G - P (i + 1))‖ * Complex.exp (β_ang i * Complex.I)) *
              (((‖v (i + 1)‖ / ‖v i‖ : ℝ) : ℂ) * Complex.exp (Complex.I * δ i)) := by push_cast; ring
          _ = (toC (G - P i) / toC (P (i + 1) - P i)) *
              (toC (P i - P (i + 1)) / toC (G - P (i + 1))) * (toC (v (i + 1)) / toC (v i)) := by
                rw [hz1, hz2, ← hz3]
          _ = -1 := hprod_z
      rw [hprod_n, Complex.ofReal_one, one_mul] at hcomb
      exact hcomb
    have hexp_1 : Complex.exp (Complex.I * ((α_ang i : ℂ) + β_ang i + δ i - π)) = 1 := by
      have : Complex.I * ((α_ang i : ℂ) + β_ang i + δ i - π) =
          Complex.I * ((α_ang i : ℂ) + β_ang i + δ i) - π * Complex.I := by ring
      rw [this, Complex.exp_sub, hexp_neg1, Complex.exp_pi_mul_I]
      norm_num
    rw [Complex.exp_eq_one_iff] at hexp_1
    obtain ⟨k, hk⟩ := hexp_1
    have hre : α_ang i + β_ang i + δ i - π = k * (2 * π) := by
      have hmul : Complex.I * ((α_ang i + β_ang i + δ i - π : ℝ) : ℂ) =
          Complex.I * ((k * (2 * π) : ℝ) : ℂ) := by push_cast; linear_combination hk
      exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero hmul
    have hk0 : k = 0 := by
      have hlo : (-1 : ℝ) < k := by nlinarith [Real.pi_pos, (hα_range i).1, (hβ_range i).1, hδ_pos i]
      have hhi : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, (hα_range i).2, (hβ_range i).2, hδ_lt_pi i]
      have h1' : (-1 : ℤ) < k := by exact_mod_cast hlo
      have h2' : k < (1 : ℤ) := by exact_mod_cast hhi
      omega
    rw [hk0] at hre; simp at hre; linarith
  have hsum_int : ∑ i : Fin 6, (α_ang i + β_ang (i - 1)) = 4 * π := by
    have h1 : ∑ i : Fin 6, (α_ang i + β_ang i + δ i) = 6 * π := by
      rw [Finset.sum_congr rfl (fun i _ => htri_sum i), Finset.sum_const, Finset.card_fin]
      simp
    have h2 : ∑ i : Fin 6, β_ang (i - 1) = ∑ i : Fin 6, β_ang i :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin 6)) _ _ (fun _ => rfl)
    rw [Finset.sum_add_distrib, h2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hδ_sum] at h1
    linarith
  have hex_i : ∃ i : Fin 6, 2 * π / 3 ≤ α_ang i + β_ang (i - 1) := by
    by_contra hall
    push_neg at hall
    have hlt : ∑ i : Fin 6, (α_ang i + β_ang (i - 1)) < ∑ _i : Fin 6, (2 * π / 3) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hall i)
    rw [Finset.sum_const, Finset.card_fin] at hlt
    simp at hlt
    linarith [hsum_int]
  obtain ⟨i, hi_ge⟩ := hex_i
  have hP_ne_prev : P (i - 1) - P i ≠ 0 := by
    have : i - 1 + 1 = i := sub_add_cancel i 1
    intro h0
    apply hP_ne_succ (i - 1)
    rw [this]; exact sub_eq_zero.mpr (sub_eq_zero.mp h0).symm
  have hP_prev_ne_next : P (i + 1) ≠ P (i - 1) := fun h => by
    have := hP_inj h
    fin_cases i <;> exact absurd this (by decide)
  have hP_next_ne : P (i + 1) ≠ P i := sub_ne_zero.mp (hP_ne_succ i)
  have hP_prev_ne : P (i - 1) ≠ P i := sub_ne_zero.mp hP_ne_prev
  have hdet_vert : 0 < det2 (P (i + 1) - P i) (P (i - 1) - P i) := by
    have hturn := hconv_turn (i - 1)
    have h1 : i - 1 + 1 = i := sub_add_cancel i 1
    have h2 : i - 1 + 2 = i + 1 := by fin_cases i <;> decide
    rw [h1, h2] at hturn
    have : det2 (P (i + 1) - P i) (P (i - 1) - P i) = det2 (P i - P (i - 1)) (P (i + 1) - P i) := by
      simp only [det2, PiLp.sub_apply]; ring
    rw [this]; exact hturn
  have hprod_vert : toC (P (i - 1) - P i) / toC (P (i + 1) - P i) =
      ((‖P (i - 1) - P i‖ / ‖P (i + 1) - P i‖ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (α_ang i + β_ang (i - 1))) := by
    have hz1 := Complex.norm_mul_exp_arg_mul_I (toC (G - P i) / toC (P (i + 1) - P i))
    have hz2 := Complex.norm_mul_exp_arg_mul_I (toC (P (i - 1) - P i) / toC (G - P i))
    have hβ_eq : Complex.arg (toC (P (i - 1) - P i) / toC (G - P i)) = β_ang (i - 1) := by
      simp only [β_ang, sub_add_cancel]
    rw [hβ_eq] at hz2
    have hGne : toC (G - P i) ≠ 0 := toC_ne_zero (hG_ne i)
    have hdiv_prod : toC (P (i - 1) - P i) / toC (P (i + 1) - P i) =
        (toC (G - P i) / toC (P (i + 1) - P i)) * (toC (P (i - 1) - P i) / toC (G - P i)) := by
      field_simp [hGne, toC_ne_zero (hP_ne_succ i)]
    have hnorm_prod : ‖toC (G - P i) / toC (P (i + 1) - P i)‖ *
        ‖toC (P (i - 1) - P i) / toC (G - P i)‖ = ‖P (i - 1) - P i‖ / ‖P (i + 1) - P i‖ := by
      simp only [norm_div, toC_norm]
      have hGpos : 0 < ‖G - P i‖ := norm_pos_iff.mpr (hG_ne i)
      field_simp [ne_of_gt hGpos, ne_of_gt (norm_pos_iff.mpr (hP_ne_succ i))]
    rw [hdiv_prod, ← hz1, ← hz2]
    have hexp : Complex.exp (Complex.I * (α_ang i + β_ang (i - 1))) =
        Complex.exp (α_ang i * Complex.I) * Complex.exp (β_ang (i - 1) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp, ← hnorm_prod]
    push_cast; ring
  have hsum_lt_pi : α_ang i + β_ang (i - 1) < π := by
    have him := (toC_div_re_im (v := P (i - 1) - P i) (hP_ne_succ i)).2
    have him2 : (toC (P (i - 1) - P i) / toC (P (i + 1) - P i)).im =
        (‖P (i - 1) - P i‖ / ‖P (i + 1) - P i‖) * Real.sin (α_ang i + β_ang (i - 1)) := by
      rw [hprod_vert, ← Complex.ofReal_add, mul_comm Complex.I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hsin_pos : 0 < Real.sin (α_ang i + β_ang (i - 1)) := by
      have h1 : det2 (P (i + 1) - P i) (P (i - 1) - P i) / ‖P (i + 1) - P i‖ ^ 2 =
          (‖P (i - 1) - P i‖ / ‖P (i + 1) - P i‖) * Real.sin (α_ang i + β_ang (i - 1)) :=
        him.symm.trans him2
      have hpos1 : 0 < ‖P (i + 1) - P i‖ := norm_pos_iff.mpr (hP_ne_succ i)
      have hpos2 : 0 < ‖P (i - 1) - P i‖ := norm_pos_iff.mpr hP_ne_prev
      have hdet_eq : det2 (P (i + 1) - P i) (P (i - 1) - P i) =
          ‖P (i + 1) - P i‖ * ‖P (i - 1) - P i‖ * Real.sin (α_ang i + β_ang (i - 1)) := by
        field_simp [ne_of_gt hpos1] at h1; linarith
      nlinarith [mul_pos hpos1 hpos2]
    by_contra hge
    push_neg at hge
    have hlt2pi : α_ang i + β_ang (i - 1) < 2 * π := by linarith [(hα_range i).2, (hβ_range (i - 1)).2]
    have hsin_np : Real.sin (α_ang i + β_ang (i - 1)) ≤ 0 := by
      have : Real.sin (α_ang i + β_ang (i - 1)) = -Real.sin (α_ang i + β_ang (i - 1) - π) := by
        rw [Real.sin_sub_pi]; ring
      rw [this]
      have hnn : 0 ≤ Real.sin (α_ang i + β_ang (i - 1) - π) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    linarith
  have hinner_eq : inner ℝ (P (i + 1) - P i) (P (i - 1) - P i) =
      ‖P (i + 1) - P i‖ * ‖P (i - 1) - P i‖ * Real.cos (α_ang i + β_ang (i - 1)) := by
    have hre := (toC_div_re_im (v := P (i - 1) - P i) (hP_ne_succ i)).1
    have hre2 : (toC (P (i - 1) - P i) / toC (P (i + 1) - P i)).re =
        (‖P (i - 1) - P i‖ / ‖P (i + 1) - P i‖) * Real.cos (α_ang i + β_ang (i - 1)) := by
      rw [hprod_vert, ← Complex.ofReal_add, mul_comm Complex.I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have h1 : inner ℝ (P (i + 1) - P i) (P (i - 1) - P i) / ‖P (i + 1) - P i‖ ^ 2 =
        (‖P (i - 1) - P i‖ / ‖P (i + 1) - P i‖) * Real.cos (α_ang i + β_ang (i - 1)) :=
      hre.symm.trans hre2
    have hpos1 : 0 < ‖P (i + 1) - P i‖ := norm_pos_iff.mpr (hP_ne_succ i)
    field_simp [ne_of_gt hpos1] at h1
    linarith
  refine ⟨P i, hPA i, P (i + 1), hPA (i + 1), P (i - 1), hPA (i - 1),
    hP_next_ne, hP_prev_ne, hP_prev_ne_next, ?_⟩
  rw [hinner_eq]
  have hc := cos_le_neg_half_of_angle hi_ge (le_of_lt hsum_lt_pi)
  nlinarith [mul_nonneg (norm_nonneg (P (i + 1) - P i)) (norm_nonneg (P (i - 1) - P i))]

private lemma exists_obtuse_of_convex_six {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hAcard : A.card = 6)
    (hext : ∀ O ∈ A, O ∉ convexHull ℝ ((A.erase O : Finset (EuclideanSpace ℝ (Fin 2))) : Set _)) :
    ∃ O ∈ A, ∃ P ∈ A, ∃ Q ∈ A, P ≠ O ∧ Q ≠ O ∧ P ≠ Q ∧
      2 * inner ℝ (P - O) (Q - O) + ‖P - O‖ * ‖Q - O‖ ≤ 0 := by
  let G : EuclideanSpace ℝ (Fin 2) := (1 / 6 : ℝ) • ∑ p ∈ A, p
  have hG_sum : ∑ p ∈ A, (p - G) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hAcard]
    simp only [G]
    have h6 : (6 : ℕ) • ((1 / 6 : ℝ) • ∑ p ∈ A, p) = ∑ p ∈ A, p := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
    rw [h6, sub_self]
  have hG_mem_erase : ∀ O ∈ A, (1 / 5 : ℝ) • ∑ p ∈ A.erase O, p ∈
      convexHull ℝ ((A.erase O : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
    intro O hO
    rw [Finset.convexHull_eq]
    refine ⟨fun _ => (1 / 5 : ℝ), fun _ _ => by norm_num, ?_, ?_⟩
    · rw [Finset.sum_const, Finset.card_erase_of_mem hO, hAcard]
      norm_num
    · rw [Finset.centerMass_eq_of_sum_1 _ _ (by
        rw [Finset.sum_const, Finset.card_erase_of_mem hO, hAcard]; norm_num)]
      rw [← Finset.smul_sum]
      rfl
  have hG_split : ∀ O ∈ A, G = (1 / 6 : ℝ) • O + (5 / 6 : ℝ) • ((1 / 5 : ℝ) • ∑ p ∈ A.erase O, p) := by
    intro O hO
    simp only [G]
    rw [← Finset.add_sum_erase _ _ hO, smul_add, smul_smul]
    norm_num
  have hG_ne : ∀ O ∈ A, O ≠ G := by
    intro O hO heq
    apply hext O hO
    let S' := (1 / 5 : ℝ) • ∑ p ∈ A.erase O, p
    have hsp : O = (1 / 6 : ℝ) • O + (5 / 6 : ℝ) • S' := by
      have h := hG_split O hO
      rwa [← heq] at h
    have h1 : (5 / 6 : ℝ) • O = (5 / 6 : ℝ) • S' := by
      have hsub : O - (1 / 6 : ℝ) • O = (5 / 6 : ℝ) • S' := sub_eq_of_eq_add' hsp
      calc (5 / 6 : ℝ) • O = O - (1 / 6 : ℝ) • O := by module
        _ = (5 / 6 : ℝ) • S' := hsub
    have hOeq : O = S' := smul_right_injective _ (by norm_num : (5 / 6 : ℝ) ≠ 0) h1
    have hmem : S' ∈ convexHull ℝ ((A.erase O : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) :=
      hG_mem_erase O hO
    rwa [← hOeq] at hmem
  -- Polar angles of p - G are pairwise distinct
  have hang_inj : Set.InjOn (fun p => polarAng (p - G)) (A : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro p hp q hq heq
    dsimp only at heq
    by_contra hne
    have hpG : p - G ≠ 0 := sub_ne_zero.mpr (hG_ne p hp)
    have hqG : q - G ≠ 0 := sub_ne_zero.mpr (hG_ne q hq)
    have hcol : ∃ t : ℝ, 0 < t ∧ q - G = t • (p - G) := by
      refine ⟨‖q - G‖ / ‖p - G‖, div_pos (norm_pos_iff.mpr hqG) (norm_pos_iff.mpr hpG), ?_⟩
      have h1 := polarAng_exp (p - G)
      have h2 := polarAng_exp (q - G)
      rw [heq] at h1
      have hmul : toC (q - G) = ((‖q - G‖ / ‖p - G‖ : ℝ) : ℂ) * toC (p - G) := by
        rw [← h1, ← h2]
        have hnp : (‖p - G‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hpG))
        push_cast; field_simp [hnp]
      ext i; fin_cases i
      · have := congr_arg Complex.re hmul; simpa [toC] using this
      · have := congr_arg Complex.im hmul; simpa [toC] using this
    obtain ⟨t, ht_pos, hqt⟩ := hcol
    have ht_ne1 : t ≠ 1 := by
      intro h1; rw [h1, one_smul] at hqt; exact hne (sub_left_inj.mp hqt).symm
    have hcontra_gt : ∀ {a b : EuclideanSpace ℝ (Fin 2)} {s : ℝ},
        a ∈ A → b ∈ A → a ≠ b → 1 < s → b - G = s • (a - G) → False := by
      intro a b s ha hb hab hs hbs
      apply hext a ha
      have haG : a = (1 - 1 / s) • G + (1 / s) • b := by
        have h1 : a - G = (1 / s) • (b - G) := by
          rw [hbs, smul_smul, one_div, inv_mul_cancel₀ (by linarith), one_smul]
        calc a = G + (a - G) := by abel
          _ = G + (1 / s) • (b - G) := by rw [h1]
          _ = (1 - 1 / s) • G + (1 / s) • b := by module
      let G' := (1 / 5 : ℝ) • ∑ r ∈ A.erase a, r
      have hG'_mem : G' ∈ convexHull ℝ ((A.erase a : Finset _) : Set _) := hG_mem_erase a ha
      have hb_mem : b ∈ convexHull ℝ ((A.erase a : Finset _) : Set _) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hab.symm, hb⟩))
      set α := (1 - 1 / s) * (5 / 6)
      set β := 1 / s
      have hα_nn : 0 ≤ α := by
        have : 1 / s < 1 := (div_lt_one (by linarith)).mpr hs
        simp only [α]; nlinarith
      have hβ_pos : 0 < β := div_pos zero_lt_one (by linarith)
      have hsum_pos : 0 < α + β := by linarith
      have ha_comb : (α + β) • a = α • G' + β • b := by
        have hsp := hG_split a ha
        have h1 : a = (1 - 1 / s) • ((1 / 6 : ℝ) • a + (5 / 6 : ℝ) • G') + (1 / s) • b := by
          rwa [hsp] at haG
        have hcoeff : α + β = 1 - (1 - 1 / s) * (1 / 6) := by simp only [α, β]; ring
        rw [hcoeff]
        calc (1 - (1 - 1 / s) * (1 / 6)) • a
            = a - ((1 - 1 / s) * (1 / 6)) • a := by module
          _ = ((1 - 1 / s) • ((1 / 6 : ℝ) • a + (5 / 6 : ℝ) • G') + (1 / s) • b) -
              ((1 - 1 / s) * (1 / 6)) • a := by rw [← h1]
          _ = α • G' + β • b := by simp only [α, β, smul_add, smul_smul]; module
      have ha_eq : a = (α / (α + β)) • G' + (β / (α + β)) • b := by
        have := congr_arg (fun x => (α + β)⁻¹ • x) ha_comb
        simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt hsum_pos), one_smul, smul_add] at this
        simpa [div_eq_inv_mul] using this
      have hcomb_mem : (α / (α + β)) • G' + (β / (α + β)) • b ∈
          convexHull ℝ ((A.erase a : Finset _) : Set _) :=
        (convex_convexHull ℝ _) hG'_mem hb_mem
          (div_nonneg hα_nn (le_of_lt hsum_pos))
          (div_nonneg (le_of_lt hβ_pos) (le_of_lt hsum_pos))
          (by field_simp [ne_of_gt hsum_pos])
      rwa [← ha_eq] at hcomb_mem
    rcases lt_or_gt_of_ne ht_ne1 with hlt | hgt
    · exact hcontra_gt hq hp (Ne.symm hne) (by rw [one_lt_inv₀ ht_pos]; exact hlt)
        (by rw [hqt, smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul])
    · exact hcontra_gt hp hq hne hgt hqt
  -- Order the 6 points by increasing polar angle around G
  classical
  let angSet := A.image (fun p => polarAng (p - G))
  have hangSet_card : angSet.card = 6 := by
    rw [Finset.card_image_of_injOn hang_inj, hAcard]
  let emb : Fin 6 ↪o ℝ := angSet.orderEmbOfFin hangSet_card
  have hex_P : ∀ i : Fin 6, ∃ p ∈ A, polarAng (p - G) = emb i := fun i =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem angSet hangSet_card i)
  choose P hPA hPang using hex_P
  have hP_inj : Function.Injective P := by
    intro i j heq
    have : emb i = emb j := by rw [← hPang i, ← hPang j, heq]
    exact emb.injective this
  have hP_surj : Finset.univ.image P = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hPA i
    · rw [Finset.card_image_of_injective _ hP_inj, Finset.card_fin, hAcard]
  let v : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun i => P i - G
  have hv_ne : ∀ i : Fin 6, v i ≠ 0 := fun i => sub_ne_zero.mpr (hG_ne (P i) (hPA i))
  have hv_sum : ∑ i : Fin 6, v i = 0 := by
    have h1 : ∑ i : Fin 6, v i = ∑ p ∈ Finset.univ.image P, (p - G) :=
      (Finset.sum_image (f := fun p => p - G) (fun i _ j _ h => hP_inj h)).symm
    rw [h1, hP_surj, hG_sum]
  -- Define angular gaps δ i ∈ (0, 2π) summing to 2π
  let δ : Fin 6 → ℝ := fun i =>
    if i.val + 1 < 6 then emb (i + 1) - emb i else emb 0 + 2 * π - emb i
  have hδ_pos : ∀ i : Fin 6, 0 < δ i := by
    intro i
    simp only [δ]
    split_ifs with h
    · have hlt : i < i + 1 := by
        change i.val < (i.val + 1) % 6
        rw [Nat.mod_eq_of_lt h]; omega
      linarith [emb.strictMono hlt]
    · have h0 := polarAng_mem (P 0 - G); rw [hPang 0] at h0
      have hi := polarAng_mem (P i - G); rw [hPang i] at hi
      linarith [h0.1, hi.2]
  have hδ_sum : ∑ i : Fin 6, δ i = 2 * π := by
    rw [Fin.sum_univ_six]
    dsimp only [δ]
    have h01 : (0 : Fin 6) + 1 = 1 := rfl
    have h12 : (1 : Fin 6) + 1 = 2 := rfl
    have h23 : (2 : Fin 6) + 1 = 3 := rfl
    have h34 : (3 : Fin 6) + 1 = 4 := rfl
    have h45 : (4 : Fin 6) + 1 = 5 := rfl
    rw [h01, h12, h23, h34, h45]
    norm_num
  have hδ_exp : ∀ i : Fin 6,
      toC (v (i + 1)) / toC (v i) = ((‖v (i + 1)‖ / ‖v i‖ : ℝ) : ℂ) * Complex.exp (Complex.I * δ i) := by
    intro i
    have h1 := polarAng_exp (v i)
    have h2 := polarAng_exp (v (i + 1))
    rw [show polarAng (v i) = emb i from hPang i] at h1
    rw [show polarAng (v (i + 1)) = emb (i + 1) from hPang (i + 1)] at h2
    have hne : toC (v i) ≠ 0 := toC_ne_zero (hv_ne i)
    rw [div_eq_iff hne, ← h1, ← h2]
    have hnp : (‖v i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr (hv_ne i)))
    have hexp_eq : Complex.exp (Complex.I * δ i) * Complex.exp (Complex.I * emb i) =
        Complex.exp (Complex.I * emb (i + 1)) := by
      rw [← Complex.exp_add]
      simp only [δ]
      split_ifs with h
      · congr 1; push_cast; ring
      · have hi5 : i = 5 := Fin.ext (by omega)
        have hi1 : i + 1 = 0 := by rw [hi5]; decide
        rw [hi1]
        have : Complex.I * ((emb 0 + 2 * π - emb i : ℝ) : ℂ) + Complex.I * emb i =
            Complex.I * emb 0 + 2 * π * Complex.I := by push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    calc (‖v (i + 1)‖ : ℂ) * Complex.exp (Complex.I * emb (i + 1))
        = (‖v (i + 1)‖ : ℂ) * (Complex.exp (Complex.I * δ i) * Complex.exp (Complex.I * emb i)) := by
            rw [hexp_eq]
      _ = ((‖v (i + 1)‖ / ‖v i‖ : ℝ) : ℂ) * Complex.exp (Complex.I * δ i) *
            ((‖v i‖ : ℂ) * Complex.exp (Complex.I * emb i)) := by
            push_cast; field_simp [hnp]
  have hδ_lt_pi : ∀ i : Fin 6, δ i < π :=
    fun i => convex_six_delta_lt_pi P G emb hPang hv_ne hv_sum i
  -- Consecutive determinants det2 (v i) (v (i + 1)) > 0
  have hdet_consec : ∀ i : Fin 6, 0 < det2 (v i) (v (i + 1)) := by
    intro i
    have him := (toC_div_re_im (v := v (i + 1)) (hv_ne i)).2
    have him2 : (toC (v (i + 1)) / toC (v i)).im = (‖v (i + 1)‖ / ‖v i‖) * Real.sin (δ i) := by
      rw [hδ_exp i]
      have heq : Complex.I * (δ i : ℂ) = (δ i : ℂ) * Complex.I := mul_comm _ _
      rw [heq, Complex.exp_mul_I]
      simp [Complex.mul_im, ← Complex.ofReal_sin]
    have hdet_eq : det2 (v i) (v (i + 1)) = ‖v i‖ * ‖v (i + 1)‖ * Real.sin (δ i) := by
      have hpos := norm_pos_iff.mpr (hv_ne i)
      have h1 : det2 (v i) (v (i + 1)) / ‖v i‖ ^ 2 = (‖v (i + 1)‖ / ‖v i‖) * Real.sin (δ i) :=
        him.symm.trans him2
      field_simp [ne_of_gt hpos] at h1
      linarith
    rw [hdet_eq]
    exact mul_pos (mul_pos (norm_pos_iff.mpr (hv_ne i)) (norm_pos_iff.mpr (hv_ne (i + 1))))
      (Real.sin_pos_of_pos_of_lt_pi (hδ_pos i) (hδ_lt_pi i))
  -- Convexity of the 6-gon: det2 (P (i+1) - P i) (P (i+2) - P (i+1)) > 0
  have hconv_turn : ∀ i : Fin 6, 0 < det2 (P (i + 1) - P i) (P (i + 2) - P (i + 1)) := by
    intro i
    have h1 : P (i + 1) - P i = v (i + 1) - v i := by simp only [v]; abel
    have h2 : P (i + 2) - P (i + 1) = v (i + 2) - v (i + 1) := by simp only [v]; abel
    rw [h1, h2]
    have hexp : det2 (v (i + 1) - v i) (v (i + 2) - v (i + 1)) =
        det2 (v i) (v (i + 1)) + det2 (v (i + 1)) (v (i + 2)) - det2 (v i) (v (i + 2)) := by
      simp only [det2, PiLp.sub_apply]; ring
    have hd1 : 0 < det2 (v i) (v (i + 1)) := hdet_consec i
    have hd2 : 0 < det2 (v (i + 1)) (v (i + 2)) := by
      have : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
      rw [← this]; exact hdet_consec (i + 1)
    by_cases hd13 : det2 (v i) (v (i + 2)) ≤ 0
    · linarith
    · push_neg at hd13
      by_contra hle
      push_neg at hle
      set d := det2 (v i) (v (i + 2))
      set α := det2 (v (i + 1)) (v (i + 2)) / d
      set β := det2 (v i) (v (i + 1)) / d
      have hα_pos : 0 < α := div_pos hd2 hd13
      have hβ_pos : 0 < β := div_pos hd1 hd13
      have hαβ_le : α + β ≤ 1 := by
        simp only [α, β]
        rw [← add_div, div_le_one hd13]
        linarith
      have hv_comb : v (i + 1) = α • v i + β • v (i + 2) := by
        have hcramer : (det2 (v (i + 1)) (v (i + 2))) • v i + (det2 (v i) (v (i + 1))) • v (i + 2) =
            d • v (i + 1) := by
          ext j; fin_cases j <;> simp [d, det2] <;> ring
        have h := congr_arg (fun x => d⁻¹ • x) hcramer
        simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hd13), one_smul] at h
        simpa [α, β, div_eq_inv_mul] using h.symm
      have hP_comb : P (i + 1) = α • P i + β • P (i + 2) + (1 - α - β) • G := by
        have : P (i + 1) - G = α • (P i - G) + β • (P (i + 2) - G) := hv_comb
        calc P (i + 1) = G + (P (i + 1) - G) := by abel
          _ = G + (α • (P i - G) + β • (P (i + 2) - G)) := by rw [this]
          _ = α • P i + β • P (i + 2) + (1 - α - β) • G := by module
      let G' := (1 / 5 : ℝ) • ∑ r ∈ A.erase (P (i + 1)), r
      have hG'_mem : G' ∈ convexHull ℝ ((A.erase (P (i + 1)) : Finset _) : Set _) :=
        hG_mem_erase (P (i + 1)) (hPA (i + 1))
      have hne1 : P i ≠ P (i + 1) := fun h => by
        have := hP_inj h; have : i.val = (i + 1).val := congr_arg Fin.val this
        fin_cases i <;> simp at this
      have hne2 : P (i + 2) ≠ P (i + 1) := fun h => by
        have := hP_inj h; have : (i + 2).val = (i + 1).val := congr_arg Fin.val this
        fin_cases i <;> simp at this
      have hPi_mem : P i ∈ convexHull ℝ ((A.erase (P (i + 1)) : Finset _) : Set _) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne1, hPA i⟩))
      have hPi2_mem : P (i + 2) ∈ convexHull ℝ ((A.erase (P (i + 1)) : Finset _) : Set _) :=
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne2, hPA (i + 2)⟩))
      set γ := (1 - α - β) * (5 / 6)
      have hγ_nn : 0 ≤ γ := by simp only [γ]; nlinarith
      have hden_pos : 0 < α + β + γ := by linarith
      have hcomb2 : (α + β + γ) • P (i + 1) = α • P i + β • P (i + 2) + γ • G' := by
        have hsp := hG_split (P (i + 1)) (hPA (i + 1))
        have h1 : P (i + 1) = α • P i + β • P (i + 2) +
            (1 - α - β) • ((1 / 6 : ℝ) • P (i + 1) + (5 / 6 : ℝ) • G') := by
          rwa [hsp] at hP_comb
        have hcoeff : α + β + γ = 1 - (1 - α - β) * (1 / 6) := by simp only [γ]; ring
        rw [hcoeff]
        calc (1 - (1 - α - β) * (1 / 6)) • P (i + 1)
            = P (i + 1) - ((1 - α - β) * (1 / 6)) • P (i + 1) := by module
          _ = (α • P i + β • P (i + 2) + (1 - α - β) • ((1 / 6 : ℝ) • P (i + 1) + (5 / 6 : ℝ) • G')) -
              ((1 - α - β) * (1 / 6)) • P (i + 1) := by rw [← h1]
          _ = α • P i + β • P (i + 2) + γ • G' := by simp only [γ, smul_add, smul_smul]; module
      apply hext (P (i + 1)) (hPA (i + 1))
      have hmid_mem : (α / (α + β)) • P i + (β / (α + β)) • P (i + 2) ∈
          convexHull ℝ ((A.erase (P (i + 1)) : Finset _) : Set _) :=
        (convex_convexHull ℝ _) hPi_mem hPi2_mem
          (div_nonneg (le_of_lt hα_pos) (by linarith))
          (div_nonneg (le_of_lt hβ_pos) (by linarith))
          (by field_simp [show α + β ≠ 0 by linarith])
      have hfull_mem := (convex_convexHull ℝ _) hmid_mem hG'_mem
        (div_nonneg (by linarith : 0 ≤ α + β) (le_of_lt hden_pos))
        (div_nonneg hγ_nn (le_of_lt hden_pos))
        (by field_simp [ne_of_gt hden_pos])
      convert hfull_mem using 1
      have hsc := congr_arg (fun x => (α + β + γ)⁻¹ • x) hcomb2
      simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt hden_pos), one_smul, smul_add] at hsc
      rw [hsc]
      have h1' : (α + β) / (α + β + γ) * (α / (α + β)) = (α + β + γ)⁻¹ * α := by
        field_simp [show α + β ≠ 0 by linarith, ne_of_gt hden_pos]
      have h2' : (α + β) / (α + β + γ) * (β / (α + β)) = (α + β + γ)⁻¹ * β := by
        field_simp [show α + β ≠ 0 by linarith, ne_of_gt hden_pos]
      have h3' : γ / (α + β + γ) = (α + β + γ)⁻¹ * γ := by ring
      conv_rhs => rw [smul_add, smul_smul, smul_smul, h1', h2', h3']
  exact convex_six_angle_obtuse P G δ hPA hP_inj hv_ne hδ_pos hδ_lt_pi hδ_sum hδ_exp hdet_consec hconv_turn

theorem putnam_1964_a1 (A : Finset (EuclideanSpace ℝ (Fin 2)))
(hAcard : A.card = 6)
(dists : Set ℝ)
(hdists : dists = {d : ℝ | ∃ a b : EuclideanSpace ℝ (Fin 2), a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ d = dist a b})
: (sSup dists / sInf dists ≥ Real.sqrt 3) := by
  have hobtuse : ∃ O ∈ A, ∃ P ∈ A, ∃ Q ∈ A, P ≠ O ∧ Q ≠ O ∧ P ≠ Q ∧
      2 * inner ℝ (P - O) (Q - O) + ‖P - O‖ * ‖Q - O‖ ≤ 0 := by
    by_cases hint : ∃ O ∈ A, O ∈ convexHull ℝ ((A.erase O : Finset (EuclideanSpace ℝ (Fin 2))) : Set _)
    · obtain ⟨O, hO, hmem⟩ := hint
      obtain ⟨P, hP, Q, hQ, hPO, hQO, hPQ, hineq⟩ := exists_obtuse_of_pos_comb hO hmem
      exact ⟨O, hO, P, hP, Q, hQ, hPO, hQO, hPQ, hineq⟩
    · push_neg at hint
      exact exists_obtuse_of_convex_six hAcard hint
  obtain ⟨O, hO, P, hP, Q, hQ, hPO, hQO, hPQ, hineq⟩ := hobtuse
  have hdists_fin : dists.Finite := by
    rw [hdists]
    refine ((A ×ˢ A).finite_toSet.image (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => dist p.1 p.2)).subset ?_
    rintro d ⟨a, b, ha, hb, _, rfl⟩
    exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha, hb⟩), rfl⟩
  have hdists_ne : dists.Nonempty := by
    rw [hdists]
    exact ⟨dist P O, P, O, hP, hO, hPO, rfl⟩
  have hdists_bddAbove : BddAbove dists := hdists_fin.bddAbove
  have hdists_bddBelow : BddBelow dists := hdists_fin.bddBelow
  have hinf_pos : 0 < sInf dists := by
    classical
    let df : Finset ℝ := hdists_fin.toFinset
    have hdf_ne : df.Nonempty := by
      obtain ⟨x, hx⟩ := hdists_ne
      exact ⟨x, hdists_fin.mem_toFinset.mpr hx⟩
    let d := df.min' hdf_ne
    have hd_mem : d ∈ dists := hdists_fin.mem_toFinset.mp (Finset.min'_mem df hdf_ne)
    have hmin_eq : sInf dists = d :=
      le_antisymm (csInf_le hdists_bddBelow hd_mem)
        (le_csInf hdists_ne (fun x hx => Finset.min'_le df x (hdists_fin.mem_toFinset.mpr hx)))
    rw [hmin_eq]
    rw [hdists] at hd_mem
    obtain ⟨a, b, _, _, hab, hdeq⟩ := hd_mem
    rw [hdeq]
    exact dist_pos.mpr hab
  have hPO_mem : dist P O ∈ dists := by rw [hdists]; exact ⟨P, O, hP, hO, hPO, rfl⟩
  have hQO_mem : dist Q O ∈ dists := by rw [hdists]; exact ⟨Q, O, hQ, hO, hQO, rfl⟩
  have hPQ_mem : dist P Q ∈ dists := by rw [hdists]; exact ⟨P, Q, hP, hQ, hPQ, rfl⟩
  have hd1 : sInf dists ≤ ‖P - O‖ := by rw [← dist_eq_norm]; exact csInf_le hdists_bddBelow hPO_mem
  have hd2 : sInf dists ≤ ‖Q - O‖ := by rw [← dist_eq_norm]; exact csInf_le hdists_bddBelow hQO_mem
  have hD : ‖P - Q‖ ≤ sSup dists := by rw [← dist_eq_norm]; exact le_csSup hdists_bddAbove hPQ_mem
  have hPQ_sq : ‖P - Q‖ ^ 2 = ‖P - O‖ ^ 2 + ‖Q - O‖ ^ 2 - 2 * inner ℝ (P - O) (Q - O) := by
    have : P - Q = (P - O) - (Q - O) := by abel
    rw [this, norm_sub_sq_real]
    ring
  have h3d : 3 * (sInf dists) ^ 2 ≤ (sSup dists) ^ 2 := by
    have h1 : 3 * (sInf dists) ^ 2 ≤ ‖P - O‖ ^ 2 + ‖Q - O‖ ^ 2 + ‖P - O‖ * ‖Q - O‖ := by
      nlinarith [hinf_pos, hd1, hd2]
    have h2 : ‖P - O‖ ^ 2 + ‖Q - O‖ ^ 2 + ‖P - O‖ * ‖Q - O‖ ≤ ‖P - Q‖ ^ 2 := by linarith
    have h3 : ‖P - Q‖ ^ 2 ≤ (sSup dists) ^ 2 := by nlinarith [norm_nonneg (P - Q), hD]
    linarith
  have hD_nonneg : 0 ≤ sSup dists := le_trans (norm_nonneg _) hD
  rw [ge_iff_le, le_div_iff₀ hinf_pos]
  have hsq : (Real.sqrt 3 * sInf dists) ^ 2 ≤ (sSup dists) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact h3d
  nlinarith [Real.sqrt_nonneg 3, hinf_pos, hD_nonneg]
