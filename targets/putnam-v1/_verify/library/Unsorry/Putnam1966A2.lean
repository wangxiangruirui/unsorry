import Mathlib

private def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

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
      ext i
      fin_cases i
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
    (huniq : ∃! P : EuclideanSpace ℝ (Fin 2), dist I P = r ∧ Collinear ℝ ({P, B, C} : Set _)) :
    |det2 (I - B) (C - B)| = dist B C * r := by
  have hd_pos : 0 < dist B C := dist_pos.mpr hBC
  have hL2 : (C - B) 0 ^ 2 + (C - B) 1 ^ 2 = dist B C ^ 2 := by
    rw [dist_sq_eq]
    simp only [PiLp.sub_apply]
    ring
  have hL2_pos : 0 < (C - B) 0 ^ 2 + (C - B) 1 ^ 2 := by
    rw [hL2]; positivity
  set v := C - B
  set t₀ : ℝ := ((I 0 - B 0) * v 0 + (I 1 - B 1) * v 1) / (v 0 ^ 2 + v 1 ^ 2)
  set d : ℝ := |det2 (I - B) v| / dist B C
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
  rcases huniq with ⟨P₀, ⟨hP₀_dist, hP₀_col⟩, hP₀_uniq⟩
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
    have h1 : Q₁ = P₀ := hP₀_uniq Q₁ ⟨hQ1_dist, collinear_line_param B C (t₀ + δ)⟩
    have h2 : Q₂ = P₀ := hP₀_uniq Q₂ ⟨hQ2_dist, collinear_line_param B C (t₀ - δ)⟩
    have h12 : Q₁ = Q₂ := h1.trans h2.symm
    have hsub : (2 * δ) • v = 0 := by
      have : Q₁ - Q₂ = 0 := sub_eq_zero.mpr h12
      dsimp only [Q₁, Q₂] at this
      rw [add_sub_add_left_eq_sub, ← sub_smul] at this
      convert this using 2
      ring
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hBC.symm
    rcases smul_eq_zero.mp hsub with h2δ | hv0
    · linarith
    · exact hv_ne hv0
  dsimp only [d] at hd_eq_r
  exact (div_eq_iff hd_pos.ne').mp hd_eq_r |>.trans (mul_comm _ _)

private lemma mem_convexHull_triple {A B C I : EuclideanSpace ℝ (Fin 2)}
    (hI : I ∈ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
      I = u • A + v • B + w • C := by
  let T : Set (EuclideanSpace ℝ (Fin 2)) :=
    {X | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧ X = u • A + v • B + w • C}
  have hconv : Convex ℝ T := by
    intro X hX Y hY s t hs ht hst
    rcases hX with ⟨u₁, v₁, w₁, hu₁, hv₁, hw₁, hsum₁, rfl⟩
    rcases hY with ⟨u₂, v₂, w₂, hu₂, hv₂, hw₂, hsum₂, rfl⟩
    refine ⟨s * u₁ + t * u₂, s * v₁ + t * v₂, s * w₁ + t * w₂,
      by positivity, by positivity, by positivity, by nlinarith, ?_⟩
    simp only [smul_add, smul_smul, add_smul]
    abel
  have hsub : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ T := by
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  exact convexHull_min hsub hconv hI

theorem putnam_1966_a2 (r : ℝ)
(A B C : EuclideanSpace ℝ (Fin 2))
(hABC : ¬Collinear ℝ {A, B, C})
(a b c p : ℝ)
(ha : a = dist B C)
(hb : b = dist C A)
(hc : c = dist A B)
(hp : p = (dist B C + dist C A + dist A B)/2)
(hr : ∃ I : EuclideanSpace ℝ (Fin 2),
(∃! P : EuclideanSpace ℝ (Fin 2), dist I P = r ∧ Collinear ℝ {P, B, C}) ∧
(∃! Q : EuclideanSpace ℝ (Fin 2), dist I Q = r ∧ Collinear ℝ {Q, C, A}) ∧
(∃! R : EuclideanSpace ℝ (Fin 2), dist I R = r ∧ Collinear ℝ {R, A, B}) ∧
(∀ Z : EuclideanSpace ℝ (Fin 2), dist I Z ≤ r → Z ∈ convexHull ℝ {A, B, C}))
: 1/(p - a)^2 + 1/(p - b)^2 + 1/(p - c)^2 ≥ 1/r^2 := by
  have hdet_ne : det2 (B - A) (C - A) ≠ 0 := det2_ne_zero_of_not_collinear hABC
  have hBC : B ≠ C := by
    intro h; rw [h] at hABC; apply hABC
    have : ({A, C, C} : Set _) = {A, C} := by ext x; simp
    rw [this]; exact collinear_pair ℝ A C
  have hCA : C ≠ A := by
    intro h; rw [h] at hABC; apply hABC
    have : ({A, B, A} : Set _) = {A, B} := by ext x; simp [or_comm]
    rw [this]; exact collinear_pair ℝ A B
  have hAB : A ≠ B := by
    intro h; rw [h] at hABC; apply hABC
    have : ({B, B, C} : Set _) = {B, C} := by ext x; simp
    rw [this]; exact collinear_pair ℝ B C
  rcases hr with ⟨I, hP, hQ, hR, hball⟩
  have hd_BC : |det2 (I - B) (C - B)| = dist B C * r := dist_line_eq_of_unique_tangent hBC hP
  have hd_CA : |det2 (I - C) (A - C)| = dist C A * r := dist_line_eq_of_unique_tangent hCA hQ
  have hd_AB : |det2 (I - A) (B - A)| = dist A B * r := dist_line_eq_of_unique_tangent hAB hR
  have hr_nonneg : 0 ≤ r := by
    rcases hP with ⟨P, ⟨hdist, _⟩, _⟩
    rw [← hdist]; exact dist_nonneg
  have hI_mem : I ∈ convexHull ℝ ({A, B, C} : Set _) := hball I (by simpa using hr_nonneg)
  rcases mem_convexHull_triple hI_mem with ⟨u, v, w, hu, hv, hw, huvw, hIeq⟩
  set Δ : ℝ := |det2 (B - A) (C - A)|
  have hΔ_pos : 0 < Δ := abs_pos.mpr hdet_ne
  have hdet_u : det2 (I - B) (C - B) = -u * det2 (B - A) (C - A) := by
    simp only [det2, hIeq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hv' : v = 1 - u - w := by linarith
    rw [hv']; ring
  have hdet_v : det2 (I - C) (A - C) = -v * det2 (B - A) (C - A) := by
    simp only [det2, hIeq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hw' : w = 1 - u - v := by linarith
    rw [hw']; ring
  have hdet_w : det2 (I - A) (B - A) = -w * det2 (B - A) (C - A) := by
    simp only [det2, hIeq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hu' : u = 1 - v - w := by linarith
    rw [hu']; ring
  have huΔ : u * Δ = a * r := by
    rw [ha, ← hd_BC, hdet_u, abs_mul, abs_neg, abs_of_nonneg hu]
  have hvΔ : v * Δ = b * r := by
    rw [hb, ← hd_CA, hdet_v, abs_mul, abs_neg, abs_of_nonneg hv]
  have hwΔ : w * Δ = c * r := by
    rw [hc, ← hd_AB, hdet_w, abs_mul, abs_neg, abs_of_nonneg hw]
  have hΔ_eq : Δ = 2 * p * r := by
    have hp' : 2 * p = a + b + c := by rw [hp, ha, hb, hc]; ring
    nlinarith
  have ha_pos : 0 < a := by rw [ha]; exact dist_pos.mpr hBC
  have hb_pos : 0 < b := by rw [hb]; exact dist_pos.mpr hCA
  have hc_pos : 0 < c := by rw [hc]; exact dist_pos.mpr hAB
  have hp_pos : 0 < p := by rw [hp, ← ha, ← hb, ← hc]; linarith
  have hr_pos : 0 < r := by nlinarith
  have hHeron : Δ ^ 2 = 4 * p * (p - a) * (p - b) * (p - c) := by
    have ha2 : a ^ 2 = (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2 := by rw [ha, dist_sq_eq]
    have hb2 : b ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by rw [hb, dist_sq_eq]
    have hc2 : c ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by rw [hc, dist_sq_eq]
    have hΔ2 : Δ ^ 2 = ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) ^ 2 := by
      dsimp only [Δ, det2]
      rw [sq_abs]
      simp only [PiLp.sub_apply]
    have hpoly : 4 * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) ^ 2 =
        2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - (a ^ 2) ^ 2 - (b ^ 2) ^ 2 - (c ^ 2) ^ 2 := by
      rw [ha2, hb2, hc2]; ring
    have hpoly' : 4 * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) ^ 2 =
        2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4 := by
      linarith only [hpoly, show (a ^ 2) ^ 2 = a ^ 4 by ring, show (b ^ 2) ^ 2 = b ^ 4 by ring, show (c ^ 2) ^ 2 = c ^ 4 by ring]
    have hhp : 2 * p = a + b + c := by rw [hp, ha, hb, hc]; ring
    have hheron2 : 16 * p * (p - a) * (p - b) * (p - c) =
        2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4 := by
      have hp_eq : p = (a + b + c) / 2 := by linarith only [hhp]
      rw [hp_eq]; ring
    linarith only [hΔ2, hpoly', hheron2]
  set x := p - a
  set y := p - b
  set z := p - c
  have hxyz_sum : x + y + z = p := by
    dsimp only [x, y, z]; rw [hp, ha, hb, hc]; ring
  have hxy : x + y = c := by dsimp only [x, y]; rw [hp, ha, hb, hc]; ring
  have hyz : y + z = a := by dsimp only [y, z]; rw [hp, ha, hb, hc]; ring
  have hzx : z + x = b := by dsimp only [z, x]; rw [hp, ha, hb, hc]; ring
  have hpr2 : p * r ^ 2 = x * y * z := by
    have h4 : 4 * p ^ 2 * r ^ 2 = 4 * p * x * y * z := by
      calc 4 * p ^ 2 * r ^ 2 = Δ ^ 2 := by rw [hΔ_eq]; ring
        _ = 4 * p * x * y * z := by rw [hHeron]
    have hmul : (4 * p) * (p * r ^ 2) = (4 * p) * (x * y * z) := by
      linarith only [h4, show (4 * p) * (p * r ^ 2) = 4 * p ^ 2 * r ^ 2 by ring,
        show (4 * p) * (x * y * z) = 4 * p * x * y * z by ring]
    exact mul_left_cancel₀ (by positivity) hmul
  have hxyz_pos : 0 < x * y * z := by rw [← hpr2]; positivity
  have hx_pos : 0 < x := by
    by_contra hx; push_neg at hx
    have hy_pos : 0 < y := by linarith only [hx, hxy, hc_pos]
    have hz_pos : 0 < z := by linarith only [hx, hzx, hb_pos]
    have hle : x * y * z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx hy_pos.le) hz_pos.le
    linarith only [hxyz_pos, hle]
  have hy_pos : 0 < y := by
    by_contra hy; push_neg at hy
    have hz_pos : 0 < z := by linarith only [hy, hyz, ha_pos]
    have hle : x * y * z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx_pos.le hy) hz_pos.le
    linarith only [hxyz_pos, hle]
  have hz_pos : 0 < z := by
    by_contra hz; push_neg at hz
    have hle : x * y * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx_pos.le hy_pos.le) hz
    linarith only [hxyz_pos, hle]
  have hinv : 1 / r ^ 2 = 1 / (y * z) + 1 / (z * x) + 1 / (x * y) := by
    have hr2 : r ^ 2 = x * y * z / p := by
      rw [eq_div_iff hp_pos.ne', mul_comm]; exact hpr2
    rw [hr2, one_div_div, ← hxyz_sum]
    field_simp [hx_pos.ne', hy_pos.ne', hz_pos.ne']
  rw [ge_iff_le, hinv]
  have hsq : 0 ≤ (1 / x - 1 / y) ^ 2 + (1 / y - 1 / z) ^ 2 + (1 / z - 1 / x) ^ 2 := by positivity
  have hid : (1 / x - 1 / y) ^ 2 + (1 / y - 1 / z) ^ 2 + (1 / z - 1 / x) ^ 2 =
      2 * (1 / x ^ 2 + 1 / y ^ 2 + 1 / z ^ 2 - (1 / (y * z) + 1 / (z * x) + 1 / (x * y))) := by
    field_simp [hx_pos.ne', hy_pos.ne', hz_pos.ne']
    ring
  linarith only [hsq, hid]
