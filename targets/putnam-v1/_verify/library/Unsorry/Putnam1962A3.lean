import Mathlib

open MeasureTheory

private lemma linear_indep_of_not_collinear {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∀ a b : ℝ, a • (B - A) + b • (C - A) = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  by_cases ha : a = 0
  · refine ⟨ha, ?_⟩
    subst ha
    simp only [zero_smul, zero_add] at hab
    by_contra hb
    have hCA : C - A = 0 := (smul_eq_zero.mp hab).resolve_left hb
    have hCeq : C = A := sub_eq_zero.mp hCA
    apply hABC
    rw [collinear_iff_of_mem (Set.mem_insert A {B, C})]
    refine ⟨B - A, fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp
    · rw [hp]; exact ⟨0, by simp⟩
    · rw [hp]; exact ⟨1, by simp⟩
    · rw [hp, hCeq]; exact ⟨0, by simp⟩
  · exfalso
    apply hABC
    rw [collinear_iff_of_mem (Set.mem_insert A {B, C})]
    refine ⟨C - A, fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp
    · rw [hp]; exact ⟨0, by simp⟩
    · rw [hp]
      refine ⟨-b / a, ?_⟩
      have hBA : a • (B - A) = (-b) • (C - A) := by
        have := eq_neg_of_add_eq_zero_left hab
        simpa [neg_smul] using this
      have hBA' : B - A = (-b / a) • (C - A) := by
        rw [div_eq_inv_mul, mul_smul, ← hBA, inv_smul_smul₀ ha]
      rw [← hBA']
      simp only [vadd_eq_add]
      abel
    · rw [hp]; exact ⟨1, by simp⟩

private lemma seg_ratio_eq {X Y Z : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hk : 0 < k) (hXY : X ≠ Y) (hZ : Z ∈ segment ℝ X Y ∧ dist Y Z / dist Z X = k) :
    Z = (k / (k + 1)) • X + (1 / (k + 1)) • Y := by
  obtain ⟨s, t, hs, ht, hst, hZeq⟩ := hZ.1
  have hYZ : Y - Z = s • (Y - X) := by
    rw [← hZeq]
    have h1 : Y = (s + t) • Y := by rw [hst, one_smul]
    calc Y - (s • X + t • Y) = (s + t) • Y - (s • X + t • Y) := by rw [← h1]
      _ = s • (Y - X) := by module
  have hZX : Z - X = t • (Y - X) := by
    rw [← hZeq]
    have h1 : X = (s + t) • X := by rw [hst, one_smul]
    calc s • X + t • Y - X = s • X + t • Y - (s + t) • X := by rw [← h1]
      _ = t • (Y - X) := by module
  have hd1 : dist Y Z = s * ‖Y - X‖ := by
    rw [dist_eq_norm, hYZ, norm_smul, Real.norm_of_nonneg hs]
  have hd2 : dist Z X = t * ‖Y - X‖ := by
    rw [dist_eq_norm, hZX, norm_smul, Real.norm_of_nonneg ht]
  have hnorm_pos : 0 < ‖Y - X‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hXY.symm)
  have hrat : s / t = k := by
    have h := hZ.2
    rw [hd1, hd2, mul_div_mul_right _ _ (ne_of_gt hnorm_pos)] at h
    exact h
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, div_zero] at hrat
    linarith
  have hs_eq : s = k * t := (div_eq_iff ht_ne).mp hrat
  have hkp1 : k + 1 ≠ 0 := by linarith
  have ht_val : t = 1 / (k + 1) := by
    have : (k + 1) * t = 1 := by linarith
    exact eq_div_of_mul_eq hkp1 (by linarith)
  have hs_val : s = k / (k + 1) := by
    rw [hs_eq, ht_val]
    ring
  rw [← hZeq, hs_val, ht_val]

private lemma cevian_bary {A B C B' C' P : EuclideanSpace ℝ (Fin 2)} {k : ℝ}
    (hk : 0 < k)
    (hlin : ∀ a b : ℝ, a • (B - A) + b • (C - A) = 0 → a = 0 ∧ b = 0)
    (hB' : B' = (k / (k + 1)) • C + (1 / (k + 1)) • A)
    (hC' : C' = (k / (k + 1)) • A + (1 / (k + 1)) • B)
    (hP1 : P ∈ segment ℝ B B') (hP2 : P ∈ segment ℝ C C') :
    P = (k / (k ^ 2 + k + 1)) • A + (1 / (k ^ 2 + k + 1)) • B + (k ^ 2 / (k ^ 2 + k + 1)) • C := by
  have hkp1 : k + 1 ≠ 0 := by linarith
  have hD_ne : k ^ 2 + k + 1 ≠ 0 := by nlinarith
  obtain ⟨s₁, t₁, _, _, hst₁, hP₁⟩ := hP1
  obtain ⟨s₂, t₂, _, _, hst₂, hP₂⟩ := hP2
  have h1 : P - A = s₁ • (B - A) + (t₁ * k / (k + 1)) • (C - A) := by
    rw [← hP₁, hB']
    have hcoeff : s₁ + t₁ * (k / (k + 1)) + t₁ * (1 / (k + 1)) = 1 := by
      have : k / (k + 1) + 1 / (k + 1) = 1 := by field_simp [hkp1]
      nlinarith
    have hA1 : A = (s₁ + t₁ * (k / (k + 1)) + t₁ * (1 / (k + 1))) • A := by rw [hcoeff, one_smul]
    have htk : t₁ * (k / (k + 1)) = t₁ * k / (k + 1) := by ring
    calc s₁ • B + t₁ • ((k / (k + 1)) • C + (1 / (k + 1)) • A) - A
        = s₁ • B + t₁ • ((k / (k + 1)) • C + (1 / (k + 1)) • A) -
          (s₁ + t₁ * (k / (k + 1)) + t₁ * (1 / (k + 1))) • A := by rw [← hA1]
      _ = s₁ • (B - A) + (t₁ * k / (k + 1)) • (C - A) := by
          rw [smul_add, smul_smul, smul_smul, htk]; module
  have h2 : P - A = (t₂ / (k + 1)) • (B - A) + s₂ • (C - A) := by
    rw [← hP₂, hC']
    have hcoeff : s₂ + t₂ * (k / (k + 1)) + t₂ * (1 / (k + 1)) = 1 := by
      have : k / (k + 1) + 1 / (k + 1) = 1 := by field_simp [hkp1]
      nlinarith
    have hA1 : A = (s₂ + t₂ * (k / (k + 1)) + t₂ * (1 / (k + 1))) • A := by rw [hcoeff, one_smul]
    have ht1 : t₂ * (1 / (k + 1)) = t₂ / (k + 1) := by ring
    calc s₂ • C + t₂ • ((k / (k + 1)) • A + (1 / (k + 1)) • B) - A
        = s₂ • C + t₂ • ((k / (k + 1)) • A + (1 / (k + 1)) • B) -
          (s₂ + t₂ * (k / (k + 1)) + t₂ * (1 / (k + 1))) • A := by rw [← hA1]
      _ = (t₂ / (k + 1)) • (B - A) + s₂ • (C - A) := by
          rw [smul_add, smul_smul, smul_smul, ht1]; module
  have hdiff : (s₁ - t₂ / (k + 1)) • (B - A) + (t₁ * k / (k + 1) - s₂) • (C - A) = 0 := by
    calc (s₁ - t₂ / (k + 1)) • (B - A) + (t₁ * k / (k + 1) - s₂) • (C - A)
        = (s₁ • (B - A) + (t₁ * k / (k + 1)) • (C - A)) -
          ((t₂ / (k + 1)) • (B - A) + s₂ • (C - A)) := by module
      _ = (P - A) - (P - A) := by rw [← h1, ← h2]
      _ = 0 := sub_self _
  obtain ⟨hc1, hc2⟩ := hlin _ _ hdiff
  have e1 : s₁ * (k + 1) = t₂ := by
    have : s₁ = t₂ / (k + 1) := sub_eq_zero.mp hc1
    field_simp [hkp1] at this; linarith
  have e2 : t₁ * k = s₂ * (k + 1) := by
    have : t₁ * k / (k + 1) = s₂ := sub_eq_zero.mp hc2
    field_simp [hkp1] at this; linarith
  have hs₁_val : s₁ = 1 / (k ^ 2 + k + 1) :=
    eq_div_of_mul_eq hD_ne (by nlinarith)
  have ht₁_val : t₁ = k * (k + 1) / (k ^ 2 + k + 1) := by
    have : t₁ = 1 - s₁ := by linarith
    rw [this, hs₁_val]; field_simp [hD_ne]; ring
  have htk_val : t₁ * k / (k + 1) = k ^ 2 / (k ^ 2 + k + 1) := by
    rw [ht₁_val]; field_simp [hkp1, hD_ne]
  have hPA : P - A = (1 / (k ^ 2 + k + 1)) • (B - A) + (k ^ 2 / (k ^ 2 + k + 1)) • (C - A) := by
    rw [h1, hs₁_val, htk_val]
  have hsum1 : k / (k ^ 2 + k + 1) + 1 / (k ^ 2 + k + 1) + k ^ 2 / (k ^ 2 + k + 1) = 1 := by
    field_simp [hD_ne]; ring
  have hA1 : A = (k / (k ^ 2 + k + 1) + 1 / (k ^ 2 + k + 1) + k ^ 2 / (k ^ 2 + k + 1)) • A := by
    rw [hsum1, one_smul]
  calc P = A + (P - A) := by abel
    _ = (k / (k ^ 2 + k + 1) + 1 / (k ^ 2 + k + 1) + k ^ 2 / (k ^ 2 + k + 1)) • A +
        ((1 / (k ^ 2 + k + 1)) • (B - A) + (k ^ 2 / (k ^ 2 + k + 1)) • (C - A)) := by
          rw [← hA1, hPA]
    _ = (k / (k ^ 2 + k + 1)) • A + (1 / (k ^ 2 + k + 1)) • B + (k ^ 2 / (k ^ 2 + k + 1)) • C := by
          module

private lemma stdSimplex_volume_pos_and_ne_top :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({0, e₀, e₁} : Set (EuclideanSpace ℝ (Fin 2)))
    0 < (volume S₀).toReal := by
  intro e₀ e₁ S₀
  have hS0_ne_top : volume S₀ ≠ ⊤ := by
    have hsub : S₀ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      apply convexHull_min _ (convex_closedBall 0 2)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      rcases hx with rfl | rfl | rfl
      · norm_num
      · have : ‖e₀‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
        nlinarith [norm_nonneg e₀]
      · have : ‖e₁‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
        nlinarith [norm_nonneg e₁]
    exact ne_top_of_le_ne_top (measure_closedBall_lt_top.ne) (measure_mono hsub)
  have hS0_pos : 0 < volume S₀ := by
    let ctr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
    have hball : Metric.ball ctr (1 / 8) ⊆ S₀ := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have h0 : |x 0 - 1 / 4| < 1 / 8 := by
        have hle : ‖(x - ctr) 0‖ ≤ ‖x - ctr‖ := PiLp.norm_apply_le (x - ctr) 0
        have hval : (x - ctr) 0 = x 0 - 1 / 4 := by simp [ctr]
        rw [hval, Real.norm_eq_abs] at hle
        linarith
      have h1 : |x 1 - 1 / 4| < 1 / 8 := by
        have hle : ‖(x - ctr) 1‖ ≤ ‖x - ctr‖ := PiLp.norm_apply_le (x - ctr) 1
        have hval : (x - ctr) 1 = x 1 - 1 / 4 := by simp [ctr]
        rw [hval, Real.norm_eq_abs] at hle
        linarith
      rw [abs_lt] at h0 h1
      have hx0 : 0 ≤ x 0 := by linarith
      have hx1 : 0 ≤ x 1 := by linarith
      have hx2 : 0 ≤ 1 - x 0 - x 1 := by linarith
      have hcomb : x = (1 - x 0 - x 1) • (0 : EuclideanSpace ℝ (Fin 2)) + x 0 • e₀ + x 1 • e₁ := by
        ext i; fin_cases i <;> simp [e₀, e₁]
      rw [hcomb]
      have h0m : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S₀ := subset_convexHull ℝ _ (by simp)
      have h1m : e₀ ∈ S₀ := subset_convexHull ℝ _ (by simp)
      have h2m : e₁ ∈ S₀ := subset_convexHull ℝ _ (by simp)
      have hconv : Convex ℝ S₀ := convex_convexHull ℝ _
      have hs : 0 < x 0 + x 1 := by linarith
      have hp : (x 0 / (x 0 + x 1)) • e₀ + (x 1 / (x 0 + x 1)) • e₁ ∈ S₀ :=
        hconv h1m h2m (div_nonneg hx0 (le_of_lt hs)) (div_nonneg hx1 (le_of_lt hs))
          (by field_simp [ne_of_gt hs])
      have hfinal := hconv h0m hp hx2 (le_of_lt hs) (by ring)
      convert hfinal using 1
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt hs),
        mul_div_cancel₀ _ (ne_of_gt hs), add_assoc]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume ctr (by norm_num)) (measure_mono hball)
  exact ENNReal.toReal_pos (ne_of_gt hS0_pos) hS0_ne_top

theorem putnam_1962_a3 (A B C A' B' C' P Q R : EuclideanSpace ℝ (Fin 2))
(k : ℝ)
(hk : k > 0)
(hABC : ¬Collinear ℝ {A, B, C})
(hA' : A' ∈ segment ℝ B C ∧ dist C A' / dist A' B = k)
(hB' : B' ∈ segment ℝ C A ∧ dist A B' / dist B' C = k)
(hC' : C' ∈ segment ℝ A B ∧ dist B C' / dist C' A = k)
(hP : P ∈ segment ℝ B B' ∧ P ∈ segment ℝ C C')
(hQ : Q ∈ segment ℝ C C' ∧ Q ∈ segment ℝ A A')
(hR : R ∈ segment ℝ A A' ∧ R ∈ segment ℝ B B')
: (volume (convexHull ℝ {P, Q, R})).toReal / (volume (convexHull ℝ {A, B, C})).toReal = (k - 1)^2 / (k^2 + k + 1) := by
  have hlin := linear_indep_of_not_collinear hABC
  have hBCA : ¬Collinear ℝ ({B, C, A} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hset : ({B, C, A} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by ext x; simp; tauto
    rwa [hset]
  have hCAB : ¬Collinear ℝ ({C, A, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hset : ({C, A, B} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, C} := by ext x; simp; tauto
    rwa [hset]
  have hAB : A ≠ B := fun h => by have := hlin 1 0 (by simp [h]); norm_num at this
  have hAC : A ≠ C := fun h => by have := hlin 0 1 (by simp [h]); norm_num at this
  have hBC : B ≠ C := fun h => by have := hlin 1 (-1) (by simp [h]); norm_num at this
  have hA'_eq : A' = (k / (k + 1)) • B + (1 / (k + 1)) • C := seg_ratio_eq hk hBC hA'
  have hB'_eq : B' = (k / (k + 1)) • C + (1 / (k + 1)) • A := seg_ratio_eq hk hAC.symm hB'
  have hC'_eq : C' = (k / (k + 1)) • A + (1 / (k + 1)) • B := seg_ratio_eq hk hAB hC'
  set D := k ^ 2 + k + 1
  have hD_pos : 0 < D := by simp only [D]; nlinarith
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hP_eq : P = (k / D) • A + (1 / D) • B + (k ^ 2 / D) • C :=
    cevian_bary hk hlin hB'_eq hC'_eq hP.1 hP.2
  have hQ_eq : Q = (k / D) • B + (1 / D) • C + (k ^ 2 / D) • A :=
    cevian_bary hk (linear_indep_of_not_collinear hBCA) hC'_eq hA'_eq hQ.1 hQ.2
  have hR_eq : R = (k / D) • C + (1 / D) • A + (k ^ 2 / D) • B :=
    cevian_bary hk (linear_indep_of_not_collinear hCAB) hA'_eq hB'_eq hR.1 hR.2
  have hQP : Q - P = ((k - 1) / D) • (B - A) + ((1 - k ^ 2) / D) • (C - A) := by
    rw [hQ_eq, hP_eq]
    have c1 : k ^ 2 / D - k / D = -((k - 1) / D + (1 - k ^ 2) / D) := by ring
    have c2 : k / D - 1 / D = (k - 1) / D := by ring
    have c3 : 1 / D - k ^ 2 / D = (1 - k ^ 2) / D := by ring
    calc (k / D) • B + (1 / D) • C + (k ^ 2 / D) • A - ((k / D) • A + (1 / D) • B + (k ^ 2 / D) • C)
        = (k ^ 2 / D - k / D) • A + (k / D - 1 / D) • B + (1 / D - k ^ 2 / D) • C := by module
      _ = (-((k - 1) / D + (1 - k ^ 2) / D)) • A + ((k - 1) / D) • B + ((1 - k ^ 2) / D) • C := by
          rw [c1, c2, c3]
      _ = ((k - 1) / D) • (B - A) + ((1 - k ^ 2) / D) • (C - A) := by module
  have hRP : R - P = ((k ^ 2 - 1) / D) • (B - A) + ((k - k ^ 2) / D) • (C - A) := by
    rw [hR_eq, hP_eq]
    have c1 : 1 / D - k / D = -((k ^ 2 - 1) / D + (k - k ^ 2) / D) := by ring
    have c2 : k ^ 2 / D - 1 / D = (k ^ 2 - 1) / D := by ring
    have c3 : k / D - k ^ 2 / D = (k - k ^ 2) / D := by ring
    calc (k / D) • C + (1 / D) • A + (k ^ 2 / D) • B - ((k / D) • A + (1 / D) • B + (k ^ 2 / D) • C)
        = (1 / D - k / D) • A + (k ^ 2 / D - 1 / D) • B + (k / D - k ^ 2 / D) • C := by module
      _ = (-((k ^ 2 - 1) / D + (k - k ^ 2) / D)) • A + ((k ^ 2 - 1) / D) • B + ((k - k ^ 2) / D) • C := by
          rw [c1, c2, c3]
      _ = ((k ^ 2 - 1) / D) • (B - A) + ((k - k ^ 2) / D) • (C - A) := by module
  let Φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => x 0 • (B - A) + x 1 • (C - A)
      map_add' := fun x y => by simp only [PiLp.add_apply]; module
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨h0, h1⟩ := hlin (x 0) (x 1) hx
    ext i; fin_cases i
    · exact h0
    · exact h1
  have hΦ_det_ne : Φ.det ≠ 0 := by
    have hbi : Function.Bijective Φ := ⟨hΦ_inj, LinearMap.injective_iff_surjective.mp hΦ_inj⟩
    let e := LinearEquiv.ofBijective Φ hbi
    have hcomp : Φ.comp e.symm.toLinearMap = LinearMap.id := by
      ext x; exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v _) (e.apply_symm_apply x)
    have hdet := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, LinearMap.det_id] at hdet
    intro h0; rw [h0, zero_mul] at hdet; exact zero_ne_one hdet
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({0, e₀, e₁} : Set (EuclideanSpace ℝ (Fin 2)))
  let M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2
        ![((k - 1) / D) * x 0 + ((k ^ 2 - 1) / D) * x 1,
          ((1 - k ^ 2) / D) * x 0 + ((k - k ^ 2) / D) * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  have hM_det : M.det = (k - 1) ^ 2 / D := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b M, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b b M 0 0 = (k - 1) / D := by simp [LinearMap.toMatrix_apply, b, M]
    have h01 : LinearMap.toMatrix b b M 0 1 = (k ^ 2 - 1) / D := by simp [LinearMap.toMatrix_apply, b, M]
    have h10 : LinearMap.toMatrix b b M 1 0 = (1 - k ^ 2) / D := by simp [LinearMap.toMatrix_apply, b, M]
    have h11 : LinearMap.toMatrix b b M 1 1 = (k - k ^ 2) / D := by simp [LinearMap.toMatrix_apply, b, M]
    rw [h00, h01, h10, h11]
    simp only [D]
    field_simp [hD_ne]
    ring
  let ψ₁ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Φ.toAffineMap + AffineMap.const ℝ _ A
  let ψ₂ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Φ.comp M).toAffineMap + AffineMap.const ℝ _ P
  have hABC_eq : convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = ψ₁ '' S₀ := by
    dsimp only [S₀]
    rw [AffineMap.image_convexHull]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, by simp [ψ₁, Φ]⟩
      · exact ⟨e₀, Or.inr (Or.inl rfl), by simp [ψ₁, Φ, e₀]⟩
      · exact ⟨e₁, Or.inr (Or.inr rfl), by simp [ψ₁, Φ, e₁]⟩
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · left; simp [ψ₁, Φ]
      · right; left; simp [ψ₁, Φ, e₀]
      · right; right; simp [ψ₁, Φ, e₁]
  have hPQR_eq : convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) = ψ₂ '' S₀ := by
    dsimp only [S₀]
    rw [AffineMap.image_convexHull]
    congr 1
    have hΦMe0 : Φ (M e₀) + P = Q := by
      have h1 : Φ (M e₀) = ((k - 1) / D) • (B - A) + ((1 - k ^ 2) / D) • (C - A) := by
        simp [Φ, M, e₀]
      rw [h1, ← hQP]; abel
    have hΦMe1 : Φ (M e₁) + P = R := by
      have h1 : Φ (M e₁) = ((k ^ 2 - 1) / D) • (B - A) + ((k - k ^ 2) / D) • (C - A) := by
        simp [Φ, M, e₁]
      rw [h1, ← hRP]; abel
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, Or.inl rfl, by simp [ψ₂]⟩
      · exact ⟨e₀, Or.inr (Or.inl rfl), by simpa [ψ₂] using hΦMe0⟩
      · exact ⟨e₁, Or.inr (Or.inr rfl), by simpa [ψ₂] using hΦMe1⟩
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · left; simp [ψ₂]
      · right; left; simpa [ψ₂] using hΦMe0
      · right; right; simpa [ψ₂] using hΦMe1
  have hvol_shift : ∀ (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (c : EuclideanSpace ℝ (Fin 2)),
      volume ((fun x => L x + c) '' S₀) = ENNReal.ofReal |L.det| * volume S₀ := by
    intro L c
    have himg : (fun x => L x + c) '' S₀ = (fun z => z + (-c)) ⁻¹' (L '' S₀) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by abel⟩
      · rintro ⟨x, hx, hxz⟩
        exact ⟨x, hx, by rw [hxz]; abel⟩
    rw [himg, measure_preimage_add_right, Measure.addHaar_image_linearMap]
  have hvol_ABC : volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ENNReal.ofReal |Φ.det| * volume S₀ := by
    rw [hABC_eq]; exact hvol_shift Φ A
  have hvol_PQR : volume (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ENNReal.ofReal |(Φ.comp M).det| * volume S₀ := by
    rw [hPQR_eq]; exact hvol_shift (Φ.comp M) P
  have hS0_toReal_pos : 0 < (volume S₀).toReal := stdSimplex_volume_pos_and_ne_top
  rw [hvol_PQR, hvol_ABC, LinearMap.det_comp, abs_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    ENNReal.toReal_ofReal (abs_nonneg _)]
  have hΦ_abs_pos : 0 < |Φ.det| := abs_pos.mpr hΦ_det_ne
  have hM_nonneg : 0 ≤ M.det := by rw [hM_det]; positivity
  rw [abs_of_nonneg hM_nonneg, hM_det]
  field_simp [ne_of_gt hΦ_abs_pos, ne_of_gt hS0_toReal_pos]
