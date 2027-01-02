import Mathlib

open Topology Filter

private lemma det_eq_zero_of_collinear {P A C : EuclideanSpace ℝ (Fin 2)}
    (h : Collinear ℝ ({P, A, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (P 0 - A 0) * (C 1 - A 1) - (P 1 - A 1) * (C 0 - A 0) = 0 := by
  rw [collinear_iff_of_mem (Set.mem_insert_of_mem P (Set.mem_insert A {C}))] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨r₁, hr₁⟩ := hv P (Set.mem_insert P {A, C})
  obtain ⟨r₂, hr₂⟩ := hv C (Set.mem_insert_of_mem P (Set.mem_insert_of_mem A (Set.mem_singleton C)))
  have hP0 : P 0 - A 0 = r₁ * v 0 := by
    have := congr_fun (congr_arg WithLp.ofLp hr₁) 0
    simp at this; linarith
  have hP1 : P 1 - A 1 = r₁ * v 1 := by
    have := congr_fun (congr_arg WithLp.ofLp hr₁) 1
    simp at this; linarith
  have hC0 : C 0 - A 0 = r₂ * v 0 := by
    have := congr_fun (congr_arg WithLp.ofLp hr₂) 0
    simp at this; linarith
  have hC1 : C 1 - A 1 = r₂ * v 1 := by
    have := congr_fun (congr_arg WithLp.ofLp hr₂) 1
    simp at this; linarith
  rw [hP0, hP1, hC0, hC1]
  ring

private lemma orthonormal_decomp_fin2 {e₁ e₂ w : EuclideanSpace ℝ (Fin 2)}
    (h1 : ‖e₁‖ = 1) (h2 : e₂ = WithLp.toLp 2 ![-(e₁ 1), e₁ 0]) :
    w = (inner ℝ w e₁) • e₁ + (inner ℝ w e₂) • e₂ := by
  have hsq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq e₁
    rw [h1, one_pow, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hi1 : inner ℝ w e₁ = w 0 * e₁ 0 + w 1 * e₁ 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hi2 : inner ℝ w e₂ = -(w 0 * e₁ 1) + w 1 * e₁ 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, h2]
    simp
    ring
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hi1, hi2, h2]
    change w 0 = (w 0 * e₁ 0 + w 1 * e₁ 1) * e₁ 0 + (-(w 0 * e₁ 1) + w 1 * e₁ 0) * (-e₁ 1)
    linear_combination -w 0 * hsq
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hi1, hi2, h2]
    change w 1 = (w 0 * e₁ 0 + w 1 * e₁ 1) * e₁ 1 + (-(w 0 * e₁ 1) + w 1 * e₁ 0) * e₁ 0
    linear_combination -w 1 * hsq

private lemma orthonormal_norm_sq_fin2 {e₁ e₂ w : EuclideanSpace ℝ (Fin 2)}
    (h1 : ‖e₁‖ = 1) (h2 : e₂ = WithLp.toLp 2 ![-(e₁ 1), e₁ 0]) :
    ‖w‖ ^ 2 = (inner ℝ w e₁) ^ 2 + (inner ℝ w e₂) ^ 2 := by
  have hsq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq e₁
    rw [h1, one_pow, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hwsq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hi1 : inner ℝ w e₁ = w 0 * e₁ 0 + w 1 * e₁ 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hi2 : inner ℝ w e₂ = -(w 0 * e₁ 1) + w 1 * e₁ 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, h2]
    simp
    ring
  rw [hwsq, hi1, hi2]
  linear_combination -(w 0 ^ 2 + w 1 ^ 2) * hsq

private lemma unit_circle_chord_vieta
    {coord : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U V M X Y : EuclideanSpace ℝ (Fin 2)} {m u : ℝ}
    (hu_pos : 0 < u)
    (hcoord_inj : Function.Injective coord)
    (hcoord_comb : ∀ (s t : ℝ) (P Q : EuclideanSpace ℝ (Fin 2)), s + t = 1 →
      coord (s • P + t • Q) = s • coord P + t • coord Q)
    (hcoordU : coord U = WithLp.toLp 2 ![-u, 0])
    (hcoordV : coord V = WithLp.toLp 2 ![u, 0])
    (hcoordM : coord M = 0)
    (hcirc : ∀ H : EuclideanSpace ℝ (Fin 2), ‖H‖ ^ 2 = 1 →
      (coord H 0) ^ 2 + (coord H 1) ^ 2 + 2 * m * (coord H 1) - u ^ 2 = 0)
    (hX : ‖X‖ ^ 2 = 1) (hY : ‖Y‖ ^ 2 = 1) (hXY : X ≠ Y)
    (hMXY : M ∈ segment ℝ X Y) (hsegne : segment ℝ X Y ≠ segment ℝ U V) :
    coord X 1 ≠ 0 ∧ coord Y 1 ≠ 0 ∧ coord X 1 ≠ coord Y 1 ∧
    ∃ t : ℝ, coord X 0 = t * coord X 1 ∧ coord Y 0 = t * coord Y 1 ∧
      (t ^ 2 + 1) * (coord X 1) ^ 2 + 2 * m * coord X 1 - u ^ 2 = 0 ∧
      (t ^ 2 + 1) * (coord Y 1) ^ 2 + 2 * m * coord Y 1 - u ^ 2 = 0 ∧
      1 / coord X 1 + 1 / coord Y 1 = 2 * m / u ^ 2 := by
  obtain ⟨s, r, hs, hr, hsr, hMcomb⟩ := hMXY
  have hcomb0 : s • coord X + r • coord Y = 0 := by
    rw [← hcoord_comb s r X Y hsr, hMcomb, hcoordM]
  have hx_eq : s * coord X 0 + r * coord Y 0 = 0 := by
    have := congr_fun (congr_arg WithLp.ofLp hcomb0) 0; simpa using this
  have hy_eq : s * coord X 1 + r * coord Y 1 = 0 := by
    have := congr_fun (congr_arg WithLp.ofLp hcomb0) 1; simpa using this
  have hs_pos : 0 < s := by
    by_contra hs0
    have hsz : s = 0 := by linarith only [hs, hs0]
    have hr1 : r = 1 := by linarith only [hsr, hsz]
    rw [hsz, hr1, zero_smul, one_smul, zero_add] at hMcomb
    have hcY : coord Y = 0 := by rw [hMcomb, hcoordM]
    have hY0 := hcirc Y hY
    have h00 : coord Y 0 = 0 := by rw [hcY]; rfl
    have h01 : coord Y 1 = 0 := by rw [hcY]; rfl
    rw [h00, h01] at hY0
    nlinarith only [hY0, hu_pos]
  have hr_pos : 0 < r := by
    by_contra hr0
    have hrz : r = 0 := by linarith only [hr, hr0]
    have hs1 : s = 1 := by linarith only [hsr, hrz]
    rw [hrz, hs1, zero_smul, one_smul, add_zero] at hMcomb
    have hcX : coord X = 0 := by rw [hMcomb, hcoordM]
    have hX0 := hcirc X hX
    have h00 : coord X 0 = 0 := by rw [hcX]; rfl
    have h01 : coord X 1 = 0 := by rw [hcX]; rfl
    rw [h00, h01] at hX0
    nlinarith only [hX0, hu_pos]
  have hyX_ne : coord X 1 ≠ 0 := by
    intro h0
    have hyY0 : coord Y 1 = 0 := by
      have : r * coord Y 1 = 0 := by rw [h0] at hy_eq; linarith only [hy_eq]
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hr_pos)
    have hXc := hcirc X hX
    have hYc := hcirc Y hY
    rw [h0] at hXc; rw [hyY0] at hYc
    have hXpm : coord X 0 = u ∨ coord X 0 = -u := by
      have : (coord X 0 - u) * (coord X 0 + u) = 0 := by linear_combination hXc
      rcases mul_eq_zero.mp this with h1 | h1
      · left; linarith only [h1]
      · right; linarith only [h1]
    have hYpm : coord Y 0 = u ∨ coord Y 0 = -u := by
      have : (coord Y 0 - u) * (coord Y 0 + u) = 0 := by linear_combination hYc
      rcases mul_eq_zero.mp this with h1 | h1
      · left; linarith only [h1]
      · right; linarith only [h1]
    have hXU_or_V : X = U ∨ X = V := by
      rcases hXpm with h1 | h1
      · right; apply hcoord_inj; rw [hcoordV]; ext i; fin_cases i
        · change coord X 0 = u; exact h1
        · change coord X 1 = 0; exact h0
      · left; apply hcoord_inj; rw [hcoordU]; ext i; fin_cases i
        · change coord X 0 = -u; exact h1
        · change coord X 1 = 0; exact h0
    have hYU_or_V : Y = U ∨ Y = V := by
      rcases hYpm with h1 | h1
      · right; apply hcoord_inj; rw [hcoordV]; ext i; fin_cases i
        · change coord Y 0 = u; exact h1
        · change coord Y 1 = 0; exact hyY0
      · left; apply hcoord_inj; rw [hcoordU]; ext i; fin_cases i
        · change coord Y 0 = -u; exact h1
        · change coord Y 1 = 0; exact hyY0
    apply hsegne
    rcases hXU_or_V with rfl | rfl <;> rcases hYU_or_V with rfl | rfl
    · exact absurd rfl hXY
    · rfl
    · exact segment_symm ℝ _ _
    · exact absurd rfl hXY
  have hyY_ne : coord Y 1 ≠ 0 := by
    intro h0
    have : s * coord X 1 = 0 := by rw [h0] at hy_eq; linarith only [hy_eq]
    exact hyX_ne ((mul_eq_zero.mp this).resolve_left (ne_of_gt hs_pos))
  have hy_ne : coord X 1 ≠ coord Y 1 := by
    intro heq
    rw [heq] at hy_eq
    have : (s + r) * coord Y 1 = 0 := by linarith only [hy_eq]
    rw [hsr, one_mul] at this
    exact hyY_ne this
  set t : ℝ := coord X 0 / coord X 1
  have hXt : coord X 0 = t * coord X 1 := (div_mul_cancel₀ _ hyX_ne).symm
  have hYt : coord Y 0 = t * coord Y 1 := by
    have : r * (coord Y 0 - t * coord Y 1) = 0 := by
      calc r * (coord Y 0 - t * coord Y 1)
          = (s * coord X 0 + r * coord Y 0) - t * (s * coord X 1 + r * coord Y 1) := by
            rw [hXt]; ring
        _ = 0 - t * 0 := by rw [hx_eq, hy_eq]
        _ = 0 := by ring
    have := (mul_eq_zero.mp this).resolve_left (ne_of_gt hr_pos)
    linarith only [this]
  have hqX : (t ^ 2 + 1) * (coord X 1) ^ 2 + 2 * m * coord X 1 - u ^ 2 = 0 := by
    have := hcirc X hX; rw [hXt] at this; linear_combination this
  have hqY : (t ^ 2 + 1) * (coord Y 1) ^ 2 + 2 * m * coord Y 1 - u ^ 2 = 0 := by
    have := hcirc Y hY; rw [hYt] at this; linear_combination this
  have hvieta : 1 / coord X 1 + 1 / coord Y 1 = 2 * m / u ^ 2 := by
    have hdiff : (coord X 1 - coord Y 1) * ((t ^ 2 + 1) * (coord X 1 + coord Y 1) + 2 * m) = 0 := by
      linear_combination hqX - hqY
    have hsum : (t ^ 2 + 1) * (coord X 1 + coord Y 1) = -2 * m := by
      have := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hy_ne)
      linarith only [this]
    have hprod_diff : (coord X 1 - coord Y 1) * ((t ^ 2 + 1) * coord X 1 * coord Y 1 + u ^ 2) = 0 := by
      linear_combination coord Y 1 * hqX - coord X 1 * hqY
    have hprod : (t ^ 2 + 1) * coord X 1 * coord Y 1 = -u ^ 2 := by
      have := (mul_eq_zero.mp hprod_diff).resolve_left (sub_ne_zero.mpr hy_ne)
      linarith only [this]
    have ht_pos : 0 < t ^ 2 + 1 := by positivity
    have hu2_ne : u ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hu_pos)
    field_simp [hyX_ne, hyY_ne, hu2_ne]
    have h1 : (coord Y 1 + coord X 1) * u ^ 2 * (t ^ 2 + 1) =
        2 * m * (coord X 1 * coord Y 1) * (t ^ 2 + 1) := by
      calc (coord Y 1 + coord X 1) * u ^ 2 * (t ^ 2 + 1)
          = ((t ^ 2 + 1) * (coord X 1 + coord Y 1)) * u ^ 2 := by ring
        _ = (-2 * m) * u ^ 2 := by rw [hsum]
        _ = 2 * m * (-u ^ 2) := by ring
        _ = 2 * m * ((t ^ 2 + 1) * coord X 1 * coord Y 1) := by rw [← hprod]
        _ = 2 * m * (coord X 1 * coord Y 1) * (t ^ 2 + 1) := by ring
    have h2 := mul_right_cancel₀ (ne_of_gt ht_pos) h1
    linear_combination h2
  exact ⟨hyX_ne, hyY_ne, hy_ne, t, hXt, hYt, hqX, hqY, hvieta⟩

private lemma unit_circle_butterfly
    {U V A B C D P Q M : EuclideanSpace ℝ (Fin 2)}
    (hU : ‖U‖ ^ 2 = 1) (hV : ‖V‖ ^ 2 = 1) (hUVne : U ≠ V)
    (hA : ‖A‖ ^ 2 = 1) (hB : ‖B‖ ^ 2 = 1) (hABne : A ≠ B)
    (hC : ‖C‖ ^ 2 = 1) (hD : ‖D‖ ^ 2 = 1) (hCDne : C ≠ D)
    (hMuv : M = midpoint ℝ U V)
    (hdistinct : segment ℝ A B ≠ segment ℝ U V ∧ segment ℝ C D ≠ segment ℝ U V ∧ segment ℝ A B ≠ segment ℝ C D)
    (hM : M ∈ segment ℝ A B ∧ M ∈ segment ℝ C D)
    (hP : Collinear ℝ ({P, A, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          Collinear ℝ ({P, U, V} : Set (EuclideanSpace ℝ (Fin 2))))
    (hQ : Collinear ℝ ({Q, B, D} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          Collinear ℝ ({Q, U, V} : Set (EuclideanSpace ℝ (Fin 2)))) :
    M = midpoint ℝ P Q := by
  have hVU_pos : 0 < ‖V - U‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hUVne.symm)
  let f₁ : EuclideanSpace ℝ (Fin 2) := (‖V - U‖⁻¹) • (V - U)
  let f₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(f₁ 1), f₁ 0]
  have hf1_norm : ‖f₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (ne_of_gt hVU_pos)]
  let coord : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun H => WithLp.toLp 2 ![inner ℝ (H - M) f₁, inner ℝ (H - M) f₂]
  have hcoord_inj : Function.Injective coord := by
    intro H₁ H₂ heq
    have h0 : inner ℝ (H₁ - M) f₁ = inner ℝ (H₂ - M) f₁ := by
      have := congr_fun (congr_arg WithLp.ofLp heq) 0; simpa [coord] using this
    have h1 : inner ℝ (H₁ - M) f₂ = inner ℝ (H₂ - M) f₂ := by
      have := congr_fun (congr_arg WithLp.ofLp heq) 1; simpa [coord] using this
    have hd1 := orthonormal_decomp_fin2 hf1_norm (e₂ := f₂) rfl (w := H₁ - M)
    have hd2 := orthonormal_decomp_fin2 hf1_norm (e₂ := f₂) rfl (w := H₂ - M)
    have hsub : H₁ - M = H₂ - M := by rw [hd1, hd2, h0, h1]
    exact sub_left_inj.mp hsub
  have hcoord_comb : ∀ (s t : ℝ) (X Y : EuclideanSpace ℝ (Fin 2)), s + t = 1 →
      coord (s • X + t • Y) = s • coord X + t • coord Y := by
    intro s t X Y hst
    have hsub : s • X + t • Y - M = s • (X - M) + t • (Y - M) := by
      have hM1 : M = (s + t) • M := by rw [hst, one_smul]
      calc s • X + t • Y - M = s • X + t • Y - (s + t) • M := by rw [← hM1]
        _ = s • (X - M) + t • (Y - M) := by module
    ext i
    fin_cases i
    · simp only [coord, hsub, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        inner_add_left, inner_smul_left, RCLike.conj_to_real]
      rfl
    · simp only [coord, hsub, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        inner_add_left, inner_smul_left, RCLike.conj_to_real]
      rfl
  have hcoord_col : ∀ {X Y Z : EuclideanSpace ℝ (Fin 2)},
      Collinear ℝ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2))) →
      Collinear ℝ ({coord X, coord Y, coord Z} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro X Y Z hcol
    rw [collinear_iff_of_mem (Set.mem_insert_of_mem X (Set.mem_insert Y {Z}))] at hcol
    rw [collinear_iff_of_mem (Set.mem_insert_of_mem (coord X) (Set.mem_insert (coord Y) {coord Z}))]
    obtain ⟨v, hv⟩ := hcol
    refine ⟨WithLp.toLp 2 ![inner ℝ v f₁, inner ℝ v f₂], fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    have hstep : ∀ W ∈ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2))),
        ∃ r : ℝ, coord W = r • WithLp.toLp 2 ![inner ℝ v f₁, inner ℝ v f₂] + coord Y := by
      intro W hW
      obtain ⟨r, hr⟩ := hv W hW
      refine ⟨r, ?_⟩
      have hsub : W - M = r • v + (Y - M) := by rw [hr, vadd_eq_add]; abel
      ext i
      fin_cases i
      · simp only [coord, hsub, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          inner_add_left, inner_smul_left, RCLike.conj_to_real]
        rfl
      · simp only [coord, hsub, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          inner_add_left, inner_smul_left, RCLike.conj_to_real]
        rfl
    rcases hp with rfl | rfl | rfl
    · exact hstep X (by simp)
    · exact hstep Y (by simp)
    · exact hstep Z (by simp)
  have hM_eq : M = (1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V := by
    rw [hMuv, midpoint_eq_smul_add, invOf_eq_inv, smul_add]
    norm_num
  have hMf1 : inner ℝ M f₁ = 0 := by
    have h1 : inner ℝ (U + V) (V - U) = ‖V‖ ^ 2 - ‖U‖ ^ 2 := by
      rw [inner_sub_right, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm U V]
      ring
    have h2 : M = (1 / 2 : ℝ) • (U + V) := by rw [hM_eq, smul_add]
    rw [h2, inner_smul_left, inner_smul_right, h1, hU, hV]
    simp
  set m : ℝ := inner ℝ M f₂
  set u : ℝ := ‖V - U‖ / 2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hf12 : inner ℝ f₁ f₂ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [f₂, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    ring
  have hf2_eq : inner ℝ (V - U) f₂ = 0 := by
    have hVU_eq : V - U = ‖V - U‖ • f₁ := by
      simp only [f₁, smul_smul, mul_inv_cancel₀ (ne_of_gt hVU_pos), one_smul]
    rw [hVU_eq, inner_smul_left, RCLike.conj_to_real, hf12, mul_zero]
  have hf1_eq : inner ℝ (V - U) f₁ = ‖V - U‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [ne_of_gt hVU_pos]
  have hcoordU : coord U = WithLp.toLp 2 ![-u, 0] := by
    have hUM : U - M = (-1 / 2 : ℝ) • (V - U) := by rw [hM_eq]; module
    ext i
    fin_cases i
    · simp only [coord, hUM, inner_smul_left, RCLike.conj_to_real, hf1_eq]
      change (-1 / 2 : ℝ) * ‖V - U‖ = -u
      dsimp only [u]; ring
    · simp only [coord, hUM, inner_smul_left, RCLike.conj_to_real, hf2_eq]
      change (-1 / 2 : ℝ) * 0 = 0
      ring
  have hcoordV : coord V = WithLp.toLp 2 ![u, 0] := by
    have hVM : V - M = (1 / 2 : ℝ) • (V - U) := by rw [hM_eq]; module
    ext i
    fin_cases i
    · simp only [coord, hVM, inner_smul_left, RCLike.conj_to_real, hf1_eq]
      change (1 / 2 : ℝ) * ‖V - U‖ = u
      dsimp only [u]; ring
    · simp only [coord, hVM, inner_smul_left, RCLike.conj_to_real, hf2_eq]
      change (1 / 2 : ℝ) * 0 = 0
      ring
  have hcoordM : coord M = 0 := by
    ext i; fin_cases i <;> simp [coord]
  have hu2m2 : u ^ 2 + m ^ 2 = 1 := by
    have hnorm := orthonormal_norm_sq_fin2 hf1_norm (e₂ := f₂) rfl (w := V)
    have hVf1 : inner ℝ V f₁ = u := by
      have hV' : V = (V - M) + M := by abel
      rw [hV', inner_add_left, hMf1, add_zero]
      have := congr_fun (congr_arg WithLp.ofLp hcoordV) 0
      simpa [coord] using this
    have hVf2 : inner ℝ V f₂ = m := by
      have hV' : V = (V - M) + M := by abel
      rw [hV', inner_add_left]
      have := congr_fun (congr_arg WithLp.ofLp hcoordV) 1
      have h0 : inner ℝ (V - M) f₂ = 0 := by simpa [coord] using this
      rw [h0, zero_add]
    rw [hV, hVf1, hVf2] at hnorm
    linarith
  have hcirc : ∀ H : EuclideanSpace ℝ (Fin 2), ‖H‖ ^ 2 = 1 →
      (coord H 0) ^ 2 + (coord H 1) ^ 2 + 2 * m * (coord H 1) - u ^ 2 = 0 := by
    intro H hH
    have hnorm := orthonormal_norm_sq_fin2 hf1_norm (e₂ := f₂) rfl (w := H)
    have hH1 : inner ℝ H f₁ = coord H 0 := by
      have hH' : H = (H - M) + M := by abel
      conv_lhs => rw [hH']
      rw [inner_add_left, hMf1, add_zero]
      rfl
    have hH2 : inner ℝ H f₂ = coord H 1 + m := by
      have hH' : H = (H - M) + M := by abel
      conv_lhs => rw [hH']
      rw [inner_add_left]
      rfl
    rw [hH, hH1, hH2] at hnorm
    linear_combination -hnorm - hu2m2
  -- Extract coordinates of A, B, C, D, P, Q
  have hU0 : coord U 0 = -u := by rw [hcoordU]; rfl
  have hU1 : coord U 1 = 0 := by rw [hcoordU]; rfl
  have hV0 : coord V 0 = u := by rw [hcoordV]; rfl
  have hV1 : coord V 1 = 0 := by rw [hcoordV]; rfl
  have hPy : coord P 1 = 0 := by
    have hdet := det_eq_zero_of_collinear (hcoord_col hP.2)
    rw [hU0, hU1, hV0, hV1] at hdet
    have hmul : coord P 1 * (2 * u) = 0 := by linear_combination -hdet
    exact (mul_eq_zero.mp hmul).resolve_right (by linarith [hu_pos])
  have hQy : coord Q 1 = 0 := by
    have hdet := det_eq_zero_of_collinear (hcoord_col hQ.2)
    rw [hU0, hU1, hV0, hV1] at hdet
    have hmul : coord Q 1 * (2 * u) = 0 := by linear_combination -hdet
    exact (mul_eq_zero.mp hmul).resolve_right (by linarith [hu_pos])
  obtain ⟨hyA, hyB, hyAB, t₁, hAt1, hBt1, hqA, hqB, hvAB⟩ :=
    unit_circle_chord_vieta hu_pos hcoord_inj hcoord_comb hcoordU hcoordV hcoordM hcirc
      hA hB hABne hM.1 hdistinct.1
  obtain ⟨hyC, hyD, hyCD, t₂, hCt2, hDt2, hqC, hqD, hvCD⟩ :=
    unit_circle_chord_vieta hu_pos hcoord_inj hcoord_comb hcoordU hcoordV hcoordM hcirc
      hC hD hCDne hM.2 hdistinct.2.1
  have ht12 : t₁ ≠ t₂ := by
    intro ht_eq
    subst ht_eq
    have hroots : ∀ y : ℝ, (t₁ ^ 2 + 1) * y ^ 2 + 2 * m * y - u ^ 2 = 0 →
        y = coord A 1 ∨ y = coord B 1 := by
      intro y hy
      have hdiff1 : (coord A 1 - coord B 1) * ((t₁ ^ 2 + 1) * (coord A 1 + coord B 1) + 2 * m) = 0 := by
        linear_combination hqA - hqB
      have hsum : (t₁ ^ 2 + 1) * (coord A 1 + coord B 1) = -2 * m := by
        have := (mul_eq_zero.mp hdiff1).resolve_left (sub_ne_zero.mpr hyAB)
        linarith
      have hprod_diff : (coord A 1 - coord B 1) * ((t₁ ^ 2 + 1) * coord A 1 * coord B 1 + u ^ 2) = 0 := by
        linear_combination coord B 1 * hqA - coord A 1 * hqB
      have hprod : (t₁ ^ 2 + 1) * coord A 1 * coord B 1 = -u ^ 2 := by
        have := (mul_eq_zero.mp hprod_diff).resolve_left (sub_ne_zero.mpr hyAB)
        linarith
      have hfac : (t₁ ^ 2 + 1) * ((y - coord A 1) * (y - coord B 1)) = 0 := by
        linear_combination hy - y * hsum + hprod
      have h0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt (by positivity : (0 : ℝ) < t₁ ^ 2 + 1))
      rcases mul_eq_zero.mp h0 with h1 | h1
      · left; linarith
      · right; linarith
    have hC_in : C = A ∨ C = B := by
      rcases hroots (coord C 1) hqC with h | h
      · left; apply hcoord_inj; ext i; fin_cases i
        · change coord C 0 = coord A 0; rw [hCt2, hAt1, h]
        · change coord C 1 = coord A 1; exact h
      · right; apply hcoord_inj; ext i; fin_cases i
        · change coord C 0 = coord B 0; rw [hCt2, hBt1, h]
        · change coord C 1 = coord B 1; exact h
    have hD_in : D = A ∨ D = B := by
      rcases hroots (coord D 1) hqD with h | h
      · left; apply hcoord_inj; ext i; fin_cases i
        · change coord D 0 = coord A 0; rw [hDt2, hAt1, h]
        · change coord D 1 = coord A 1; exact h
      · right; apply hcoord_inj; ext i; fin_cases i
        · change coord D 0 = coord B 0; rw [hDt2, hBt1, h]
        · change coord D 1 = coord B 1; exact h
    apply hdistinct.2.2
    rcases hC_in with rfl | rfl <;> rcases hD_in with rfl | rfl
    · exact absurd rfl hCDne
    · rfl
    · exact (segment_symm ℝ _ _).symm
    · exact absurd rfl hCDne
  -- Collinearity equations for P and Q
  have hPeq : coord P 0 * (1 / coord A 1 - 1 / coord C 1) = t₁ - t₂ := by
    have hdet := det_eq_zero_of_collinear (hcoord_col hP.1)
    rw [hPy, hAt1, hCt2] at hdet
    field_simp [hyA, hyC]
    linear_combination hdet
  have hQeq : coord Q 0 * (1 / coord B 1 - 1 / coord D 1) = t₁ - t₂ := by
    have hdet := det_eq_zero_of_collinear (hcoord_col hQ.1)
    rw [hQy, hBt1, hDt2] at hdet
    field_simp [hyB, hyD]
    linear_combination hdet
  have hrel : 1 / coord A 1 - 1 / coord C 1 = -(1 / coord B 1 - 1 / coord D 1) := by
    linarith [hvAB, hvCD]
  have hden_ne : 1 / coord B 1 - 1 / coord D 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQeq
    exact ht12 (sub_eq_zero.mp hQeq.symm)
  have hPQ0 : coord P 0 + coord Q 0 = 0 := by
    have hprod : (coord P 0 + coord Q 0) * (1 / coord B 1 - 1 / coord D 1) = 0 := by
      rw [hrel] at hPeq
      linarith
    exact (mul_eq_zero.mp hprod).resolve_right hden_ne
  apply hcoord_inj
  have hmid : midpoint ℝ P Q = (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add]; norm_num
  rw [hcoordM, hmid, hcoord_comb (1 / 2) (1 / 2) P Q (by norm_num)]
  ext i
  fin_cases i
  · simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change 0 = (1 / 2 : ℝ) * coord P 0 + (1 / 2 : ℝ) * coord Q 0
    linarith
  · simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change 0 = (1 / 2 : ℝ) * coord P 1 + (1 / 2 : ℝ) * coord Q 1
    rw [hPy, hQy]
    ring

private lemma ellipse_norm_sq_eq_one
    {F1 F2 O e₁ e₂ H : EuclideanSpace ℝ (Fin 2)} {a b c r : ℝ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (ha_eq : a = r / 2) (hb_sq : b ^ 2 = a ^ 2 - c ^ 2)
    (he1_norm : ‖e₁‖ = 1) (he2_eq : e₂ = WithLp.toLp 2 ![-(e₁ 1), e₁ 0])
    (hF1O : F1 - O = c • e₁) (hF2O : F2 - O = (-c) • e₁)
    (hHE : dist F1 H + dist F2 H = r) :
    ‖(WithLp.toLp 2 ![inner ℝ (H - O) e₁ / a, inner ℝ (H - O) e₂ / b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
  have he12 : inner ℝ e₁ e₂ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, he2_eq]; simp; ring
  have he1_inner : inner ℝ e₁ e₁ = 1 := by
    rw [real_inner_self_eq_norm_sq, he1_norm, one_pow]
  set d₁ := dist F1 H
  set d₂ := dist F2 H
  have hd_sum : d₁ + d₂ = 2 * a := by rw [ha_eq]; linarith
  set X := inner ℝ (H - O) e₁
  set Y := inner ℝ (H - O) e₂
  have hd1_eq : d₁ = ‖H - F1‖ := by simp only [d₁]; rw [dist_comm, dist_eq_norm]
  have hd2_eq : d₂ = ‖H - F2‖ := by simp only [d₂]; rw [dist_comm, dist_eq_norm]
  have hd1_sq : d₁ ^ 2 = (X - c) ^ 2 + Y ^ 2 := by
    rw [hd1_eq]
    have hHF1 : H - F1 = (H - O) - (F1 - O) := by abel
    have hi1 : inner ℝ (H - F1) e₁ = X - c := by
      rw [hHF1, hF1O, inner_sub_left, inner_smul_left, RCLike.conj_to_real, he1_inner]
      simp [X]
    have hi2 : inner ℝ (H - F1) e₂ = Y := by
      rw [hHF1, hF1O, inner_sub_left, inner_smul_left, RCLike.conj_to_real, he12]
      simp [Y]
    rw [orthonormal_norm_sq_fin2 he1_norm he2_eq (w := H - F1), hi1, hi2]
  have hd2_sq : d₂ ^ 2 = (X + c) ^ 2 + Y ^ 2 := by
    rw [hd2_eq]
    have hHF2 : H - F2 = (H - O) - (F2 - O) := by abel
    have hi1 : inner ℝ (H - F2) e₁ = X + c := by
      rw [hHF2, hF2O, inner_sub_left, inner_smul_left, RCLike.conj_to_real, he1_inner]
      simp [X]
    have hi2 : inner ℝ (H - F2) e₂ = Y := by
      rw [hHF2, hF2O, inner_sub_left, inner_smul_left, RCLike.conj_to_real, he12]
      simp [Y]
    rw [orthonormal_norm_sq_fin2 he1_norm he2_eq (w := H - F2), hi1, hi2]
  have hd_diff : (d₂ - d₁) * (2 * a) = 4 * c * X := by
    calc (d₂ - d₁) * (2 * a) = (d₂ - d₁) * (d₁ + d₂) := by rw [hd_sum]
      _ = d₂ ^ 2 - d₁ ^ 2 := by ring
      _ = (X + c) ^ 2 + Y ^ 2 - ((X - c) ^ 2 + Y ^ 2) := by rw [hd2_sq, hd1_sq]
      _ = 4 * c * X := by ring
  have hd1_val : d₁ * a = a ^ 2 - c * X := by nlinarith [hd_sum, hd_diff]
  have hell : X ^ 2 * b ^ 2 + Y ^ 2 * a ^ 2 = a ^ 2 * b ^ 2 := by
    have h1 : (d₁ * a) ^ 2 = ((X - c) ^ 2 + Y ^ 2) * a ^ 2 := by
      rw [mul_pow, hd1_sq]
    rw [hd1_val] at h1
    nlinarith [hb_sq]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  change (X / a) ^ 2 + (Y / b) ^ 2 = 1
  field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
  linarith [hell]

theorem putnam_1963_a6 (F1 F2 U V A B C D P Q : EuclideanSpace ℝ (Fin 2))
(r : ℝ)
(E : Set (EuclideanSpace ℝ (Fin 2)))
(hE : E = {H : EuclideanSpace ℝ (Fin 2) | dist F1 H + dist F2 H = r})
(M : EuclideanSpace ℝ (Fin 2))
(hMuv : M = midpoint ℝ U V)
(hr : r > dist F1 F2)
(hUV : U ∈ E ∧ V ∈ E ∧ U ≠ V)
(hAB : A ∈ E ∧ B ∈ E ∧ A ≠ B)
(hCD : C ∈ E ∧ D ∈ E ∧ C ≠ D)
(hAC : A ≠ C)
(hBD : B ≠ D)
(hdistinct : segment ℝ A B ≠ segment ℝ U V ∧ segment ℝ C D ≠ segment ℝ U V ∧ segment ℝ A B ≠ segment ℝ C D)
(hM : M ∈ segment ℝ A B ∧ M ∈ segment ℝ C D)
(hP : Collinear ℝ {P, A, C} ∧ Collinear ℝ {P, U, V})
(hQ : Collinear ℝ {Q, B, D} ∧ Collinear ℝ {Q, U, V})
: M = midpoint ℝ P Q := by
  have _ : A ≠ C ∧ B ≠ D := ⟨hAC, hBD⟩
  let O : EuclideanSpace ℝ (Fin 2) := midpoint ℝ F1 F2
  have hO : O = (1 / 2 : ℝ) • F1 + (1 / 2 : ℝ) • F2 := by
    simp only [O, midpoint_eq_smul_add, invOf_eq_inv, smul_add]; norm_num
  set c : ℝ := dist F1 F2 / 2
  set a : ℝ := r / 2
  have hc_nonneg : 0 ≤ c := by simp only [c]; positivity
  have ha_gt_c : c < a := by simp only [a, c]; linarith
  have ha_pos : 0 < a := lt_of_le_of_lt hc_nonneg ha_gt_c
  set b : ℝ := Real.sqrt (a ^ 2 - c ^ 2)
  have hb_sq : b ^ 2 = a ^ 2 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by nlinarith)
  -- Construct orthonormal basis (e₁, e₂) with F1 - O = c • e₁, F2 - O = (-c) • e₁
  have hex_e : ∃ e₁ : EuclideanSpace ℝ (Fin 2), ‖e₁‖ = 1 ∧ F1 - O = c • e₁ ∧ F2 - O = (-c) • e₁ := by
    by_cases hF : F1 = F2
    · refine ⟨WithLp.toLp 2 ![1, 0], ?_, ?_, ?_⟩
      · have hsq : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))]
      · have hc0 : c = 0 := by simp [c, hF]
        rw [hc0, zero_smul, hO, hF]; module
      · have hc0 : c = 0 := by simp [c, hF]
        rw [hc0, neg_zero, zero_smul, hO, hF]; module
    · have hc_pos : 0 < c := by
        simp only [c]
        have : 0 < dist F1 F2 := dist_pos.mpr hF
        linarith
      have hF1O : F1 - O = (1 / 2 : ℝ) • (F1 - F2) := by rw [hO]; module
      have hF2O : F2 - O = (-1 / 2 : ℝ) • (F1 - F2) := by rw [hO]; module
      have hnorm : ‖F1 - O‖ = c := by
        rw [hF1O, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← dist_eq_norm]
        simp only [c]; ring
      refine ⟨(c⁻¹) • (F1 - O), ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hc_pos)), hnorm,
          inv_mul_cancel₀ (ne_of_gt hc_pos)]
      · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc_pos), one_smul]
      · rw [smul_smul, neg_mul, mul_inv_cancel₀ (ne_of_gt hc_pos), neg_one_smul, hF2O, hF1O]
        module
  obtain ⟨e₁, he1_norm, hF1O, hF2O⟩ := hex_e
  let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(e₁ 1), e₁ 0]
  -- Define affine map T : H ↦ (⟨H - O, e₁⟩ / a, ⟨H - O, e₂⟩ / b)
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun H => WithLp.toLp 2 ![inner ℝ (H - O) e₁ / a, inner ℝ (H - O) e₂ / b]
  have hT_inj : Function.Injective T := by
    intro H₁ H₂ heq
    have h0 : inner ℝ (H₁ - O) e₁ = inner ℝ (H₂ - O) e₁ := by
      have := congr_fun (congr_arg WithLp.ofLp heq) 0
      simp only [T] at this
      exact (div_left_inj' (ne_of_gt ha_pos)).mp this
    have h1 : inner ℝ (H₁ - O) e₂ = inner ℝ (H₂ - O) e₂ := by
      have := congr_fun (congr_arg WithLp.ofLp heq) 1
      simp only [T] at this
      exact (div_left_inj' (ne_of_gt hb_pos)).mp this
    have hd1 := orthonormal_decomp_fin2 he1_norm (e₂ := e₂) rfl (w := H₁ - O)
    have hd2 := orthonormal_decomp_fin2 he1_norm (e₂ := e₂) rfl (w := H₂ - O)
    have hsub : H₁ - O = H₂ - O := by rw [hd1, hd2, h0, h1]
    exact sub_left_inj.mp hsub
  have hT_comb : ∀ (s t : ℝ) (X Y : EuclideanSpace ℝ (Fin 2)), s + t = 1 →
      T (s • X + t • Y) = s • T X + t • T Y := by
    intro s t X Y hst
    have hsub : s • X + t • Y - O = s • (X - O) + t • (Y - O) := by
      have hO1 : O = (s + t) • O := by rw [hst, one_smul]
      calc s • X + t • Y - O = s • X + t • Y - (s + t) • O := by rw [← hO1]
        _ = s • (X - O) + t • (Y - O) := by module
    ext i
    fin_cases i
    · simp only [T, hsub, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        inner_add_left, inner_smul_left, RCLike.conj_to_real]
      change (s * inner ℝ (X - O) e₁ + t * inner ℝ (Y - O) e₁) / a =
        s * (inner ℝ (X - O) e₁ / a) + t * (inner ℝ (Y - O) e₁ / a)
      ring
    · simp only [T, hsub, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        inner_add_left, inner_smul_left, RCLike.conj_to_real]
      change (s * inner ℝ (X - O) e₂ + t * inner ℝ (Y - O) e₂) / b =
        s * (inner ℝ (X - O) e₂ / b) + t * (inner ℝ (Y - O) e₂ / b)
      ring
  have hT_mid : ∀ X Y, T (midpoint ℝ X Y) = midpoint ℝ (T X) (T Y) := by
    intro X Y
    rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv, smul_add, smul_add]
    exact hT_comb (2⁻¹) (2⁻¹) X Y (by norm_num)
  have hT_seg_mem : ∀ {X Y Z}, Z ∈ segment ℝ X Y → T Z ∈ segment ℝ (T X) (T Y) := by
    intro X Y Z ⟨s, t, hs, ht, hst, hZ⟩
    exact ⟨s, t, hs, ht, hst, by rw [← hT_comb s t X Y hst, hZ]⟩
  have hT_seg_ne : ∀ {X Y Z W}, segment ℝ X Y ≠ segment ℝ Z W →
      segment ℝ (T X) (T Y) ≠ segment ℝ (T Z) (T W) := by
    intro X Y Z W hne heq
    apply hne
    ext p
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      have hTp : T (s • X + t • Y) ∈ segment ℝ (T Z) (T W) := by
        rw [← heq]
        exact ⟨s, t, hs, ht, hst, (hT_comb s t X Y hst).symm⟩
      obtain ⟨s', t', hs', ht', hst', hp'⟩ := hTp
      rw [← hT_comb s' t' Z W hst'] at hp'
      exact ⟨s', t', hs', ht', hst', hT_inj hp'⟩
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      have hTp : T (s • Z + t • W) ∈ segment ℝ (T X) (T Y) := by
        rw [heq]
        exact ⟨s, t, hs, ht, hst, (hT_comb s t Z W hst).symm⟩
      obtain ⟨s', t', hs', ht', hst', hp'⟩ := hTp
      rw [← hT_comb s' t' X Y hst'] at hp'
      exact ⟨s', t', hs', ht', hst', hT_inj hp'⟩
  have hT_col : ∀ {X Y Z}, Collinear ℝ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2))) →
      Collinear ℝ ({T X, T Y, T Z} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro X Y Z hcol
    rw [collinear_iff_of_mem (Set.mem_insert_of_mem X (Set.mem_insert Y {Z}))] at hcol
    rw [collinear_iff_of_mem (Set.mem_insert_of_mem (T X) (Set.mem_insert (T Y) {T Z}))]
    obtain ⟨v, hv⟩ := hcol
    refine ⟨WithLp.toLp 2 ![inner ℝ v e₁ / a, inner ℝ v e₂ / b], fun p hp => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    have hstep : ∀ W ∈ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2))),
        ∃ s : ℝ, T W = s • WithLp.toLp 2 ![inner ℝ v e₁ / a, inner ℝ v e₂ / b] + T Y := by
      intro W hW
      obtain ⟨s, hs⟩ := hv W hW
      refine ⟨s, ?_⟩
      have hsub : W - O = s • v + (Y - O) := by rw [hs, vadd_eq_add]; abel
      ext i
      fin_cases i
      · simp only [T, hsub, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          inner_add_left, inner_smul_left, RCLike.conj_to_real]
        change (s * inner ℝ v e₁ + inner ℝ (Y - O) e₁) / a =
          s * (inner ℝ v e₁ / a) + inner ℝ (Y - O) e₁ / a
        ring
      · simp only [T, hsub, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          inner_add_left, inner_smul_left, RCLike.conj_to_real]
        change (s * inner ℝ v e₂ + inner ℝ (Y - O) e₂) / b =
          s * (inner ℝ v e₂ / b) + inner ℝ (Y - O) e₂ / b
        ring
    rcases hp with rfl | rfl | rfl
    · exact hstep X (by simp)
    · exact hstep Y (by simp)
    · exact hstep Z (by simp)
  have hT_circle : ∀ H ∈ E, ‖T H‖ ^ 2 = 1 := fun H hHE =>
    ellipse_norm_sq_eq_one ha_pos hb_pos rfl hb_sq he1_norm rfl hF1O hF2O (by rw [hE] at hHE; exact hHE)
  have hmidT := unit_circle_butterfly
    (hT_circle U hUV.1) (hT_circle V hUV.2.1) (fun h => hUV.2.2 (hT_inj h))
    (hT_circle A hAB.1) (hT_circle B hAB.2.1) (fun h => hAB.2.2 (hT_inj h))
    (hT_circle C hCD.1) (hT_circle D hCD.2.1) (fun h => hCD.2.2 (hT_inj h))
    (by rw [hMuv, hT_mid])
    ⟨hT_seg_ne hdistinct.1, hT_seg_ne hdistinct.2.1, hT_seg_ne hdistinct.2.2⟩
    ⟨hT_seg_mem hM.1, hT_seg_mem hM.2⟩
    ⟨hT_col hP.1, hT_col hP.2⟩
    ⟨hT_col hQ.1, hT_col hQ.2⟩
  rw [← hT_mid] at hmidT
  exact hT_inj hmidT
