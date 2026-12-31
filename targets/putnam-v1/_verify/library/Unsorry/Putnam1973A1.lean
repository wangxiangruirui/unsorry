import Mathlib

open Nat Set MeasureTheory Topology Filter

private lemma putnam_1973_a1_part1 (α β γ : ℝ)
    (hαh : α ≤ 1 / 2) (hβh : β ≤ 1 / 2) (hγh : γ ≤ 1 / 2) :
    (1 / 4 : ℝ) ≤ (1 - α) * (1 - β) * (1 - γ) + α * β * γ := by
  have hid : ((1 - α) * (1 - β) * (1 - γ) + α * β * γ) - 1 / 4 =
      ((1 - 2 * α) * (1 - 2 * β) + (1 - 2 * β) * (1 - 2 * γ) +
        (1 - 2 * γ) * (1 - 2 * α)) / 4 := by ring
  nlinarith

private lemma putnam_1973_a1_part2 (α β γ : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    γ * (1 - β) ≤ (1 - α) * (1 - β) * (1 - γ) + α * β * γ ∨
    α * (1 - γ) ≤ (1 - α) * (1 - β) * (1 - γ) + α * β * γ ∨
    β * (1 - α) ≤ (1 - α) * (1 - β) * (1 - γ) + α * β * γ := by
  let s : ℝ := (1 - α) * (1 - β) * (1 - γ) + α * β * γ
  let p : ℝ := γ * (1 - β)
  let q : ℝ := α * (1 - γ)
  let r : ℝ := β * (1 - α)
  have hprod_bound : ∀ u : ℝ, u * (1 - u) ≤ 1 / 4 := fun u => by nlinarith [sq_nonneg (u - 1 / 2)]
  have hquarter_case : (1 / 4 : ℝ) ≤ s → p ≤ s ∨ q ≤ s ∨ r ≤ s := by
    intro hs4
    by_contra h
    push_neg at h
    have hp4 : 1 / 4 < p := lt_of_le_of_lt hs4 h.1
    have hq4 : 1 / 4 < q := lt_of_le_of_lt hs4 h.2.1
    have hr4 : 1 / 4 < r := lt_of_le_of_lt hs4 h.2.2
    have hpqr : p * q * r = (α * (1 - α)) * (β * (1 - β)) * (γ * (1 - γ)) := by
      dsimp only [p, q, r]; ring
    have hle1 : α * (1 - α) ≤ 1 / 4 := hprod_bound α
    have hle2 : β * (1 - β) ≤ 1 / 4 := hprod_bound β
    have hle3 : γ * (1 - γ) ≤ 1 / 4 := hprod_bound γ
    have hnn1 : 0 ≤ α * (1 - α) := mul_nonneg hα0 (by linarith)
    have hnn2 : 0 ≤ β * (1 - β) := mul_nonneg hβ0 (by linarith)
    have hnn3 : 0 ≤ γ * (1 - γ) := mul_nonneg hγ0 (by linarith)
    have hprod_le : (α * (1 - α)) * (β * (1 - β)) * (γ * (1 - γ)) ≤ (1 / 4) * (1 / 4) * (1 / 4) := by
      have h12 : (α * (1 - α)) * (β * (1 - β)) ≤ (1 / 4) * (1 / 4) :=
        mul_le_mul hle1 hle2 hnn2 (by norm_num)
      exact mul_le_mul h12 hle3 hnn3 (by norm_num)
    have hprod_gt : (1 / 4 : ℝ) * (1 / 4) * (1 / 4) < p * q * r := by
      have h12 : (1 / 4 : ℝ) * (1 / 4) < p * q := by nlinarith
      nlinarith
    linarith
  change p ≤ s ∨ q ≤ s ∨ r ≤ s
  by_cases hαh : α ≤ 1 / 2
  · by_cases hγh : γ ≤ 1 / 2
    · by_cases hβh : β ≤ 1 / 2
      · exact hquarter_case (putnam_1973_a1_part1 α β γ hαh hβh hγh)
      · left
        have hid : s - p = (1 - 2 * γ) * (1 - α) * (1 - β) + γ * α * (2 * β - 1) := by
          dsimp only [s, p]; ring
        have t1 : 0 ≤ (1 - 2 * γ) * (1 - α) * (1 - β) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        have t2 : 0 ≤ γ * α * (2 * β - 1) :=
          mul_nonneg (mul_nonneg hγ0 hα0) (by linarith)
        linarith
    · right; left
      have hid : s - q = (1 - 2 * α) * (1 - β) * (1 - γ) + α * β * (2 * γ - 1) := by
        dsimp only [s, q]; ring
      have t1 : 0 ≤ (1 - 2 * α) * (1 - β) * (1 - γ) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have t2 : 0 ≤ α * β * (2 * γ - 1) :=
        mul_nonneg (mul_nonneg hα0 hβ0) (by linarith)
      linarith
  · by_cases hβh : β ≤ 1 / 2
    · right; right
      have hid : s - r = (1 - 2 * β) * (1 - γ) * (1 - α) + β * γ * (2 * α - 1) := by
        dsimp only [s, r]; ring
      have t1 : 0 ≤ (1 - 2 * β) * (1 - γ) * (1 - α) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have t2 : 0 ≤ β * γ * (2 * α - 1) :=
        mul_nonneg (mul_nonneg hβ0 hγ0) (by linarith)
      linarith
    · by_cases hγh : γ ≤ 1 / 2
      · left
        have hid : s - p = (1 - 2 * γ) * (1 - α) * (1 - β) + γ * α * (2 * β - 1) := by
          dsimp only [s, p]; ring
        have t1 : 0 ≤ (1 - 2 * γ) * (1 - α) * (1 - β) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        have t2 : 0 ≤ γ * α * (2 * β - 1) :=
          mul_nonneg (mul_nonneg hγ0 hα0) (by linarith)
        linarith
      · apply hquarter_case
        have hid : s - 1 / 4 =
            ((2 * α - 1) * (2 * β - 1) + (2 * β - 1) * (2 * γ - 1) +
              (2 * γ - 1) * (2 * α - 1)) / 4 := by dsimp only [s]; ring
        nlinarith

theorem putnam_1973_a1 (A B C X Y Z : EuclideanSpace ℝ (Fin 2))
(hnoncol : ¬Collinear ℝ {A, B, C})
(hX : X ∈ segment ℝ B C)
(hY : Y ∈ segment ℝ C A)
(hZ : Z ∈ segment ℝ A B)
: ((dist B X ≤ dist X C ∧ dist C Y ≤ dist Y A ∧ dist A Z ≤ dist Z B) →
volume (convexHull ℝ {X, Y, Z}) ≥ (1/4) * volume (convexHull ℝ {A, B, C})) ∧
sInf {volume (convexHull ℝ {A, Z, Y}), volume (convexHull ℝ {B, X, Z}), volume (convexHull ℝ {C, Y, X})} ≤ volume (convexHull ℝ {X, Y, Z}) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let T0 : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ({0, e0, e1} : Set (EuclideanSpace ℝ (Fin 2)))
  have hvol_tri : ∀ P Q R : EuclideanSpace ℝ (Fin 2),
      volume (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) =
        ENNReal.ofReal |(Q - P) 0 * (R - P) 1 - (Q - P) 1 * (R - P) 0| * volume T0 := by
    intro P Q R
    let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun v => v 0 • (Q - P) + v 1 • (R - P)
        map_add' := fun u v => by
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        map_smul' := fun c v => by
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    let F : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun v => P + L v
        linear := L
        map_vadd' := fun p v => by
          simp only [vadd_eq_add, map_add]
          abel }
    have hF0 : F 0 = P := by
      ext i
      simp [F, L]
    have hFe0 : F e0 = Q := by
      ext i
      simp [F, L, e0, EuclideanSpace.single_apply]
    have hFe1 : F e1 = R := by
      ext i
      simp [F, L, e1, EuclideanSpace.single_apply]
    have himg_pts : F '' ({0, e0, e1} : Set (EuclideanSpace ℝ (Fin 2))) = {P, Q, R} := by
      simp [Set.image_insert_eq, hF0, hFe0, hFe1]
    have hch : convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2))) = F '' T0 := by
      rw [← himg_pts, AffineMap.image_convexHull]
    have hF_comp : F '' T0 = (fun w => P + w) '' (L '' T0) := by
      ext y
      simp only [Set.mem_image, F]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨L x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    have htrans : volume ((fun w => P + w) '' (L '' T0)) = volume (L '' T0) := by
      have hpre : (fun w => P + w) '' (L '' T0) = (fun w => -P + w) ⁻¹' (L '' T0) := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨w, hw, rfl⟩
          simpa [add_assoc] using hw
        · intro hy
          exact ⟨-P + y, hy, by abel⟩
      rw [hpre, measure_preimage_add]
    have hdet : LinearMap.det L = (Q - P) 0 * (R - P) 1 - (Q - P) 1 * (R - P) 0 := by
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix b b L 0 0 = (Q - P) 0 := by
        simp [LinearMap.toMatrix_apply, b, L, EuclideanSpace.basisFun_apply,
          EuclideanSpace.single_apply]
      have h10 : LinearMap.toMatrix b b L 1 0 = (Q - P) 1 := by
        simp [LinearMap.toMatrix_apply, b, L, EuclideanSpace.basisFun_apply,
          EuclideanSpace.single_apply]
      have h01 : LinearMap.toMatrix b b L 0 1 = (R - P) 0 := by
        simp [LinearMap.toMatrix_apply, b, L, EuclideanSpace.basisFun_apply,
          EuclideanSpace.single_apply]
      have h11 : LinearMap.toMatrix b b L 1 1 = (R - P) 1 := by
        simp [LinearMap.toMatrix_apply, b, L, EuclideanSpace.basisFun_apply,
          EuclideanSpace.single_apply]
      rw [h00, h10, h01, h11]
      ring
    rw [hch, hF_comp, htrans, Measure.addHaar_image_linearMap, hdet]
  rcases hX with ⟨a1, α, ha1, hα0, hsumX, hXeq⟩
  rcases hY with ⟨b1, β, hb1, hβ0, hsumY, hYeq⟩
  rcases hZ with ⟨c1, γ, hc1, hγ0, hsumZ, hZeq⟩
  have ha1_eq : a1 = 1 - α := by linarith
  have hb1_eq : b1 = 1 - β := by linarith
  have hc1_eq : c1 = 1 - γ := by linarith
  have hα1 : α ≤ 1 := by linarith
  have hβ1 : β ≤ 1 := by linarith
  have hγ1 : γ ≤ 1 := by linarith
  subst ha1_eq hb1_eq hc1_eq
  let D : ℝ := (B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0
  let s : ℝ := (1 - α) * (1 - β) * (1 - γ) + α * β * γ
  let p : ℝ := γ * (1 - β)
  let q : ℝ := α * (1 - γ)
  let r : ℝ := β * (1 - α)
  have hs_nn : 0 ≤ s :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (mul_nonneg (mul_nonneg hα0 hβ0) hγ0)
  have hp_nn : 0 ≤ p := mul_nonneg hγ0 (by linarith)
  have hq_nn : 0 ≤ q := mul_nonneg hα0 (by linarith)
  have hr_nn : 0 ≤ r := mul_nonneg hβ0 (by linarith)
  have hX0 : X 0 = (1 - α) * B 0 + α * C 0 := by rw [← hXeq]; simp
  have hX1 : X 1 = (1 - α) * B 1 + α * C 1 := by rw [← hXeq]; simp
  have hY0 : Y 0 = (1 - β) * C 0 + β * A 0 := by rw [← hYeq]; simp
  have hY1 : Y 1 = (1 - β) * C 1 + β * A 1 := by rw [← hYeq]; simp
  have hZ0 : Z 0 = (1 - γ) * A 0 + γ * B 0 := by rw [← hZeq]; simp
  have hZ1 : Z 1 = (1 - γ) * A 1 + γ * B 1 := by rw [← hZeq]; simp
  have hdet_XYZ : (Y - X) 0 * (Z - X) 1 - (Y - X) 1 * (Z - X) 0 = s * D := by
    simp only [PiLp.sub_apply, hX0, hX1, hY0, hY1, hZ0, hZ1, D, s]
    ring
  have hdet_AZY : (Z - A) 0 * (Y - A) 1 - (Z - A) 1 * (Y - A) 0 = p * D := by
    simp only [PiLp.sub_apply, hY0, hY1, hZ0, hZ1, D, p]
    ring
  have hdet_BXZ : (X - B) 0 * (Z - B) 1 - (X - B) 1 * (Z - B) 0 = q * D := by
    simp only [PiLp.sub_apply, hX0, hX1, hZ0, hZ1, D, q]
    ring
  have hdet_CYX : (Y - C) 0 * (X - C) 1 - (Y - C) 1 * (X - C) 0 = r * D := by
    simp only [PiLp.sub_apply, hX0, hX1, hY0, hY1, D, r]
    ring
  let V := volume (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))
  have hV_eq : V = ENNReal.ofReal |D| * volume T0 := hvol_tri A B C
  have hV_scale : ∀ (P Q R : EuclideanSpace ℝ (Fin 2)) (c : ℝ), 0 ≤ c →
      (Q - P) 0 * (R - P) 1 - (Q - P) 1 * (R - P) 0 = c * D →
      volume (convexHull ℝ ({P, Q, R} : Set (EuclideanSpace ℝ (Fin 2)))) =
        ENNReal.ofReal c * V := by
    intro P Q R c hc hdet
    rw [hvol_tri P Q R, hdet, abs_mul, abs_of_nonneg hc,
        ENNReal.ofReal_mul hc, mul_assoc, hV_eq]
  have hXYZ : volume (convexHull ℝ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ENNReal.ofReal s * V := hV_scale X Y Z s hs_nn hdet_XYZ
  have hAZY : volume (convexHull ℝ ({A, Z, Y} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ENNReal.ofReal p * V := hV_scale A Z Y p hp_nn hdet_AZY
  have hBXZ : volume (convexHull ℝ ({B, X, Z} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ENNReal.ofReal q * V := hV_scale B X Z q hq_nn hdet_BXZ
  have hCYX : volume (convexHull ℝ ({C, Y, X} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ENNReal.ofReal r * V := hV_scale C Y X r hr_nn hdet_CYX
  have hne_BC : B ≠ C := by
    intro h
    apply hnoncol
    have : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B} := by
      ext x; simp [h]
    rw [this]
    exact collinear_pair ℝ A B
  have hne_CA : C ≠ A := by
    intro h
    apply hnoncol
    have : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B} := by
      ext x; simp [h]; tauto
    rw [this]
    exact collinear_pair ℝ A B
  have hne_AB : A ≠ B := by
    intro h
    apply hnoncol
    have : ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) = {A, C} := by
      ext x; simp [h]
    rw [this]
    exact collinear_pair ℝ A C
  have hdist_seg : ∀ (P Q M : EuclideanSpace ℝ (Fin 2)) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (1 - t) • P + t • Q = M → P ≠ Q → dist P M ≤ dist M Q → t ≤ 1 / 2 := by
    intro P Q M t ht0 ht1 hM hPQ hle
    have h1 : P - M = (-t) • (Q - P) := by
      rw [← hM]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h2 : M - Q = (-(1 - t)) • (Q - P) := by
      rw [← hM]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg,
        abs_of_nonneg ht0, abs_of_nonneg (by linarith)] at hle
    have hpos : 0 < ‖Q - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPQ.symm)
    nlinarith only [hle, hpos]
  constructor
  · intro ⟨hBX, hCY, hAZ⟩
    have hαh : α ≤ 1 / 2 := hdist_seg B C X α hα0 hα1 hXeq hne_BC hBX
    have hβh : β ≤ 1 / 2 := hdist_seg C A Y β hβ0 hβ1 hYeq hne_CA hCY
    have hγh : γ ≤ 1 / 2 := hdist_seg A B Z γ hγ0 hγ1 hZeq hne_AB hAZ
    have hs_ge : (1 / 4 : ℝ) ≤ s := putnam_1973_a1_part1 α β γ hαh hβh hγh
    rw [ge_iff_le, hXYZ]
    have hquarter : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    rw [hquarter]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hs_ge) V
  · have hmin : p ≤ s ∨ q ≤ s ∨ r ≤ s :=
      putnam_1973_a1_part2 α β γ hα0 hα1 hβ0 hβ1 hγ0 hγ1
    rcases hmin with hps | hqs | hrs
    · calc sInf {volume (convexHull ℝ {A, Z, Y}), volume (convexHull ℝ {B, X, Z}),
            volume (convexHull ℝ {C, Y, X})}
          ≤ volume (convexHull ℝ {A, Z, Y}) := sInf_le (by simp)
        _ ≤ volume (convexHull ℝ {X, Y, Z}) := by
            rw [hAZY, hXYZ]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hps) V
    · calc sInf {volume (convexHull ℝ {A, Z, Y}), volume (convexHull ℝ {B, X, Z}),
            volume (convexHull ℝ {C, Y, X})}
          ≤ volume (convexHull ℝ {B, X, Z}) := sInf_le (by simp)
        _ ≤ volume (convexHull ℝ {X, Y, Z}) := by
            rw [hBXZ, hXYZ]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hqs) V
    · calc sInf {volume (convexHull ℝ {A, Z, Y}), volume (convexHull ℝ {B, X, Z}),
            volume (convexHull ℝ {C, Y, X})}
          ≤ volume (convexHull ℝ {C, Y, X}) := sInf_le (by simp)
        _ ≤ volume (convexHull ℝ {X, Y, Z}) := by
            rw [hCYX, hXYZ]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hrs) V
