import Mathlib

private def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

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

private lemma same_side_of_hconvex (n : ℕ) (hn : n ≥ 3)
    (L : ZMod n → EuclideanSpace ℝ (Fin 2))
    (hnoncol : ∀ i j k : ZMod n, i ≠ j ∧ j ≠ k ∧ k ≠ i → ¬Collinear ℝ {L i, L j, L k})
    (hconvex : ∀ i : ZMod n, segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ {L j | j : ZMod n}) = ∅)
    (i j k : ZMod n) (hji : j ≠ i) (hji1 : j ≠ i + 1) (hki : k ≠ i) (hki1 : k ≠ i + 1) :
    0 < det2 (L (i + 1) - L i) (L j - L i) * det2 (L (i + 1) - L i) (L k - L i) := by
  haveI : NeZero n := ⟨by omega⟩
  have hii1 : i ≠ i + 1 := by
    intro h
    have h10 : (1 : ZMod n) = 0 := by
      have := congrArg (fun x : ZMod n => x - i) h
      simpa using this.symm
    have hval : (1 : ZMod n).val = 0 := by rw [h10, ZMod.val_zero]
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hj_ne : det2 (L (i + 1) - L i) (L j - L i) ≠ 0 :=
    det2_ne_zero_of_not_collinear (hnoncol i (i + 1) j ⟨hii1, hji1.symm, hji⟩)
  have hk_ne : det2 (L (i + 1) - L i) (L k - L i) ≠ 0 :=
    det2_ne_zero_of_not_collinear (hnoncol i (i + 1) k ⟨hii1, hki1.symm, hki⟩)
  by_contra hle
  push_neg at hle
  have hneg : det2 (L (i + 1) - L i) (L j - L i) * det2 (L (i + 1) - L i) (L k - L i) < 0 :=
    lt_of_le_of_ne hle (mul_ne_zero hj_ne hk_ne)
  suffices hcontra : ∀ j' k' : ZMod n,
      0 < det2 (L (i + 1) - L i) (L j' - L i) →
      det2 (L (i + 1) - L i) (L k' - L i) < 0 → False by
    rcases lt_or_gt_of_ne hj_ne with hj_lt | hj_gt
    · have hk_gt : 0 < det2 (L (i + 1) - L i) (L k - L i) := by nlinarith
      exact hcontra k j hk_gt hj_lt
    · have hk_lt : det2 (L (i + 1) - L i) (L k - L i) < 0 := by nlinarith
      exact hcontra j k hj_gt hk_lt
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
    intro u
    unfold det2
    have h0 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) => (P - A) 0) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).comp (continuous_id.sub continuous_const)
    have h1 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) => (P - A) 1) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 1).comp (continuous_id.sub continuous_const)
    exact (h0.mul continuous_const).sub (h1.mul continuous_const)
  have hcont_det' : ∀ u : EuclideanSpace ℝ (Fin 2), Continuous (fun P : EuclideanSpace ℝ (Fin 2) => det2 u (P - A)) := by
    intro u
    unfold det2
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
  have hU_sub : U ⊆ convexHull ℝ {L m | m : ZMod n} := by
    intro P hP
    rcases hP with ⟨⟨⟨hα1P, hβ1P⟩, hα2P⟩, hβ2P⟩
    have hAi : A ∈ {L m | m : ZMod n} := ⟨i, rfl⟩
    have hBi : B ∈ {L m | m : ZMod n} := ⟨i + 1, rfl⟩
    have hC1 : C₁ ∈ {L m | m : ZMod n} := ⟨j', rfl⟩
    have hC2 : C₂ ∈ {L m | m : ZMod n} := ⟨k', rfl⟩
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
  have hM_int : M ∈ interior (convexHull ℝ {L m | m : ZMod n}) :=
    mem_interior.mpr ⟨U, hU_sub, hU_open, hM_in_U⟩
  have hM_seg : M ∈ segment ℝ (L i) (L (i + 1)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hempty := hconvex i
  have : M ∈ segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ {L m | m : ZMod n}) :=
    ⟨hM_seg, hM_int⟩
  rw [hempty] at this
  exact this

private lemma zmod_ne_add_one (n : ℕ) (hn : n ≥ 3) (i : ZMod n) : i ≠ i + 1 := by
  haveI : NeZero n := ⟨by omega⟩
  intro h
  have h10 : (1 : ZMod n) = 0 := by
    have := congrArg (fun x : ZMod n => x - i) h
    simpa using this.symm
  have hval : (1 : ZMod n).val = 0 := by rw [h10, ZMod.val_zero]
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma zmod_sub_one_ne_add_one (n : ℕ) (hn : n ≥ 3) (i : ZMod n) : i - 1 ≠ i + 1 := by
  haveI : NeZero n := ⟨by omega⟩
  intro h
  have h20 : ((2 : ℕ) : ZMod n) = 0 := by
    have hsub : (i - 1) - (i - 1) = (i + 1) - (i - 1) := congrArg (fun x : ZMod n => x - (i - 1)) h
    have h2 : (i + 1) - (i - 1) = ((2 : ℕ) : ZMod n) := by push_cast; ring
    rw [sub_self, h2] at hsub
    exact hsub.symm
  have hval : ((2 : ℕ) : ZMod n).val = 0 := by rw [h20, ZMod.val_zero]
  rw [ZMod.val_natCast_of_lt (by omega)] at hval
  omega

private lemma cone_decomp (n : ℕ) (hn : n ≥ 3)
    (L : ZMod n → EuclideanSpace ℝ (Fin 2))
    (hnoncol : ∀ i j k : ZMod n, i ≠ j ∧ j ≠ k ∧ k ≠ i → ¬Collinear ℝ {L i, L j, L k})
    (hconvex : ∀ i : ZMod n, segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ {L j | j : ZMod n}) = ∅)
    (i j : ZMod n) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ (j ≠ i → j ≠ i - 1 → 0 < β) ∧
      L j - L i = α • (L (i - 1) - L i) + β • (L (i + 1) - L i) := by
  have h1 : i ≠ i + 1 := zmod_ne_add_one n hn i
  have h2 : i - 1 ≠ i := by
    intro h; exact zmod_ne_add_one n hn (i - 1) (by rw [sub_add_cancel]; exact h)
  have h3 : i - 1 ≠ i + 1 := zmod_sub_one_ne_add_one n hn i
  set v₁ := L (i - 1) - L i
  set v₂ := L (i + 1) - L i
  set D := det2 v₂ v₁
  have hD_ne : D ≠ 0 :=
    det2_ne_zero_of_not_collinear (hnoncol i (i + 1) (i - 1) ⟨h1, h3.symm, h2⟩)
  set α := det2 v₂ (L j - L i) / D
  set β := det2 (L j - L i) v₁ / D
  have hcomb : L j - L i = α • v₁ + β • v₂ := by
    ext idx
    fin_cases idx
    · have hmul : (L j - L i) 0 * D = (α • v₁ + β • v₂) 0 * D := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α, β]
        have h1 : det2 v₂ (L j - L i) / D * D = det2 v₂ (L j - L i) := div_mul_cancel₀ _ hD_ne
        have h2 : det2 (L j - L i) v₁ / D * D = det2 (L j - L i) v₁ := div_mul_cancel₀ _ hD_ne
        calc (L j - L i) 0 * D
            = det2 v₂ (L j - L i) * v₁ 0 + det2 (L j - L i) v₁ * v₂ 0 := by
                simp only [D, det2, v₁, v₂, PiLp.sub_apply]; ring
          _ = (det2 v₂ (L j - L i) / D * D) * v₁ 0 + (det2 (L j - L i) v₁ / D * D) * v₂ 0 := by
                rw [h1, h2]
          _ = (det2 v₂ (L j - L i) / D * v₁ 0 + det2 (L j - L i) v₁ / D * v₂ 0) * D := by ring
      exact mul_right_cancel₀ hD_ne hmul
    · have hmul : (L j - L i) 1 * D = (α • v₁ + β • v₂) 1 * D := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, α, β]
        have h1 : det2 v₂ (L j - L i) / D * D = det2 v₂ (L j - L i) := div_mul_cancel₀ _ hD_ne
        have h2 : det2 (L j - L i) v₁ / D * D = det2 (L j - L i) v₁ := div_mul_cancel₀ _ hD_ne
        calc (L j - L i) 1 * D
            = det2 v₂ (L j - L i) * v₁ 1 + det2 (L j - L i) v₁ * v₂ 1 := by
                simp only [D, det2, v₁, v₂, PiLp.sub_apply]; ring
          _ = (det2 v₂ (L j - L i) / D * D) * v₁ 1 + (det2 (L j - L i) v₁ / D * D) * v₂ 1 := by
                rw [h1, h2]
          _ = (det2 v₂ (L j - L i) / D * v₁ 1 + det2 (L j - L i) v₁ / D * v₂ 1) * D := by ring
      exact mul_right_cancel₀ hD_ne hmul
  have hα_nn : 0 ≤ α := by
    by_cases hji : j = i
    · subst hji; simp [α, det2]
    · by_cases hji1 : j = i + 1
      · subst hji1
        have : det2 v₂ (L (i + 1) - L i) = 0 := by dsimp only [v₂, det2]; ring
        simp [α, this]
      · have hpos := same_side_of_hconvex n hn L hnoncol hconvex i j (i - 1) hji hji1 h2 h3
        exact le_of_lt (div_pos_iff.mpr (by
          rcases lt_or_gt_of_ne hD_ne with hDlt | hDgt
          · right; exact ⟨by nlinarith, hDlt⟩
          · left; exact ⟨by nlinarith, hDgt⟩))
  have hβ_pos : j ≠ i → j ≠ i - 1 → 0 < β := by
    intro hji hji'
    have hprev := same_side_of_hconvex n hn L hnoncol hconvex (i - 1) j (i + 1)
      hji' (by rwa [sub_add_cancel]) h3.symm (by rw [sub_add_cancel]; exact h1.symm)
    rw [sub_add_cancel] at hprev
    have hnum : det2 (L i - L (i - 1)) (L j - L (i - 1)) = det2 (L j - L i) v₁ := by
      simp only [det2, v₁, PiLp.sub_apply]; ring
    have hden : det2 (L i - L (i - 1)) (L (i + 1) - L (i - 1)) = D := by
      simp only [D, det2, v₁, v₂, PiLp.sub_apply]; ring
    rw [hnum, hden] at hprev
    exact div_pos_iff.mpr (by
      rcases lt_or_gt_of_ne hD_ne with hDlt | hDgt
      · right; exact ⟨by nlinarith, hDlt⟩
      · left; exact ⟨by nlinarith, hDgt⟩)
  have hβ_nn : 0 ≤ β := by
    by_cases hji : j = i
    · subst hji; simp [β, det2]
    · by_cases hji' : j = i - 1
      · subst hji'
        have : det2 (L (i - 1) - L i) v₁ = 0 := by dsimp only [v₁, det2]; ring
        simp [β, this]
      · exact (hβ_pos hji hji').le
  exact ⟨α, β, hα_nn, hβ_nn, hβ_pos, hcomb⟩

private lemma proj_upvar_le_vertex_diff (n : ℕ) (hn : n ≥ 3)
    (L : ZMod n → EuclideanSpace ℝ (Fin 2))
    (hnoncol : ∀ i j k : ZMod n, i ≠ j ∧ j ≠ k ∧ k ≠ i → ¬Collinear ℝ {L i, L j, L k})
    (hconvex : ∀ i : ZMod n, segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ {L j | j : ZMod n}) = ∅)
    (coord : Fin 2) :
    ∃ a b : ZMod n, ∑ i : Fin n, max (L (i + 1) coord - L i coord) 0 ≤ L a coord - L b coord := by
  haveI : NeZero n := ⟨by omega⟩
  let f : ZMod n → ℝ := fun i => L i coord
  let eFin : Fin n ≃ ZMod n :=
    { toFun := fun i => (i.val : ZMod n)
      invFun := fun i => ⟨i.val, ZMod.val_lt i⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.2)
      right_inv := fun i => ZMod.natCast_zmod_val i }
  have hsum_eq : ∑ i : Fin n, max (L (i + 1) coord - L i coord) 0 =
      ∑ i : ZMod n, max (f (i + 1) - f i) 0 := by
    refine Fintype.sum_equiv eFin _ _ (fun i => ?_)
    rfl
  rw [hsum_eq]
  let up : ZMod n → Prop := fun i => f i < f (i + 1)
  let isStart : ZMod n → Prop := fun i => up i ∧ ¬up (i - 1)
  have hstart_uniq : ∀ i₁ i₂ : ZMod n, isStart i₁ → isStart i₂ → i₁ = i₂ := by
    intro i₁ i₂ ⟨hu1, hnu1⟩ ⟨hu2, hnu2⟩
    have hge1 : f i₁ ≤ f (i₁ - 1) := by
      have : ¬(f (i₁ - 1) < f ((i₁ - 1) + 1)) := hnu1
      rw [sub_add_cancel] at this
      exact not_lt.mp this
    have hge2 : f i₂ ≤ f (i₂ - 1) := by
      have : ¬(f (i₂ - 1) < f ((i₂ - 1) + 1)) := hnu2
      rw [sub_add_cancel] at this
      exact not_lt.mp this
    rcases cone_decomp n hn L hnoncol hconvex i₁ i₂ with ⟨α1, β1, hα1, hβ1, hβ1_pos, hcomb1⟩
    rcases cone_decomp n hn L hnoncol hconvex i₂ i₁ with ⟨α2, β2, hα2, hβ2, _, hcomb2⟩
    have hf1 : f i₂ - f i₁ = α1 * (f (i₁ - 1) - f i₁) + β1 * (f (i₁ + 1) - f i₁) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v coord) hcomb1
      simpa [f] using this
    have hf2 : f i₁ - f i₂ = α2 * (f (i₂ - 1) - f i₂) + β2 * (f (i₂ + 1) - f i₂) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v coord) hcomb2
      simpa [f] using this
    have hle1 : f i₁ ≤ f i₂ := by nlinarith
    have hle2 : f i₂ ≤ f i₁ := by nlinarith
    have heq : f i₁ = f i₂ := le_antisymm hle1 hle2
    by_contra hne
    have hne' : i₂ ≠ i₁ - 1 := by
      intro h
      have hsucc : i₂ + 1 = i₁ := by rw [h, sub_add_cancel]
      have : f i₂ < f i₁ := by rw [← hsucc]; exact hu2
      linarith
    have hβ1_gt : 0 < β1 := hβ1_pos (fun h => hne h.symm) hne'
    nlinarith
  by_cases hall_not : ∀ i : ZMod n, ¬up i
  · refine ⟨0, 0, ?_⟩
    have hzero : ∀ i : ZMod n, max (f (i + 1) - f i) 0 = 0 := by
      intro i
      have hle : f (i + 1) - f i ≤ 0 := by
        have := not_lt.mp (hall_not i)
        linarith
      exact max_eq_right hle
    simp [hzero]
  · push_neg at hall_not
    rcases hall_not with ⟨i₀, hi₀⟩
    have hex_not : ∃ j₀ : ZMod n, ¬up j₀ := by
      by_contra hall
      push_neg at hall
      have hsum0 : ∑ i : ZMod n, (f (i + 1) - f i) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hshift : ∑ i : ZMod n, f (i + 1) = ∑ i : ZMod n, f i :=
          Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ (fun _ => rfl)
        rw [hshift, sub_self]
      have hpos : 0 < ∑ i : ZMod n, (f (i + 1) - f i) :=
        Finset.sum_pos (fun i _ => sub_pos.mpr (hall i)) ⟨i₀, Finset.mem_univ _⟩
      linarith
    rcases hex_not with ⟨j₀, hj₀⟩
    have hex_start : ∃ b : ZMod n, isStart b := by
      have hex_k : ∃ k : ℕ, up (j₀ + (k : ZMod n)) := by
        refine ⟨(i₀ - j₀).val, ?_⟩
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
        exact hi₀
      classical
      let k := Nat.find hex_k
      have hk_up : up (j₀ + (k : ZMod n)) := Nat.find_spec hex_k
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at hk_up
        simp only [Nat.cast_zero, add_zero] at hk_up
        exact hj₀ hk_up
      have hk_prev : ¬up (j₀ + ((k - 1 : ℕ) : ZMod n)) := Nat.find_min hex_k (by omega)
      refine ⟨j₀ + (k : ZMod n), hk_up, ?_⟩
      have hprev_eq : j₀ + (k : ZMod n) - 1 = j₀ + ((k - 1 : ℕ) : ZMod n) := by
        have hk1 : (k : ZMod n) = ((k - 1 : ℕ) : ZMod n) + 1 := by
          have : k = (k - 1) + 1 := by omega
          conv_lhs => rw [this]
          push_cast; rfl
        rw [hk1]; ring
      rw [hprev_eq]
      exact hk_prev
    rcases hex_start with ⟨b, hb_start⟩
    have hex_m : ∃ k : ℕ, ¬up (b + (k : ZMod n)) := by
      refine ⟨(j₀ - b).val, ?_⟩
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
      exact hj₀
    classical
    let m := Nat.find hex_m
    have hm_not : ¬up (b + (m : ZMod n)) := Nat.find_spec hex_m
    have hm_lt : m < n := by
      have hle : m ≤ (j₀ - b).val := Nat.find_min' hex_m (by rw [ZMod.natCast_zmod_val, add_sub_cancel]; exact hj₀)
      exact lt_of_le_of_lt hle (ZMod.val_lt _)
    have hm_after : ∀ k : ℕ, m ≤ k → k < n → ¬up (b + (k : ZMod n)) := by
      intro k
      induction k with
      | zero =>
        intro hmk _
        have hm0 : m = 0 := by omega
        rw [← hm0]; exact hm_not
      | succ k ih =>
        intro hmk hkn
        by_cases heq : k + 1 = m
        · rw [heq]; exact hm_not
        · have hprev : ¬up (b + (k : ZMod n)) := ih (by omega) (by omega)
          intro hup
          have hst : isStart (b + ((k + 1 : ℕ) : ZMod n)) := by
            refine ⟨hup, ?_⟩
            have : b + ((k + 1 : ℕ) : ZMod n) - 1 = b + (k : ZMod n) := by push_cast; ring
            rw [this]; exact hprev
          have hbeq : b + ((k + 1 : ℕ) : ZMod n) = b := (hstart_uniq _ _ hb_start hst).symm
          have hk0 : ((k + 1 : ℕ) : ZMod n) = 0 := by
            have := congrArg (fun x : ZMod n => x - b) hbeq
            simpa using this
          have hval : ((k + 1 : ℕ) : ZMod n).val = 0 := by rw [hk0, ZMod.val_zero]
          rw [ZMod.val_natCast_of_lt hkn] at hval
          omega
    have hreindex : ∑ i : ZMod n, max (f (i + 1) - f i) 0 =
        ∑ k ∈ Finset.range n, max (f (b + ((k + 1 : ℕ) : ZMod n)) - f (b + (k : ZMod n))) 0 := by
      have h1 : ∑ i : ZMod n, max (f (i + 1) - f i) 0 =
          ∑ k : Fin n, max (f (b + (k.val : ZMod n) + 1) - f (b + (k.val : ZMod n))) 0 := by
        let e : Fin n ≃ ZMod n := eFin.trans (Equiv.addLeft b)
        refine (Fintype.sum_equiv e _ _ (fun k => ?_)).symm
        rfl
      rw [h1, Fin.sum_univ_eq_sum_range (fun k => max (f (b + (k : ZMod n) + 1) - f (b + (k : ZMod n))) 0)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      push_cast
      rw [add_assoc]
    rw [hreindex]
    have hsplit : ∑ k ∈ Finset.range n, max (f (b + ((k + 1 : ℕ) : ZMod n)) - f (b + (k : ZMod n))) 0 =
        ∑ k ∈ Finset.range m, (f (b + ((k + 1 : ℕ) : ZMod n)) - f (b + (k : ZMod n))) := by
      rw [← Finset.sum_subset (Finset.range_mono hm_lt.le)]
      · refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkm : k < m := Finset.mem_range.mp hk
        have hup : up (b + (k : ZMod n)) := by
          by_contra hnot
          exact Nat.find_min hex_m hkm hnot
        have hpos : 0 ≤ f (b + ((k + 1 : ℕ) : ZMod n)) - f (b + (k : ZMod n)) := by
          have : f (b + (k : ZMod n)) < f (b + (k : ZMod n) + 1) := hup
          push_cast; rw [← add_assoc]; linarith
        exact max_eq_left hpos
      · intro k hkn hkm
        have hk_lt : k < n := Finset.mem_range.mp hkn
        have hk_ge : m ≤ k := Nat.not_lt.mp (by simpa [Finset.mem_range] using hkm)
        have hnot := hm_after k hk_ge hk_lt
        have hle : f (b + ((k + 1 : ℕ) : ZMod n)) - f (b + (k : ZMod n)) ≤ 0 := by
          have := not_lt.mp hnot
          push_cast; rw [← add_assoc]; linarith
        exact max_eq_right hle
    rw [hsplit, Finset.sum_range_sub (fun k => f (b + (k : ZMod n))) m]
    refine ⟨b + (m : ZMod n), b, ?_⟩
    simp [f]

theorem putnam_1966_b1_proj_x_pos_variation_le_one (n : ℕ) (hn : n ≥ 3) (L : ZMod n → (EuclideanSpace ℝ (Fin 2))) (hsq : ∀ i : ZMod n, L i 0 ∈ Set.Icc 0 1 ∧ L i 1 ∈ Set.Icc 0 1) (hnoncol : ∀ i j k : ZMod n, i ≠ j ∧ j ≠ k ∧ k ≠ i → ¬Collinear ℝ {L i, L j, L k}) (hconvex : ∀ i : ZMod n, segment ℝ (L i) (L (i + 1)) ∩ interior (convexHull ℝ {L j | j : ZMod n}) = ∅) : ∑ i : Fin n, max (L (i + 1) 0 - L i 0) 0 ≤ 1 := by
  rcases proj_upvar_le_vertex_diff n hn L hnoncol hconvex 0 with ⟨a, b, hab⟩
  have ha : L a 0 ≤ 1 := (hsq a).1.2
  have hb : 0 ≤ L b 0 := (hsq b).1.1
  linarith
