import Mathlib

noncomputable abbrev putnam_1993_a1_solution : ℝ := 4 / 9

theorem putnam_1993_a1 : 0 < putnam_1993_a1_solution ∧ putnam_1993_a1_solution < (4 * Real.sqrt 2) / 9 ∧ (∫ x in Set.Ioo 0 ((Real.sqrt 2) / 3), max (putnam_1993_a1_solution - (2 * x - 3 * x ^ 3)) 0) = (∫ x in Set.Ioo 0 ((Real.sqrt 6) / 3), max ((2 * x - 3 * x ^ 3) - putnam_1993_a1_solution) 0) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h1_lt_s2 : 1 < Real.sqrt 2 := by nlinarith
  have h1_lt_s3 : 1 < Real.sqrt 3 := by nlinarith
  have hs2_lt_2 : Real.sqrt 2 < 2 := by nlinarith
  have h2_lt_s6 : 2 < Real.sqrt 6 := by nlinarith
  have hs3_lt_s2_1 : Real.sqrt 3 < Real.sqrt 2 + 1 := by nlinarith
  refine ⟨by norm_num [putnam_1993_a1_solution], ?_, ?_⟩
  · dsimp only [putnam_1993_a1_solution]; linarith
  · dsimp only [putnam_1993_a1_solution]
    let f : ℝ → ℝ := fun x => 2 * x - 3 * x ^ 3
    let r₁ : ℝ := (Real.sqrt 3 - 1) / 3
    let r₂ : ℝ := 2 / 3
    let a : ℝ := Real.sqrt 2 / 3
    let b : ℝ := Real.sqrt 6 / 3
    have hr1_pos : 0 < r₁ := by dsimp only [r₁]; linarith
    have hr1_lt_a : r₁ < a := by dsimp only [r₁, a]; linarith
    have ha_lt_r2 : a < r₂ := by dsimp only [a, r₂]; linarith
    have hr2_lt_b : r₂ < b := by dsimp only [r₂, b]; linarith
    have hfac : ∀ x : ℝ, f x - 4 / 9 = (2 - 3 * x) * (x - r₁) * (x + (Real.sqrt 3 + 1) / 3) := by
      intro x
      dsimp only [f, r₁]
      linear_combination (2 - 3 * x) / 9 * hsq3
    have hle_on1 : ∀ x ∈ Set.uIcc (0 : ℝ) r₁, f x ≤ 4 / 9 := by
      intro x hx
      rw [Set.uIcc_of_le hr1_pos.le] at hx
      have h1 : 0 ≤ 2 - 3 * x := by dsimp only [r₂] at ha_lt_r2; linarith [hx.2, hr1_lt_a, ha_lt_r2]
      have h2 : x - r₁ ≤ 0 := by linarith [hx.2]
      have h3 : 0 ≤ x + (Real.sqrt 3 + 1) / 3 := by linarith [hx.1]
      have hprod : (2 - 3 * x) * (x - r₁) * (x + (Real.sqrt 3 + 1) / 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3
      linarith [hfac x]
    have hge_on2 : ∀ x ∈ Set.uIcc r₁ r₂, 4 / 9 ≤ f x := by
      intro x hx
      rw [Set.uIcc_of_le (le_trans hr1_lt_a.le ha_lt_r2.le)] at hx
      have h1 : 0 ≤ 2 - 3 * x := by dsimp only [r₂] at hx; linarith [hx.2]
      have h2 : 0 ≤ x - r₁ := by linarith [hx.1]
      have h3 : 0 ≤ x + (Real.sqrt 3 + 1) / 3 := by linarith [hx.1, hr1_pos]
      have hprod : 0 ≤ (2 - 3 * x) * (x - r₁) * (x + (Real.sqrt 3 + 1) / 3) :=
        mul_nonneg (mul_nonneg h1 h2) h3
      linarith [hfac x]
    have hle_on3 : ∀ x ∈ Set.uIcc r₂ b, f x ≤ 4 / 9 := by
      intro x hx
      rw [Set.uIcc_of_le hr2_lt_b.le] at hx
      have h1 : 2 - 3 * x ≤ 0 := by dsimp only [r₂] at hx; linarith [hx.1]
      have h2 : 0 ≤ x - r₁ := by linarith [hx.1, hr1_lt_a, ha_lt_r2]
      have h3 : 0 ≤ x + (Real.sqrt 3 + 1) / 3 := by linarith [hx.1, hr1_pos, hr1_lt_a, ha_lt_r2]
      have hprod : (2 - 3 * x) * (x - r₁) * (x + (Real.sqrt 3 + 1) / 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 h2) h3
      linarith [hfac x]
    have hcont_f : Continuous f :=
      (continuous_const.mul continuous_id).sub (continuous_const.mul (continuous_id.pow 3))
    have hcont_l : Continuous (fun x => max (4 / 9 - f x) 0) :=
      (continuous_const.sub hcont_f).max continuous_const
    have hcont_r : Continuous (fun x => max (f x - 4 / 9) 0) :=
      (hcont_f.sub continuous_const).max continuous_const
    change (∫ x in Set.Ioo 0 a, max (4 / 9 - f x) 0) = ∫ x in Set.Ioo 0 b, max (f x - 4 / 9) 0
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ a),
        ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ b)]
    -- Split LHS at r₁
    have hlhs_split : (∫ x in (0 : ℝ)..a, max (4 / 9 - f x) 0) =
        (∫ x in (0 : ℝ)..r₁, max (4 / 9 - f x) 0) + ∫ x in r₁..a, max (4 / 9 - f x) 0 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_l.intervalIntegrable 0 r₁) (hcont_l.intervalIntegrable r₁ a)).symm
    have hlhs1 : (∫ x in (0 : ℝ)..r₁, max (4 / 9 - f x) 0) = ∫ x in (0 : ℝ)..r₁, (4 / 9 - f x) :=
      intervalIntegral.integral_congr fun x hx => max_eq_left (sub_nonneg.mpr (hle_on1 x hx))
    have hlhs2 : (∫ x in r₁..a, max (4 / 9 - f x) 0) = 0 := by
      have hcongr : (∫ x in r₁..a, max (4 / 9 - f x) 0) = ∫ _ in r₁..a, (0 : ℝ) :=
        intervalIntegral.integral_congr fun x hx => by
          have hx' : x ∈ Set.uIcc r₁ r₂ := by
            rw [Set.uIcc_of_le hr1_lt_a.le] at hx
            rw [Set.uIcc_of_le (le_trans hr1_lt_a.le ha_lt_r2.le)]
            exact ⟨hx.1, le_trans hx.2 ha_lt_r2.le⟩
          exact max_eq_right (sub_nonpos.mpr (hge_on2 x hx'))
      rw [hcongr, intervalIntegral.integral_zero]
    -- Split RHS at r₁ and r₂
    have hrhs_split1 : (∫ x in (0 : ℝ)..b, max (f x - 4 / 9) 0) =
        (∫ x in (0 : ℝ)..r₁, max (f x - 4 / 9) 0) + ∫ x in r₁..b, max (f x - 4 / 9) 0 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_r.intervalIntegrable 0 r₁) (hcont_r.intervalIntegrable r₁ b)).symm
    have hrhs_split2 : (∫ x in r₁..b, max (f x - 4 / 9) 0) =
        (∫ x in r₁..r₂, max (f x - 4 / 9) 0) + ∫ x in r₂..b, max (f x - 4 / 9) 0 :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_r.intervalIntegrable r₁ r₂) (hcont_r.intervalIntegrable r₂ b)).symm
    have hrhs1 : (∫ x in (0 : ℝ)..r₁, max (f x - 4 / 9) 0) = 0 := by
      have hcongr : (∫ x in (0 : ℝ)..r₁, max (f x - 4 / 9) 0) = ∫ _ in (0 : ℝ)..r₁, (0 : ℝ) :=
        intervalIntegral.integral_congr fun x hx => max_eq_right (sub_nonpos.mpr (hle_on1 x hx))
      rw [hcongr, intervalIntegral.integral_zero]
    have hrhs2 : (∫ x in r₁..r₂, max (f x - 4 / 9) 0) = ∫ x in r₁..r₂, (f x - 4 / 9) :=
      intervalIntegral.integral_congr fun x hx => max_eq_left (sub_nonneg.mpr (hge_on2 x hx))
    have hrhs3 : (∫ x in r₂..b, max (f x - 4 / 9) 0) = 0 := by
      have hcongr : (∫ x in r₂..b, max (f x - 4 / 9) 0) = ∫ _ in r₂..b, (0 : ℝ) :=
        intervalIntegral.integral_congr fun x hx => max_eq_right (sub_nonpos.mpr (hle_on3 x hx))
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hlhs_split, hlhs1, hlhs2, add_zero, hrhs_split1, hrhs_split2, hrhs1, hrhs2, hrhs3, zero_add, add_zero]
    -- Apply FTC with antiderivative F x = x^2 - (3/4) x^4 - (4/9) x
    let F : ℝ → ℝ := fun x => x ^ 2 - (3 / 4 : ℝ) * x ^ 4 - (4 / 9 : ℝ) * x
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (f x - 4 / 9) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ 1) x := by simpa using hasDerivAt_pow 2 x
      have h2 : HasDerivAt (fun t : ℝ => (3 / 4 : ℝ) * t ^ 4) ((3 / 4 : ℝ) * (4 * x ^ 3)) x := by
        simpa using (hasDerivAt_pow 4 x).const_mul (3 / 4 : ℝ)
      have h3 : HasDerivAt (fun t : ℝ => (4 / 9 : ℝ) * t) (4 / 9 : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (4 / 9 : ℝ)
      convert (h1.sub h2).sub h3 using 1
      dsimp only [f]; ring
    have hF_neg_deriv : ∀ x : ℝ, HasDerivAt (fun t => -F t) (4 / 9 - f x) x := by
      intro x
      convert (hF_deriv x).neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_neg_deriv x)
          ((continuous_const.sub hcont_f).intervalIntegrable 0 r₁),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x)
          ((hcont_f.sub continuous_const).intervalIntegrable r₁ r₂)]
    have hF0 : F 0 = 0 := by dsimp only [F]; norm_num
    have hFr2 : F r₂ = 0 := by dsimp only [F, r₂]; norm_num
    rw [hF0, hFr2]
    ring
