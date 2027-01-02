import Mathlib

open Set
noncomputable abbrev putnam_2003_a3_solution : ℝ := 2 * Real.sqrt 2 - 1

theorem putnam_2003_a3 (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, f x = |Real.sin x + Real.cos x + Real.tan x + 1 / Real.tan x + 1 / Real.cos x + 1 / Real.sin x|) :
    IsLeast (Set.range f) putnam_2003_a3_solution := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by nlinarith
  have hsqrt2_lt2 : Real.sqrt 2 < 3 / 2 := by nlinarith
  have halg : ∀ x : ℝ, Real.sin x ≠ 0 → Real.cos x ≠ 0 →
      Real.sin x + Real.cos x + Real.tan x + 1 / Real.tan x + 1 / Real.cos x + 1 / Real.sin x =
      (Real.sin x + Real.cos x) + 2 / (Real.sin x + Real.cos x - 1) := by
    intro x hsin hcos
    have hsc_sq := Real.sin_sq_add_cos_sq x
    have hs1 : Real.sin x + Real.cos x - 1 ≠ 0 := by
      intro h0
      have h1 : Real.sin x + Real.cos x = 1 := by linarith
      have h2 : (Real.sin x + Real.cos x) ^ 2 = 1 := by rw [h1, one_pow]
      have h3 : Real.sin x * Real.cos x = 0 := by nlinarith
      exact mul_ne_zero hsin hcos h3
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hsin, hcos, hs1]
    linear_combination (Real.sin x + Real.cos x) * hsc_sq
  constructor
  · -- Show 2 * √2 - 1 ∈ Set.range f
    let t : ℝ := (1 - Real.sqrt 2) / Real.sqrt 2
    have ht_ge : -1 ≤ t := by
      dsimp only [t]
      rw [le_div_iff₀ hsqrt2_pos]
      linarith
    have ht_le : t ≤ 1 := by
      dsimp only [t]
      rw [div_le_iff₀ hsqrt2_pos]
      linarith
    let x : ℝ := Real.arcsin t - Real.pi / 4
    refine ⟨x, ?_⟩
    have hsum : Real.sin x + Real.cos x = 1 - Real.sqrt 2 := by
      have hadd : Real.sin (x + Real.pi / 4) =
          Real.sin x * Real.cos (Real.pi / 4) + Real.cos x * Real.sin (Real.pi / 4) :=
        Real.sin_add x (Real.pi / 4)
      have hx_eq : x + Real.pi / 4 = Real.arcsin t := by simp only [x]; ring
      rw [hx_eq, Real.sin_arcsin ht_ge ht_le, Real.cos_pi_div_four, Real.sin_pi_div_four] at hadd
      have hmul : (Real.sin x + Real.cos x) * (Real.sqrt 2 / 2) = t := by linarith
      have h2 : (Real.sin x + Real.cos x) = t * Real.sqrt 2 := by
        have : Real.sqrt 2 / 2 * Real.sqrt 2 = 1 := by nlinarith
        nlinarith
      rw [h2]
      dsimp only [t]
      exact div_mul_cancel₀ _ (ne_of_gt hsqrt2_pos)
    have hsc_ne : Real.sin x * Real.cos x ≠ 0 := by
      intro h0
      have h1 : (Real.sin x + Real.cos x) ^ 2 = 1 := by
        nlinarith [Real.sin_sq_add_cos_sq x, h0]
      rw [hsum] at h1
      nlinarith [hsqrt2_sq, hsqrt2_gt1]
    have hsin_ne : Real.sin x ≠ 0 := left_ne_zero_of_mul hsc_ne
    have hcos_ne : Real.cos x ≠ 0 := right_ne_zero_of_mul hsc_ne
    rw [hf x, halg x hsin_ne hcos_ne, hsum]
    have hval : (1 - Real.sqrt 2) + 2 / (1 - Real.sqrt 2 - 1) = 1 - 2 * Real.sqrt 2 := by
      have hne : 1 - Real.sqrt 2 - 1 ≠ 0 := by linarith
      field_simp [hne]
      nlinarith [hsqrt2_sq]
    rw [hval, abs_of_neg (by linarith)]
    dsimp only [putnam_2003_a3_solution]
    ring
  · -- Lower bound: ∀ y ∈ Set.range f, 2 * √2 - 1 ≤ y
    rintro y ⟨x, rfl⟩
    dsimp only [putnam_2003_a3_solution]
    by_cases hsin : Real.sin x = 0
    · have hcos_sq : Real.cos x ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq x, hsin]
      have htan : Real.tan x = 0 := by rw [Real.tan_eq_sin_div_cos, hsin, zero_div]
      rw [hf x, hsin, htan]
      simp only [zero_add, add_zero, div_zero]
      rcases sq_eq_one_iff.mp hcos_sq with h1 | hm1
      · rw [h1]; norm_num; linarith
      · rw [hm1]; norm_num; linarith
    · by_cases hcos : Real.cos x = 0
      · have hsin_sq : Real.sin x ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq x, hcos]
        have htan : Real.tan x = 0 := by rw [Real.tan_eq_sin_div_cos, hcos, div_zero]
        rw [hf x, hcos, htan]
        simp only [add_zero, div_zero]
        rcases sq_eq_one_iff.mp hsin_sq with h1 | hm1
        · rw [h1]; norm_num; linarith
        · rw [hm1]; norm_num; linarith
      · rw [hf x, halg x hsin hcos]
        set s := Real.sin x + Real.cos x
        have hs1 : s ≠ 1 := by
          intro h1
          have : Real.sin x * Real.cos x = 0 := by
            have := Real.sin_sq_add_cos_sq x
            nlinarith [h1]
          exact mul_ne_zero hsin hcos this
        rcases lt_or_gt_of_ne hs1 with hlt | hgt
        · have hu_pos : 0 < 1 - s := by linarith
          have ham : 2 * Real.sqrt 2 ≤ (1 - s) + 2 / (1 - s) := by
            have hmul : 2 * Real.sqrt 2 * (1 - s) ≤ (1 - s) ^ 2 + 2 := by
              nlinarith [sq_nonneg ((1 - s) - Real.sqrt 2), hsqrt2_sq]
            have : (1 - s) + 2 / (1 - s) = ((1 - s) ^ 2 + 2) / (1 - s) := by
              field_simp [ne_of_gt hu_pos]
            rw [this, le_div_iff₀ hu_pos]
            linarith
          have hneg : -(s + 2 / (s - 1)) = (1 - s) + 2 / (1 - s) - 1 := by
            have hne1 : s - 1 ≠ 0 := by linarith
            have hne2 : 1 - s ≠ 0 := by linarith
            field_simp [hne1, hne2]
            ring
          have hle : 2 * Real.sqrt 2 - 1 ≤ -(s + 2 / (s - 1)) := by linarith
          exact le_trans hle (neg_le_abs _)
        · have hu_pos : 0 < s - 1 := by linarith
          have ham : 2 * Real.sqrt 2 ≤ (s - 1) + 2 / (s - 1) := by
            have hmul : 2 * Real.sqrt 2 * (s - 1) ≤ (s - 1) ^ 2 + 2 := by
              nlinarith [sq_nonneg ((s - 1) - Real.sqrt 2), hsqrt2_sq]
            have : (s - 1) + 2 / (s - 1) = ((s - 1) ^ 2 + 2) / (s - 1) := by
              field_simp [ne_of_gt hu_pos]
            rw [this, le_div_iff₀ hu_pos]
            linarith
          have hpos : s + 2 / (s - 1) = (s - 1) + 2 / (s - 1) + 1 := by ring
          have hle : 2 * Real.sqrt 2 - 1 ≤ s + 2 / (s - 1) := by linarith
          exact le_trans hle (le_abs_self _)
