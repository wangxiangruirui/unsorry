import Mathlib

open Set Function Metric
abbrev putnam_1998_b1_solution : ℝ := 6

theorem putnam_1998_b1 : sInf {((x + 1/x)^6 - (x^6 + 1/x^6) - 2)/((x + 1/x)^3 + (x^3 + 1/x^3)) | x > (0 : ℝ)} = putnam_1998_b1_solution := by
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨1, by norm_num, by norm_num⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hden_pos : 0 < (x + 1 / x) ^ 3 + (x ^ 3 + 1 / x ^ 3) := by positivity
    have hxy : x * (1 / x) = 1 := by
      rw [mul_comm]
      exact div_mul_cancel₀ 1 hx_ne
    have hnum : (x + 1 / x) ^ 6 - (x ^ 6 + 1 / x ^ 6) - 2 =
        3 * (x + 1 / x) * ((x + 1 / x) ^ 3 + (x ^ 3 + 1 / x ^ 3)) := by
      have h3 : (1 / x) ^ 3 = 1 / x ^ 3 := by rw [div_pow, one_pow]
      have h6 : (1 / x) ^ 6 = 1 / x ^ 6 := by rw [div_pow, one_pow]
      rw [← h3, ← h6]
      set y := 1 / x
      have hsq : x ^ 6 + y ^ 6 + 2 = (x ^ 3 + y ^ 3) ^ 2 := by
        calc
          x ^ 6 + y ^ 6 + 2 = x ^ 6 + y ^ 6 + 2 * (x * y) ^ 3 := by rw [hxy]; ring
          _ = (x ^ 3 + y ^ 3) ^ 2 := by ring
      have hcube : (x + y) ^ 3 - (x ^ 3 + y ^ 3) = 3 * (x + y) := by
        calc
          (x + y) ^ 3 - (x ^ 3 + y ^ 3) = 3 * (x * y) * (x + y) := by ring
          _ = 3 * 1 * (x + y) := by rw [hxy]
          _ = 3 * (x + y) := by ring
      calc
        (x + y) ^ 6 - (x ^ 6 + y ^ 6) - 2
            = ((x + y) ^ 3) ^ 2 - (x ^ 6 + y ^ 6 + 2) := by ring
        _ = ((x + y) ^ 3) ^ 2 - (x ^ 3 + y ^ 3) ^ 2 := by rw [hsq]
        _ = ((x + y) ^ 3 - (x ^ 3 + y ^ 3)) * ((x + y) ^ 3 + (x ^ 3 + y ^ 3)) := by ring
        _ = 3 * (x + y) * ((x + y) ^ 3 + (x ^ 3 + y ^ 3)) := by rw [hcube]
    rw [hnum, mul_div_cancel_right₀ _ (ne_of_gt hden_pos)]
    have hmul : putnam_1998_b1_solution * x ≤ 3 * (x + 1 / x) * x := by
      have h1 : 3 * (x + 1 / x) * x = 3 * x ^ 2 + 3 := by
        calc
          3 * (x + 1 / x) * x = 3 * x ^ 2 + 3 * (x * (1 / x)) := by ring
          _ = 3 * x ^ 2 + 3 * 1 := by rw [hxy]
          _ = 3 * x ^ 2 + 3 := by ring
      nlinarith [sq_nonneg (x - 1)]
    exact le_of_mul_le_mul_right hmul hx
