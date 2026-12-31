import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_509 :
  Real.sqrt ((5 / Real.sqrt 80 + Real.sqrt 845 / 9 + Real.sqrt 45) / Real.sqrt 5) = 13 / 6 := by
  have h5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h80 : Real.sqrt 80 = 4 * Real.sqrt 5 := by
    rw [show (80 : ℝ) = 4 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h845 : Real.sqrt 845 = 13 * Real.sqrt 5 := by
    rw [show (845 : ℝ) = 13 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h45 : Real.sqrt 45 = 3 * Real.sqrt 5 := by
    rw [show (45 : ℝ) = 3 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hterm : 5 / (4 * Real.sqrt 5) = Real.sqrt 5 / 4 := by
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) h5_ne) (by norm_num)]
    calc (5 : ℝ) * 4 = (Real.sqrt 5 * Real.sqrt 5) * 4 := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = Real.sqrt 5 * (4 * Real.sqrt 5) := by ring
  rw [h80, h845, h45, hterm]
  have hinner : (Real.sqrt 5 / 4 + 13 * Real.sqrt 5 / 9 + 3 * Real.sqrt 5) / Real.sqrt 5 =
      (13 / 6) ^ 2 := by
    rw [show Real.sqrt 5 / 4 + 13 * Real.sqrt 5 / 9 + 3 * Real.sqrt 5 =
        (13 / 6) ^ 2 * Real.sqrt 5 by ring]
    exact mul_div_cancel_right₀ ((13 / 6 : ℝ) ^ 2) h5_ne
  rw [hinner, Real.sqrt_sq (by norm_num)]
