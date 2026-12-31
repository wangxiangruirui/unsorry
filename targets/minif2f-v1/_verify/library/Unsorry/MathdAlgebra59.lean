import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_59 (b : ℝ) (h₀ : (4 : ℝ) ^ b + 2 ^ 3 = 12) : b = 1 := by
  have h1 : (4 : ℝ) ^ b = 4 := by
    norm_num at h₀
    linarith
  have h2 : b * Real.log 4 = 1 * Real.log 4 := by
    rw [one_mul, ← Real.log_rpow (by norm_num : (0 : ℝ) < 4), h1]
  exact mul_right_cancel₀ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 4))) h2
