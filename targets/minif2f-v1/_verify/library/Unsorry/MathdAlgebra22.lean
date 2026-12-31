import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_22 : Real.logb (5 ^ 2) (5 ^ 4) = 2 := by
  rw [Real.logb]
  have h52 : (5 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hlog : Real.log ((5 : ℝ) ^ 2) ≠ 0 :=
    _root_.ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < (5 : ℝ) ^ 2))
  have h54 : (5 : ℝ) ^ 4 = (5 : ℝ) ^ 2 * (5 : ℝ) ^ 2 := by norm_num
  rw [h54, Real.log_mul h52 h52]
  apply _root_.mul_right_cancel₀ hlog
  rw [_root_.div_mul_cancel₀ _ hlog]
  ring
