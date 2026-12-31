import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_547 (x y : ℝ) (h₀ : x = 5) (h₁ : y = 2) : Real.sqrt (x ^ 3 - 2 ^ y) = 11 := by
  rw [h₀, h₁, Real.rpow_two]
  have h121 : (5 : ℝ) ^ 3 - (2 : ℝ) ^ 2 = 11 ^ 2 := by norm_num
  rw [h121]
  exact Real.sqrt_sq (by norm_num)
