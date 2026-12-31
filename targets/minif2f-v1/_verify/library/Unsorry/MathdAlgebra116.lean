import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_116 (k x : ℝ) (h₀ : x = (13 - Real.sqrt 131) / 4)
    (h₁ : 2 * x ^ 2 - 13 * x + k = 0) : k = 19 / 4 := by
  have hsq : Real.sqrt 131 ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  have h2 : (4 * x - 13) ^ 2 = 131 := by
    have hx : 4 * x - 13 = -Real.sqrt 131 := by linarith
    rw [hx, neg_sq, hsq]
  have h3 : 8 * k = 38 := by
    linear_combination 8 * h₁ - h2
  linarith
