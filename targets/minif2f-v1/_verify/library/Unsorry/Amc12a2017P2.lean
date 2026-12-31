import Mathlib

open BigOperators Real Nat Topology Rat

theorem amc12a_2017_p2 (x y : ℝ) (h₀ : x ≠ 0) (h₁ : y ≠ 0) (h₂ : x + y = 4 * (x * y)) :
  1 / x + 1 / y = 4 := by
  have hxy : x * y ≠ 0 := _root_.mul_ne_zero h₀ h₁
  apply _root_.mul_right_cancel₀ hxy
  have hx : 1 / x * x = 1 := _root_.div_mul_cancel₀ 1 h₀
  have hy : 1 / y * y = 1 := _root_.div_mul_cancel₀ 1 h₁
  calc
    (1 / x + 1 / y) * (x * y) = (1 / x * x) * y + (1 / y * y) * x := by ring
    _ = 1 * y + 1 * x := by rw [hx, hy]
    _ = x + y := by ring
    _ = 4 * (x * y) := h₂
