import Mathlib

open BigOperators Real Nat Topology Rat

theorem amc12a_2013_p8 (x y : ℝ) (h₀ : x ≠ 0) (h₁ : y ≠ 0) (h₂ : x ≠ y)
  (h₃ : x + 2 / x = y + 2 / y) : x * y = 2 := by
  have h₄ : x ^ 2 * y + 2 * y = y ^ 2 * x + 2 * x := by
    have hx : 2 / x * x = 2 := _root_.div_mul_cancel₀ 2 h₀
    have hy : 2 / y * y = 2 := _root_.div_mul_cancel₀ 2 h₁
    calc
      x ^ 2 * y + 2 * y = x ^ 2 * y + (2 / x * x) * y := by rw [hx]
      _ = (x + 2 / x) * (x * y) := by ring
      _ = (y + 2 / y) * (x * y) := by rw [h₃]
      _ = y ^ 2 * x + (2 / y * y) * x := by ring
      _ = y ^ 2 * x + 2 * x := by rw [hy]
  have h₅ : (x - y) * (x * y - 2) = 0 := by
    calc
      (x - y) * (x * y - 2) = (x ^ 2 * y + 2 * y) - (y ^ 2 * x + 2 * x) := by ring
      _ = 0 := _root_.sub_eq_zero.mpr h₄
  exact _root_.sub_eq_zero.mp ((_root_.mul_eq_zero.mp h₅).resolve_left (_root_.sub_ne_zero.mpr h₂))
