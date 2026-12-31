import Mathlib

open BigOperators Real Nat Topology Rat

theorem amc12a_2015_p10 (x y : ℤ) (h₀ : 0 < y) (h₁ : y < x) (h₂ : x + y + x * y = 80) : x = 26 := by
  have hy_le : y ≤ 7 := by
    by_contra hy
    have h8 : 8 ≤ y := by omega
    have h9 : 9 ≤ x := by omega
    nlinarith
  have hy_cases : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by omega
  rcases hy_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
