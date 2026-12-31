import Mathlib

open BigOperators Real Nat Topology Rat

theorem amc12b_2004_p3 (x y : ℕ) (h₀ : 2 ^ x * 3 ^ y = 1296) : x + y = 8 := by
  have hx_le : x ≤ 4 := by
    by_contra h
    have hxk : x = 5 + (x - 5) := by omega
    have h32 : 32 * (2 ^ (x - 5) * 3 ^ y) = 1296 := by
      calc
        32 * (2 ^ (x - 5) * 3 ^ y) = (2 ^ 5 * 2 ^ (x - 5)) * 3 ^ y := by ring
        _ = 2 ^ (5 + (x - 5)) * 3 ^ y := by rw [← Nat.pow_add]
        _ = 2 ^ x * 3 ^ y := by rw [← hxk]
        _ = 1296 := h₀
    omega
  have hy_le : y ≤ 4 := by
    by_contra h
    have hyk : y = 5 + (y - 5) := by omega
    have h243 : 243 * (2 ^ x * 3 ^ (y - 5)) = 1296 := by
      calc
        243 * (2 ^ x * 3 ^ (y - 5)) = 2 ^ x * (3 ^ 5 * 3 ^ (y - 5)) := by ring
        _ = 2 ^ x * 3 ^ (5 + (y - 5)) := by rw [← Nat.pow_add]
        _ = 2 ^ x * 3 ^ y := by rw [← hyk]
        _ = 1296 := h₀
    omega
  have hx_pow : 2 ^ x ≤ 16 := by
    have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    rcases hx_cases with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hy_pow : 3 ^ y ≤ 81 := by
    have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    rcases hy_cases with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hx_eq : x = 4 := by
    by_contra h
    have hx3 : 2 ^ x ≤ 8 := by
      have hx_cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases hx_cases with rfl | rfl | rfl | rfl <;> norm_num
    have hmul : 2 ^ x * 3 ^ y ≤ 8 * 81 := Nat.mul_le_mul hx3 hy_pow
    omega
  have hy_eq : y = 4 := by
    by_contra h
    have hy3 : 3 ^ y ≤ 27 := by
      have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
      rcases hy_cases with rfl | rfl | rfl | rfl <;> norm_num
    have hmul : 2 ^ x * 3 ^ y ≤ 16 * 27 := Nat.mul_le_mul hx_pow hy3
    omega
  omega
