import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_89 (b : ℝ) (h₀ : b ≠ 0) :
  (7 * b ^ 3) ^ 2 * (4 * b ^ 2) ^ (-(3 : ℤ)) = 49 / 64 := by
  rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
  have hb : (4 * b ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero (by norm_num) (pow_ne_zero 2 h₀))
  rw [← div_eq_mul_inv, div_eq_div_iff hb (by norm_num : (64 : ℝ) ≠ 0)]
  ring
