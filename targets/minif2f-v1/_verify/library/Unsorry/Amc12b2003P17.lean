import Mathlib

open BigOperators Real Nat Topology Rat

theorem amc12b_2003_p17 (x y : ℝ) (h₀ : 0 < x ∧ 0 < y) (h₁ : Real.log (x * y ^ 3) = 1)
  (h₂ : Real.log (x ^ 2 * y) = 1) : Real.log (x * y) = 3 / 5 := by
  have hx : x ≠ 0 := _root_.ne_of_gt h₀.1
  have hy : y ≠ 0 := _root_.ne_of_gt h₀.2
  have hly3 : Real.log (y ^ 3) = 3 * Real.log y := by
    have hy3 : y ^ 3 = y * (y * y) := by ring
    rw [hy3, Real.log_mul hy (_root_.mul_ne_zero hy hy), Real.log_mul hy hy]
    ring
  have hlx2 : Real.log (x ^ 2) = 2 * Real.log x := by
    have hx2 : x ^ 2 = x * x := by ring
    rw [hx2, Real.log_mul hx hx]
    ring
  have heq1 : Real.log x + 3 * Real.log y = 1 := by
    rw [Real.log_mul hx (_root_.pow_ne_zero 3 hy), hly3] at h₁
    exact h₁
  have heq2 : 2 * Real.log x + Real.log y = 1 := by
    rw [Real.log_mul (_root_.pow_ne_zero 2 hx) hy, hlx2] at h₂
    exact h₂
  rw [Real.log_mul hx hy]
  linarith
