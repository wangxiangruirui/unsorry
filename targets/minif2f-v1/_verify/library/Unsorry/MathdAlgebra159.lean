import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_159 (b : ℝ) (f : ℝ → ℝ)
  (h₀ : ∀ x, f x = 3 * x ^ 4 - 7 * x ^ 3 + 2 * x ^ 2 - b * x + 1) (h₁ : f 1 = 1) : b = -2 := by
  have hf1 : f 1 = -1 - b := by
    rw [h₀ 1]
    ring
  linarith
