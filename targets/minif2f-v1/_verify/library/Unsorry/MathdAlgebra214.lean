import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_214 (a : ℝ) (f : ℝ → ℝ) (h₀ : ∀ x, f x = a * (x - 2) ^ 2 + 3) (h₁ : f 4 = 4) :
  f 6 = 7 := by
  have hf4 : f 4 = 4 * a + 3 := by
    rw [h₀ 4]
    ring
  have hf6 : f 6 = 16 * a + 3 := by
    rw [h₀ 6]
    ring
  linarith
