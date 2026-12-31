import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_421 (a b c d : ℝ) (h₀ : b = a ^ 2 + 4 * a + 6)
  (h₁ : b = 1 / 2 * a ^ 2 + a + 6) (h₂ : d = c ^ 2 + 4 * c + 6) (h₃ : d = 1 / 2 * c ^ 2 + c + 6)
  (h₄ : a < c) : c - a = 6 := by
  have ha : a * (a + 6) = 0 := by
    have hsq : a ^ 2 + 6 * a = 0 := by linarith
    linarith [show a * (a + 6) = a ^ 2 + 6 * a by ring]
  have hc : c * (c + 6) = 0 := by
    have hsq : c ^ 2 + 6 * c = 0 := by linarith
    linarith [show c * (c + 6) = c ^ 2 + 6 * c by ring]
  rcases mul_eq_zero.mp ha with ha0 | ha6 <;>
  rcases mul_eq_zero.mp hc with hc0 | hc6 <;>
  linarith
