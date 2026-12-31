import Mathlib

open Set Filter Topology
abbrev putnam_1988_b2_solution : Prop := True

theorem putnam_1988_b2 : (∀ x y : ℝ, (y ≥ 0 ∧ y * (y + 1) ≤ (x + 1) ^ 2) → (y * (y - 1) ≤ x ^ 2)) ↔ putnam_1988_b2_solution := by
  simp only [putnam_1988_b2_solution, iff_true]
  intro x y ⟨hy, hxy⟩
  by_cases hy1 : y ≤ 1
  · nlinarith
  · by_contra h
    have h1 : 2 * y < 2 * x + 1 := by nlinarith
    have h2 : 0 < 2 * y - 1 := by linarith
    nlinarith [mul_pos (sub_pos.mpr h1) h2, sq_nonneg (2 * x - 2 * y + 1)]
