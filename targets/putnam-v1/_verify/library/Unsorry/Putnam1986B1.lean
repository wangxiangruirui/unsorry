import Mathlib

open  Real Equiv
noncomputable abbrev putnam_1986_b1_solution : ℝ := 2 / 5

theorem putnam_1986_b1 (b h : ℝ)
(hbh : b > 0 ∧ h > 0 ∧ b ^ 2 + h ^ 2 = 2 ^ 2)
(areaeq : b * h = 0.5 * b * (1 - h / 2))
: h = putnam_1986_b1_solution := by
  have hb : b > 0 := hbh.1
  have hhalf : (0.5 : ℝ) = 1 / 2 := by norm_num
  rw [hhalf] at areaeq
  have hmul : b * (h - 2 / 5) = 0 := by linarith
  have hzero : h - 2 / 5 = 0 := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hb)
  exact sub_eq_zero.mp hzero
