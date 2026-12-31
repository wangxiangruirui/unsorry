import Mathlib

abbrev putnam_1999_a1_solution : Prop := True

theorem putnam_1999_a1 : putnam_1999_a1_solution ↔ ∃ f g h : Polynomial ℝ, ∀ x : ℝ, |f.eval x| - |g.eval x| + h.eval x = if x < -1 then -1 else (if (x ≤ 0) then 3 * x + 2 else -2 * x + 2) := by
  refine ⟨fun _ => ?_, fun _ => trivial⟩
  refine ⟨Polynomial.C (3 / 2) * (Polynomial.X + 1), Polynomial.C (5 / 2) * Polynomial.X,
    Polynomial.C (-1) * Polynomial.X + Polynomial.C (1 / 2), fun x => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  split_ifs with h1 h2
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
    ring
