import Mathlib

abbrev putnam_1986_a1_solution : ℝ := 18

theorem putnam_1986_a1 (S : Set ℝ) (f : ℝ → ℝ)
    (hS : S = {x : ℝ | x ^ 4 + 36 ≤ 13 * x ^ 2})
    (hf : f = fun x ↦ x ^ 3 - 3 * x) :
    IsGreatest
    {f x | x ∈ S}
    putnam_1986_a1_solution := by
  subst hS hf
  refine ⟨⟨3, by norm_num, by norm_num⟩, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have hx9 : x ^ 2 ≤ 9 := by
    rcases le_or_gt (x ^ 2) 9 with h | h
    · exact h
    · have hmul : 0 < (x ^ 2 - 4) * (x ^ 2 - 9) := mul_pos (by linarith) (by linarith)
      nlinarith [Set.mem_setOf_eq.mp hx]
  have hx3 : x ≤ 3 := by nlinarith
  have hdiff : (18 : ℝ) - (x ^ 3 - 3 * x) = (3 - x) * ((x + 3 / 2) ^ 2 + 15 / 4) := by ring
  have hnonneg : 0 ≤ (3 - x) * ((x + 3 / 2) ^ 2 + 15 / 4) :=
    mul_nonneg (by linarith) (by positivity)
  change x ^ 3 - 3 * x ≤ 18
  linarith
