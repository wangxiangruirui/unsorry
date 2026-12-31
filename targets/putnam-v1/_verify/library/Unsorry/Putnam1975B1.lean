import Mathlib

open Polynomial Real Complex
abbrev putnam_1975_b1_solution : ℤ := 7

theorem putnam_1975_b1 (H : Set (ℤ × ℤ))
(hH : H = {(x, y) : (ℤ × ℤ) | ∃ u v w : ℤ, (x, y) = (u*3 + v*4 + w*5, u*8 + v*(-1) + w*4)})
: (∃ b : ℤ, H = {(x, y) : (ℤ × ℤ) | ∃ u v : ℤ, (x, y) = (u, u*b + v*putnam_1975_b1_solution)}) ∧ putnam_1975_b1_solution > 0 := by
  subst hH
  refine ⟨⟨5, ?_⟩, by norm_num [putnam_1975_b1_solution]⟩
  ext ⟨x, y⟩
  simp only [Set.mem_setOf_eq, Prod.mk.injEq, putnam_1975_b1_solution]
  constructor
  · rintro ⟨u, v, w, rfl, rfl⟩
    exact ⟨u * 3 + v * 4 + w * 5, -u - 3 * v - 3 * w, rfl, by ring⟩
  · rintro ⟨u, v, rfl, rfl⟩
    exact ⟨2 * v, -x + v, x - 2 * v, by ring, by ring⟩
