import Mathlib

open Polynomial
abbrev putnam_1975_a1_solution : ((ℤ × ℤ) → ℤ) × ((ℤ × ℤ) → ℤ) := (fun (a, b) => a + b + 1, fun (a, b) => a - b)

theorem putnam_1975_a1 (nab nxy : (ℤ × ℤ × ℤ) → Prop)
(hnab : nab = fun (n, a, b) => n = (a^2 + (a : ℚ))/2 + (b^2 + (b : ℚ))/2)
(hnxy : nxy = fun (n, x, y) => 4*n + 1 = x^2 + y^2)
: (∀ n a b : ℤ, nab (n, a, b) → nxy (n, putnam_1975_a1_solution.1 (a, b), putnam_1975_a1_solution.2 (a, b))) ∧
∀ n : ℤ, (∃ x y : ℤ, nxy (n, x, y)) → ∃ a b : ℤ, nab (n, a, b) := by
  subst hnab hnxy
  constructor
  · intro n a b h
    dsimp [putnam_1975_a1_solution] at h ⊢
    have hq : (4 * (n : ℚ) + 1) = ((a : ℚ) + (b : ℚ) + 1) ^ 2 + ((a : ℚ) - (b : ℚ)) ^ 2 := by
      rw [h]
      ring
    exact_mod_cast hq
  · intro n ⟨x, y, h⟩
    dsimp at h ⊢
    rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      rcases Int.even_or_odd y with ⟨l, hl⟩ | ⟨l, hl⟩
    · exfalso
      have : 4 * n + 1 = 4 * (k ^ 2 + l ^ 2) := by
        rw [hk, hl] at h
        linarith
      omega
    · refine ⟨l + k, l - k, ?_⟩
      have h1 : 4 * n + 1 = 4 * (l ^ 2 + l + k ^ 2) + 1 := by
        rw [hk, hl] at h
        linarith
      have hn : n = l ^ 2 + l + k ^ 2 := by omega
      push_cast [hn]
      ring
    · refine ⟨k + l, k - l, ?_⟩
      have h1 : 4 * n + 1 = 4 * (k ^ 2 + k + l ^ 2) + 1 := by
        rw [hk, hl] at h
        linarith
      have hn : n = k ^ 2 + k + l ^ 2 := by omega
      push_cast [hn]
      ring
    · exfalso
      have : 4 * n + 1 = 4 * (k ^ 2 + k + l ^ 2 + l) + 2 := by
        rw [hk, hl] at h
        linarith
      omega
