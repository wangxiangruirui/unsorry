import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_405 (S : Finset ℕ) (h₀ : ∀ x, x ∈ S ↔ 0 < x ∧ x ^ 2 + 4 * x + 4 < 20) :
  S.card = 2 := by
  have hS : S = {1, 2} := by
    ext x
    rw [h₀]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have hle : x ≤ 2 := by
        by_contra h
        have h3 : 3 ≤ x := by omega
        have hsq : 9 ≤ x ^ 2 := by
          calc 9 = 3 * 3 := rfl
            _ ≤ x * x := Nat.mul_le_mul h3 h3
            _ = x ^ 2 := (sq x).symm
        omega
      omega
    · rintro (rfl | rfl) <;> norm_num
  rw [hS]
  exact Finset.card_pair (by decide)
