import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_35 (S : Finset ℕ) (h₀ : ∀ n : ℕ, n ∈ S ↔ n ∣ Nat.sqrt 196) :
    (∑ k ∈ S, k) = 24 := by
  have hsqrt : Nat.sqrt 196 = 14 := by
    have h1 : Nat.sqrt 196 * Nat.sqrt 196 ≤ 196 := Nat.sqrt_le 196
    have h2 : 196 < (Nat.sqrt 196 + 1) * (Nat.sqrt 196 + 1) := Nat.lt_succ_sqrt 196
    have hle : Nat.sqrt 196 ≤ 14 := by nlinarith
    have hge : 14 ≤ Nat.sqrt 196 := by nlinarith
    omega
  have hS : S = {1, 2, 7, 14} := by
    ext n
    rw [h₀, hsqrt]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk⟩
      have hkpos : 1 ≤ k := by
        by_contra h
        have hk0 : k = 0 := by omega
        rw [hk0] at hk
        omega
      have hnpos : 1 ≤ n := by
        by_contra h
        have hn0 : n = 0 := by omega
        rw [hn0] at hk
        omega
      have hnle : n ≤ 14 := by nlinarith
      have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
          n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rintro (rfl | rfl | rfl | rfl) <;> decide
  rw [hS]
  decide
