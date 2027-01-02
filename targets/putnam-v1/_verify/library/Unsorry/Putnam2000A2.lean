import Mathlib

open Topology Filter

theorem putnam_2000_a2 :
  ∀ n : ℕ,
    ∃ N : ℤ,
      ∃ i : Fin 6 → ℕ,
        N > n ∧
        N = (i 0)^2 + (i 1)^2 ∧
        N + 1 = (i 2)^2 + (i 3)^2 ∧
        N + 2 = (i 4)^2 + (i 5)^2 := by
  intro n
  let k : ℕ := n + 1
  refine ⟨((4 * k ^ 4 + 4 * k ^ 2 : ℕ) : ℤ),
    ![2 * k ^ 2, 2 * k, 2 * k ^ 2 + 1, 0, 2 * k ^ 2 + 1, 1], ?_, ?_, ?_, ?_⟩
  · have hnk : n < k := Nat.lt_succ_self n
    have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
    have hgt : n < 4 * k ^ 4 + 4 * k ^ 2 := by omega
    exact_mod_cast hgt
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  · simp only [Matrix.cons_val]
    push_cast
    ring
  · simp only [Matrix.cons_val]
    push_cast
    ring
