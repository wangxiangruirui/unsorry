import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_236 : 1999 ^ 2000 % 5 = 1 := by
  have h : ∀ n : ℕ, 1999 ^ (2 * n) % 5 = 1 := by
    intro n
    rw [Nat.pow_mul, Nat.pow_mod]
    have h1 : 1999 ^ 2 % 5 = 1 := by norm_num
    rw [h1, Nat.one_pow]
  exact (congrArg (fun k => 1999 ^ k % 5) (by norm_num : (2000 : ℕ) = 2 * 1000)).trans (h 1000)
