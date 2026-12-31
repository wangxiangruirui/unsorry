import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_198 : 5 ^ 2005 % 100 = 25 := by
  have h : ∀ n : ℕ, 5 ^ (n + 2) % 100 = 25 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      calc
        5 ^ (n + 1 + 2) % 100 = (5 ^ (n + 2) * 5) % 100 := by
          rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.pow_succ]
        _ = (5 ^ (n + 2) % 100 * (5 % 100)) % 100 := Nat.mul_mod _ _ _
        _ = (25 * (5 % 100)) % 100 := by rw [ih]
        _ = 25 := by norm_num
  exact (congrArg (fun k => 5 ^ k % 100) (by norm_num : (2005 : ℕ) = 2003 + 2)).trans (h 2003)
