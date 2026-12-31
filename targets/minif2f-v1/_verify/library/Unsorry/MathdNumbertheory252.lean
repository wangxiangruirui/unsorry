import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_252 : 7! % 23 = 3 := by
  rw [show 7! = 7 * 6! from Nat.factorial_succ 6,
      show 6! = 6 * 5! from Nat.factorial_succ 5,
      show 5! = 5 * 4! from Nat.factorial_succ 4,
      show 4! = 4 * 3! from Nat.factorial_succ 3,
      show 3! = 3 * 2! from Nat.factorial_succ 2,
      show 2! = 2 * 1! from Nat.factorial_succ 1,
      Nat.factorial_one]
