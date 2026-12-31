import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_169 : Nat.gcd 20! 200000 = 40000 := by
  rw [show 20! = 20 * 19! from Nat.factorial_succ 19,
      show 19! = 19 * 18! from Nat.factorial_succ 18,
      show 18! = 18 * 17! from Nat.factorial_succ 17,
      show 17! = 17 * 16! from Nat.factorial_succ 16,
      show 16! = 16 * 15! from Nat.factorial_succ 15,
      show 15! = 15 * 14! from Nat.factorial_succ 14,
      show 14! = 14 * 13! from Nat.factorial_succ 13,
      show 13! = 13 * 12! from Nat.factorial_succ 12,
      show 12! = 12 * 11! from Nat.factorial_succ 11,
      show 11! = 11 * 10! from Nat.factorial_succ 10,
      show 10! = 10 * 9! from Nat.factorial_succ 9,
      show 9! = 9 * 8! from Nat.factorial_succ 8,
      show 8! = 8 * 7! from Nat.factorial_succ 7,
      show 7! = 7 * 6! from Nat.factorial_succ 6,
      show 6! = 6 * 5! from Nat.factorial_succ 5,
      show 5! = 5 * 4! from Nat.factorial_succ 4,
      show 4! = 4 * 3! from Nat.factorial_succ 3,
      show 3! = 3 * 2! from Nat.factorial_succ 2,
      show 2! = 2 * 1! from Nat.factorial_succ 1,
      Nat.factorial_one]
  norm_num
