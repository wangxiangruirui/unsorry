import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_64 : IsLeast { x : ℕ | 30 * x ≡ 42 [MOD 47] } 39 := by
  constructor
  · show 30 * 39 % 47 = 42 % 47
    decide
  · intro x hx
    change 30 * x ≡ 42 [MOD 47] at hx
    have h1 : (11 * (30 * x)) % 47 = (11 * 42) % 47 := hx.mul_left 11
    rw [show 11 * (30 * x) = x + 47 * (7 * x) by ring, Nat.add_mul_mod_self_left] at h1
    omega
