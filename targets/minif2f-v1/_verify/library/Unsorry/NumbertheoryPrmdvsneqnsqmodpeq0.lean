import Mathlib

open BigOperators Real Nat Topology Rat

theorem numbertheory_prmdvsneqnsqmodpeq0 (n : ℤ) (p : ℕ) (h₀ : Nat.Prime p) :
  ↑p ∣ n ↔ n ^ 2 % p = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero]
  constructor
  · intro h
    rw [_root_.sq]
    exact _root_.dvd_mul_of_dvd_left h n
  · intro h
    rw [_root_.sq] at h
    exact ((Nat.prime_iff_prime_int.mp h₀).dvd_or_dvd h).elim id id
