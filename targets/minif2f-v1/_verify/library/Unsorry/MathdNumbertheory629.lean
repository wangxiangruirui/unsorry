import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_629 : IsLeast { t : ℕ | 0 < t ∧ Nat.lcm 12 t ^ 3 = (12 * t) ^ 2 } 18 := by
  constructor
  · show 0 < 18 ∧ Nat.lcm 12 18 ^ 3 = (12 * 18) ^ 2
    decide
  · rintro t ⟨ht, heq⟩
    have hgl : Nat.gcd 12 t * Nat.lcm 12 t = 12 * t := Nat.gcd_mul_lcm 12 t
    have hLpos : 0 < Nat.lcm 12 t := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by decide) ht.ne')
    have hLg : Nat.lcm 12 t = Nat.gcd 12 t ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_right (_root_.pow_pos hLpos 2)
      calc Nat.lcm 12 t * Nat.lcm 12 t ^ 2 = Nat.lcm 12 t ^ 3 := by ring
        _ = (12 * t) ^ 2 := heq
        _ = (Nat.gcd 12 t * Nat.lcm 12 t) ^ 2 := by rw [← hgl]
        _ = Nat.gcd 12 t ^ 2 * Nat.lcm 12 t ^ 2 := by ring
    have hg3 : 12 * t = Nat.gcd 12 t ^ 3 := by
      calc 12 * t = Nat.gcd 12 t * Nat.lcm 12 t := hgl.symm
        _ = Nat.gcd 12 t * Nat.gcd 12 t ^ 2 := by rw [hLg]
        _ = Nat.gcd 12 t ^ 3 := by ring
    have hpow : ∀ g : ℕ, 12 * t = g ^ 3 → 18 ≤ t := by
      intro g hg
      by_cases hlt : g < 6
      · interval_cases g <;> omega
      · have h216 : 6 ^ 3 ≤ g ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
    exact hpow (Nat.gcd 12 t) hg3
