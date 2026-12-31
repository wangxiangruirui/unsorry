import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_69 (rows seats : ℕ) (h₀ : rows * seats = 450)
  (h₁ : (rows + 5) * (seats - 3) = 450) : rows = 25 := by
  have hs : 3 ≤ seats := by
    by_contra h
    have hsub : seats - 3 = 0 := by omega
    rw [hsub, mul_zero] at h₁
    omega
  zify at h₀
  zify [hs] at h₁
  have h2 : 3 * (((rows : ℤ) - 25) * ((rows : ℤ) + 30)) = 0 := by
    linear_combination 5 * h₀ - (rows : ℤ) * h₁ + (rows : ℤ) * h₀
  rcases mul_eq_zero.mp h2 with h | h
  · norm_num at h
  · rcases mul_eq_zero.mp h with h | h <;> omega
