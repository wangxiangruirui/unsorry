import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_224 (S : Finset ℕ)
  (h₀ : ∀ n : ℕ, n ∈ S ↔ Real.sqrt n < 7 / 2 ∧ 2 < Real.sqrt n) : S.card = 8 := by
  have hS : S = Finset.Icc 5 12 := by
    ext n
    rw [h₀, Finset.mem_Icc]
    have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hnn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    constructor
    · rintro ⟨h1, h2⟩
      have hgt : (4 : ℝ) < (n : ℝ) := by nlinarith
      have hlt : (n : ℝ) < (13 : ℝ) := by nlinarith
      have hgt' : 4 < n := by exact_mod_cast hgt
      have hlt' : n < 13 := by exact_mod_cast hlt
      omega
    · rintro ⟨h1, h2⟩
      have h1' : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      have h2' : (n : ℝ) ≤ (12 : ℝ) := by exact_mod_cast h2
      constructor <;> nlinarith
  calc S.card = (Finset.Icc 5 12).card := by rw [hS]
    _ = 12 + 1 - 5 := Nat.card_Icc 5 12
    _ = 8 := by norm_num
