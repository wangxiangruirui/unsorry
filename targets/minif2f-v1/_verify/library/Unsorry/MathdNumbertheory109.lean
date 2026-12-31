import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_109 (v : ℕ → ℕ) (h₀ : ∀ n, v n = 2 * n - 1) :
  (∑ k ∈ Finset.Icc 1 100, v k) % 7 = 4 := by
  simp only [h₀]
  have hgen : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (2 * k - 1)) = n ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      rw [hsub]
      ring
  rw [hgen 100]
  norm_num
