import Mathlib

open BigOperators Real Nat Topology Rat

theorem numbertheory_aneqprodakp4_anmsqrtanp1eq2 (a : ℕ → ℝ) (h₀ : a 0 = 1)
  (h₁ : ∀ n, a (n + 1) = (∏ k ∈ Finset.range (n + 1), a k) + 4) :
  ∀ n ≥ 1, a n - Real.sqrt (a (n + 1)) = 2 := by
  have hrec : ∀ m, a (m + 1 + 1) = (a (m + 1) - 2) ^ 2 := by
    intro m
    have hm1 := h₁ m
    have hm2 := h₁ (m + 1)
    rw [Finset.prod_range_succ] at hm2
    linear_combination hm2 - a (m + 1) * hm1
  have hge : ∀ m, 4 ≤ a (m + 1) := by
    intro m
    induction m with
    | zero =>
      have h01 := h₁ 0
      rw [Finset.prod_range_succ, Finset.prod_range_zero, _root_.one_mul, h₀] at h01
      linarith
    | succ m ih =>
      rw [hrec m]
      nlinarith
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    rw [hrec m, Real.sqrt_sq (by linarith [hge m])]
    ring
