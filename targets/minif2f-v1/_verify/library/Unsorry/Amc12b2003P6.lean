import Mathlib

open BigOperators Real Nat Topology Rat

theorem amc12b_2003_p6 (a r : ℝ) (u : ℕ → ℝ) (h₀ : ∀ k, u k = a * r ^ k) (h₁ : u 1 = 2)
  (h₂ : u 3 = 6) : u 0 = 2 / Real.sqrt 3 ∨ u 0 = -(2 / Real.sqrt 3) := by
  have hu0 : u 0 = a := by
    rw [h₀ 0]
    ring
  have hu1 : a * r = 2 := by
    calc
      a * r = a * r ^ 1 := by ring
      _ = u 1 := (h₀ 1).symm
      _ = 2 := h₁
  have hu3 : a * r ^ 3 = 6 := by
    rw [← h₀ 3, h₂]
  have hr2 : r ^ 2 = 3 := by
    have h : 2 * r ^ 2 = 6 := by
      calc
        2 * r ^ 2 = (a * r) * r ^ 2 := by rw [hu1]
        _ = a * r ^ 3 := by ring
        _ = 6 := hu3
    linarith
  have ha2 : 3 * a ^ 2 = 4 := by
    calc
      3 * a ^ 2 = r ^ 2 * a ^ 2 := by rw [hr2]
      _ = (a * r) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [hu1]
      _ = 4 := by norm_num
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := _root_.ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hprod : (a * Real.sqrt 3 - 2) * (a * Real.sqrt 3 + 2) = 0 := by
    calc
      (a * Real.sqrt 3 - 2) * (a * Real.sqrt 3 + 2) = Real.sqrt 3 ^ 2 * a ^ 2 - 4 := by ring
      _ = 3 * a ^ 2 - 4 := by rw [hsq3]
      _ = 4 - 4 := by rw [ha2]
      _ = 0 := by norm_num
  rcases _root_.mul_eq_zero.mp hprod with h | h
  · left
    rw [hu0]
    apply _root_.mul_right_cancel₀ hs
    rw [_root_.div_mul_cancel₀ 2 hs]
    linarith
  · right
    rw [hu0]
    apply _root_.mul_right_cancel₀ hs
    rw [_root_.neg_mul, _root_.div_mul_cancel₀ 2 hs]
    linarith
