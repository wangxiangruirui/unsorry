import Mathlib

open Set Function Metric

theorem putnam_1998_b6 : ∀ a b c : ℤ, ∃ n : ℤ, n > 0 ∧ ¬(∃ k : ℤ, k = Real.sqrt (n^3 + a * n^2 + b * n + c)) := by
  intro a b c
  let P : ℤ → ℤ := fun n => n ^ 3 + a * n ^ 2 + b * n + c
  have hP_pos : ∀ n : ℤ, |a| + |b| + |c| + 2 ≤ n → 0 < P n := by
    intro n hn
    have h1 : 1 ≤ n := by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
    have ha : -|a| * n ^ 2 ≤ a * n ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_abs_le a) (sq_nonneg n)
    have hb : -|b| * n ^ 2 ≤ b * n := by
      have hnb : -|b| * n ≤ b * n :=
        mul_le_mul_of_nonneg_right (neg_abs_le b) (by linarith)
      have hbn : |b| * n ≤ |b| * n ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg b)
      linarith
    have hc : -|c| * n ^ 2 ≤ c := by
      have hnc : -|c| ≤ c := neg_abs_le c
      have hcn : |c| ≤ |c| * n ^ 2 := by nlinarith [abs_nonneg c, show 1 ≤ n ^ 2 by nlinarith]
      linarith
    change 0 < n ^ 3 + a * n ^ 2 + b * n + c
    nlinarith [sq_nonneg n]
  let m : ℤ := |a| + |b| + |c| + 2
  let x : ℤ := if b % 2 = 0 then 4 * m + 1 else 4 * m
  have hx_ge : |a| + |b| + |c| + 2 ≤ x := by
    dsimp only [x, m]
    split_ifs <;> linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have hx_pos : 0 < x := by linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have hdiff : (P (x + 2) - P x) % 4 = 2 := by
    have hpoly : P (x + 2) - P x = 6 * x ^ 2 + 12 * x + 8 + 4 * a * x + 4 * a + 2 * b := by
      dsimp only [P]
      ring
    rw [hpoly]
    dsimp only [x]
    split_ifs with hb
    · have hb0 : 2 * (b / 2) = b := by omega
      have hfac : 6 * (4 * m + 1) ^ 2 + 12 * (4 * m + 1) + 8 + 4 * a * (4 * m + 1) + 4 * a + 2 * b =
          2 + 4 * (24 * m ^ 2 + 24 * m + 6 + 4 * a * m + 2 * a + b / 2) := by
        linear_combination -2 * hb0
      rw [hfac, Int.add_mul_emod_self_left]
      norm_num
    · have hb1 : 2 * (b / 2) + 1 = b := by omega
      have hfac : 6 * (4 * m) ^ 2 + 12 * (4 * m) + 8 + 4 * a * (4 * m) + 4 * a + 2 * b =
          2 + 4 * (24 * m ^ 2 + 12 * m + 2 + 4 * a * m + a + b / 2) := by
        linear_combination -2 * hb1
      rw [hfac, Int.add_mul_emod_self_left]
      norm_num
  have hsq_mod : ∀ k : ℤ, k ^ 2 % 4 = 0 ∨ k ^ 2 % 4 = 1 := by
    intro k
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · left
      have hk : k = 2 * (k / 2) := by omega
      rw [hk, show (2 * (k / 2)) ^ 2 = 4 * (k / 2) ^ 2 by ring, Int.mul_emod_right]
    · right
      have hk : k = 2 * (k / 2) + 1 := by omega
      rw [hk, show (2 * (k / 2) + 1) ^ 2 = 1 + 4 * ((k / 2) ^ 2 + k / 2) by ring,
        Int.add_mul_emod_self_left]
      norm_num
  have hsqrt_sq : ∀ n : ℤ, 0 < P n → ∀ k : ℤ,
      (k : ℝ) = Real.sqrt ((n : ℝ) ^ 3 + (a : ℝ) * (n : ℝ) ^ 2 + (b : ℝ) * (n : ℝ) + (c : ℝ)) →
      k ^ 2 = P n := by
    intro n hn k hk
    have hreal : (P n : ℝ) = (n : ℝ) ^ 3 + (a : ℝ) * (n : ℝ) ^ 2 + (b : ℝ) * (n : ℝ) + (c : ℝ) := by
      dsimp only [P]
      push_cast
      ring
    have hnonneg : (0 : ℝ) ≤ (P n : ℝ) := by exact_mod_cast le_of_lt hn
    have hsq : ((k : ℝ)) ^ 2 = (P n : ℝ) := by
      rw [hk, ← hreal, Real.sq_sqrt hnonneg]
    exact_mod_cast hsq
  by_cases h1 : ∃ k : ℤ,
      (k : ℝ) = Real.sqrt ((x : ℝ) ^ 3 + (a : ℝ) * (x : ℝ) ^ 2 + (b : ℝ) * (x : ℝ) + (c : ℝ))
  · refine ⟨x + 2, by linarith, ?_⟩
    rintro ⟨k2, hk2⟩
    obtain ⟨k1, hk1⟩ := h1
    have hsq1 : k1 ^ 2 = P x := hsqrt_sq x (hP_pos x hx_ge) k1 hk1
    have hsq2 : k2 ^ 2 = P (x + 2) := hsqrt_sq (x + 2) (hP_pos (x + 2) (by linarith)) k2 hk2
    rw [← hsq1, ← hsq2] at hdiff
    rcases hsq_mod k1 with hm1 | hm1 <;> rcases hsq_mod k2 with hm2 | hm2 <;> omega
  · exact ⟨x, hx_pos, h1⟩
