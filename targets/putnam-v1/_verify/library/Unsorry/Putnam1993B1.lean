import Mathlib

abbrev putnam_1993_b1_solution : ℕ := 3987

theorem putnam_1993_b1 :
    IsLeast
    {n : ℕ | 0 < n ∧
      ∀ m ∈ Set.Ioo (0 : ℤ) (1993), ∃ k : ℤ,
      (m / 1993 < (k : ℝ) / n) ∧ ((k : ℝ) / n < (m + 1) / 1994) }
    putnam_1993_b1_solution := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ m by linarith [hm.1])
    have hm2 : (m : ℝ) ≤ 1992 := by exact_mod_cast (show m ≤ 1992 by linarith [hm.2])
    refine ⟨2 * m + 1, ?_, ?_⟩
    · change (m : ℝ) / 1993 < ((2 * m + 1 : ℤ) : ℝ) / ((3987 : ℕ) : ℝ)
      push_cast
      linarith
    · change ((2 * m + 1 : ℤ) : ℝ) / ((3987 : ℕ) : ℝ) < ((m : ℝ) + 1) / 1994
      push_cast
      linarith
  · rintro n ⟨hn, h⟩
    obtain ⟨k, hk1, hk2⟩ := h 1992 (by norm_num)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 : (1992 : ℝ) * (n : ℝ) < 1993 * (k : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hn_pos] at hk1
      push_cast at hk1
      linarith
    have h2 : 1994 * (k : ℝ) < 1993 * (n : ℝ) := by
      rw [div_lt_div_iff₀ hn_pos (by norm_num)] at hk2
      push_cast at hk2
      linarith
    have h1z : 1992 * (n : ℤ) < 1993 * k := by exact_mod_cast h1
    have h2z : 1994 * k < 1993 * (n : ℤ) := by exact_mod_cast h2
    change 3987 ≤ n
    omega
