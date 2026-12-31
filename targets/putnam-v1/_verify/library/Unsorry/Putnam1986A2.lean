import Mathlib

abbrev putnam_1986_a2_solution : ℕ := 3

private lemma floor_pow_mod_ten (m : ℕ) (hm : 3 ^ 200 < m) (hm10 : m % 10 = 0) :
    Nat.floor ((((m ^ 2) ^ 100 : ℕ) : ℝ) / ((m : ℝ) + 3)) % 10 = 3 := by
  have hpow2 : ((3 : ℕ) ^ 2) ^ 100 = 3 ^ 200 := by rw [← pow_mul]
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm
  have hm_le : m ≤ (m ^ 2) ^ 100 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 2 := Nat.pow_le_pow_right hm_pos (by norm_num)
      _ = (m ^ 2) ^ 1 := (pow_one _).symm
      _ ≤ (m ^ 2) ^ 100 := Nat.pow_le_pow_right (Nat.pow_pos hm_pos) (by norm_num)
  have h3_le : 3 ^ 200 ≤ (m ^ 2) ^ 100 := le_trans hm.le hm_le
  have h3_lt_m3 : 3 ^ 200 < m + 3 := Nat.lt_add_right 3 hm
  have hdvd1 : m + 3 ∣ m ^ 2 - 3 ^ 2 := by
    rw [Nat.sq_sub_sq]
    exact dvd_mul_right _ _
  have hdvd2 : m ^ 2 - 3 ^ 2 ∣ (m ^ 2) ^ 100 - 3 ^ 200 := by
    rw [← hpow2]
    exact Nat.sub_dvd_pow_sub_pow (m ^ 2) (3 ^ 2) 100
  obtain ⟨Q, hQ⟩ : m + 3 ∣ (m ^ 2) ^ 100 - 3 ^ 200 := dvd_trans hdvd1 hdvd2
  have hEq : (m ^ 2) ^ 100 = (m + 3) * Q + 3 ^ 200 := by
    rw [← hQ, Nat.sub_add_cancel h3_le]
  have hfloor : Nat.floor ((((m ^ 2) ^ 100 : ℕ) : ℝ) / ((m : ℝ) + 3)) = Q := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hden : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have hEqR : (((m ^ 2) ^ 100 : ℕ) : ℝ) = ((m : ℝ) + 3) * (Q : ℝ) + (3 : ℝ) ^ 200 := by
      exact_mod_cast hEq
    have h3ltR : (3 : ℝ) ^ 200 < (m : ℝ) + 3 := by
      exact_mod_cast h3_lt_m3
    have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ 200 := by positivity
    constructor
    · rw [le_div_iff₀ hden, hEqR, mul_comm (Q : ℝ)]
      exact le_add_of_nonneg_right h3nn
    · rw [div_lt_iff₀ hden, hEqR, add_mul (Q : ℝ) 1, one_mul, mul_comm (Q : ℝ)]
      linarith
  rw [hfloor]
  have hmod1 : ((m ^ 2) ^ 100) % 10 = 0 := by
    rw [Nat.pow_mod (m ^ 2), Nat.pow_mod m, hm10]
  have hmod3 : (3 ^ 200) % 10 = 1 := by
    rw [show (3 : ℕ) ^ 200 = (3 ^ 4) ^ 50 by rw [← pow_mul], Nat.pow_mod,
      show 3 ^ 4 % 10 = 1 by decide, one_pow]
    decide
  have hmodEq : ((m ^ 2) ^ 100) % 10 = ((m + 3) * Q + 3 ^ 200) % 10 :=
    congrArg (· % 10) hEq
  rw [hmod1, Nat.add_mod, Nat.mul_mod, Nat.add_mod m 3, hm10, hmod3] at hmodEq
  rw [show (0 + 3 % 10) % 10 = 3 by decide] at hmodEq
  omega

theorem putnam_1986_a2 : (Nat.floor ((10 ^ 20000 : ℝ) / (10 ^ 100 + 3)) % 10 = putnam_1986_a2_solution) := by
  have h10_20000 : ((((10 ^ 100 : ℕ) ^ 2) ^ 100 : ℕ) : ℝ) = (10 ^ 20000 : ℝ) := by
    calc ((((10 ^ 100 : ℕ) ^ 2) ^ 100 : ℕ) : ℝ)
        = (((10 : ℝ) ^ 100) ^ 2) ^ 100 := by
          rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      _ = (10 : ℝ) ^ (100 * 2 * 100) := by rw [← pow_mul, ← pow_mul]
      _ = (10 : ℝ) ^ 20000 := congrArg ((10 : ℝ) ^ ·) (by norm_num)
  have hden_eq : (((10 ^ 100 : ℕ) : ℝ) + 3) = (10 ^ 100 + 3 : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hm : 3 ^ 200 < 10 ^ 100 := by
    calc (3 : ℕ) ^ 200 = (3 ^ 2) ^ 100 := by rw [← pow_mul]
      _ = 9 ^ 100 := rfl
      _ < 10 ^ 100 := Nat.pow_lt_pow_left (by decide) (by decide)
  have hm10 : (10 ^ 100) % 10 = 0 := by
    rw [Nat.pow_mod, Nat.mod_self, zero_pow (by decide), Nat.zero_mod]
  have hres := floor_pow_mod_ten (10 ^ 100) hm hm10
  rw [h10_20000, hden_eq] at hres
  exact hres
