import Mathlib

open Nat Topology Filter

theorem putnam_2004_b2 (m n : ℕ)
(mnpos : m > 0 ∧ n > 0)
: ((m + n)! / ((m + n) ^ (m + n) : ℚ)) < (((m)! / (m ^ m : ℚ)) * ((n)! / (n ^ n : ℚ))) := by
  have hm : 0 < m := mnpos.1
  have hn : 0 < n := mnpos.2
  have hbin : (m + n) ^ (m + n) =
      ∑ k ∈ Finset.range (m + n + 1), m ^ k * n ^ (m + n - k) * (m + n).choose k :=
    add_pow m n (m + n)
  have hsub : ({0, m} : Finset ℕ) ⊆ Finset.range (m + n + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    rcases hk with rfl | rfl <;> omega
  have hsum_le :
      (m ^ 0 * n ^ (m + n - 0) * (m + n).choose 0) +
      (m ^ m * n ^ (m + n - m) * (m + n).choose m) ≤ (m + n) ^ (m + n) := by
    rw [hbin]
    have hle := Finset.sum_le_sum_of_subset (f := fun k => m ^ k * n ^ (m + n - k) * (m + n).choose k) hsub
    rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ m)] at hle
    exact hle
  have hterm0 : 0 < m ^ 0 * n ^ (m + n - 0) * (m + n).choose 0 := by
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, mul_one]
    exact pow_pos hn (m + n)
  have hlt_nat : m ^ m * n ^ n * (m + n).choose m < (m + n) ^ (m + n) := by
    have hsub_eq : m + n - m = n := by omega
    rw [hsub_eq] at hsum_le
    omega
  have hfac_eq : (m + n).choose m * m ! * n ! = (m + n)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
    rwa [show m + n - m = n by omega] at h
  have hlt_fac : m ^ m * n ^ n * (m + n)! < m ! * n ! * (m + n) ^ (m + n) := by
    have hpos_fac : 0 < m ! * n ! := Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos n)
    calc m ^ m * n ^ n * (m + n)!
        = (m ^ m * n ^ n * (m + n).choose m) * (m ! * n !) := by rw [← hfac_eq]; ring
      _ < (m + n) ^ (m + n) * (m ! * n !) := Nat.mul_lt_mul_of_pos_right hlt_nat hpos_fac
      _ = m ! * n ! * (m + n) ^ (m + n) := mul_comm _ _
  have hlt_q :
      ((m : ℚ) ^ m * (n : ℚ) ^ n) * ((m + n)! : ℚ) <
      ((m ! : ℚ) * (n ! : ℚ)) * (((m + n : ℕ) : ℚ) ^ (m + n)) := by
    exact_mod_cast hlt_fac
  have hd1 : (0 : ℚ) < ((m : ℚ) + (n : ℚ)) ^ (m + n) := by positivity
  have hd2 : (0 : ℚ) < (m : ℚ) ^ m := by positivity
  have hd3 : (0 : ℚ) < (n : ℚ) ^ n := by positivity
  have hpos : (0 : ℚ) < ((m : ℚ) + (n : ℚ)) ^ (m + n) * ((m : ℚ) ^ m * (n : ℚ) ^ n) :=
    mul_pos hd1 (mul_pos hd2 hd3)
  push_cast at hlt_q ⊢
  refine lt_of_mul_lt_mul_right ?_ hpos.le
  have hL : ((m + n)! : ℚ) / ((m : ℚ) + (n : ℚ)) ^ (m + n) *
      (((m : ℚ) + (n : ℚ)) ^ (m + n) * ((m : ℚ) ^ m * (n : ℚ) ^ n)) =
      ((m : ℚ) ^ m * (n : ℚ) ^ n) * ((m + n)! : ℚ) := by
    field_simp
  have hR : ((m ! : ℚ) / (m : ℚ) ^ m * ((n ! : ℚ) / (n : ℚ) ^ n)) *
      (((m : ℚ) + (n : ℚ)) ^ (m + n) * ((m : ℚ) ^ m * (n : ℚ) ^ n)) =
      ((m ! : ℚ) * (n ! : ℚ)) * ((m : ℚ) + (n : ℚ)) ^ (m + n) := by
    field_simp
  rw [hL, hR]
  exact hlt_q
