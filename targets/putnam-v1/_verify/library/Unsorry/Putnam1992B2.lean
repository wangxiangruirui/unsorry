import Mathlib

open Topology Filter Nat Function Polynomial

theorem putnam_1992_b2 (Q : ℕ → ℕ → ℕ)
    (hQ : Q = fun n k ↦ coeff ((1 + X + X ^ 2 + X ^ 3) ^ n) k)
    (n k : ℕ) :
    Q n k = ∑ j ∈ Finset.Iic k, choose n j * (if 2 * j ≤ k then choose n (k - 2 * j) else 0) := by
  subst hQ
  dsimp only
  have hfac : (1 + X + X ^ 2 + X ^ 3 : Polynomial ℕ) = (1 + X ^ 2) * (1 + X) := by ring
  rw [hfac, mul_pow]
  have hC : ∀ a : ℕ, (a : Polynomial ℕ) = C a := fun a => by simp
  have h1 : (1 + X ^ 2 : Polynomial ℕ) ^ n =
      ∑ j ∈ Finset.range (n + 1), C (n.choose j) * X ^ (2 * j) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm, hC]
  have h2 : ∀ m : ℕ, coeff ((1 + X : Polynomial ℕ) ^ n) m = n.choose m := by
    intro m
    have hexp : (1 + X : Polynomial ℕ) ^ n =
        ∑ r ∈ Finset.range (n + 1), C (n.choose r) * X ^ r := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [one_pow, mul_one, hC, mul_comm]
    rw [hexp, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm : m ≤ n
    · rw [Finset.sum_eq_single m]
      · simp
      · intro r _ hrm
        simp [Ne.symm hrm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
    · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega)]
      intro r hr
      have hlt : r < m := lt_of_lt_of_le (Finset.mem_range.mp hr) (by omega)
      simp [_root_.ne_of_gt hlt]
  rw [h1, Finset.sum_mul, Polynomial.finset_sum_coeff]
  have hterm : ∀ j : ℕ,
      coeff (C (n.choose j) * X ^ (2 * j) * (1 + X) ^ n) k =
        n.choose j * (if 2 * j ≤ k then n.choose (k - 2 * j) else 0) := by
    intro j
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', h2]
  simp_rw [hterm]
  have hsub1 : Finset.range (n + 1) ⊆ Finset.Iic (max n k) := by
    intro j hj
    exact Finset.mem_Iic.mpr (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (le_max_left n k))
  have hsub2 : Finset.Iic k ⊆ Finset.Iic (max n k) := by
    intro j hj
    exact Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hj) (le_max_right n k))
  rw [Finset.sum_subset hsub1, ← Finset.sum_subset hsub2]
  · intro j _ hj
    have hgt : k < j := lt_of_not_ge (by simpa using hj)
    have hnot : ¬ 2 * j ≤ k := by omega
    simp [hnot]
  · intro j _ hj
    have hgt : n < j := by
      rw [Finset.mem_range] at hj
      omega
    simp [Nat.choose_eq_zero_of_lt hgt]
