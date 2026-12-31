import Mathlib

open Set Function Metric
abbrev putnam_1998_b5_solution : ℕ := 1

private lemma ten_pow_ge_100 (k : ℕ) (hk : 2 ≤ k) : 100 ≤ 10 ^ k :=
  le_trans (show 100 ≤ 10 ^ 2 by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)

private lemma putnam_1998_b5_bounds (A : ℝ) (M : ℕ) (X : ℝ)
    (hA : 100 ≤ A) (h3M : 3 * (M : ℝ) + 7 = A) (hX : 0 ≤ X)
    (hsq : (3 * X) ^ 2 = A ^ 2 - 10 * A) :
    (M : ℝ) ≤ X ∧ X < (M : ℝ) + 1 := by
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hlo_sq : (3 * (M : ℝ)) ^ 2 < (3 * X) ^ 2 := by nlinarith
  have hhi_sq : (3 * X) ^ 2 < (3 * ((M : ℝ) + 1)) ^ 2 := by nlinarith
  constructor <;> nlinarith

theorem putnam_1998_b5 (N : ℕ)
(hN : N = ∑ i ∈ Finset.range 1998, 10^i)
: putnam_1998_b5_solution = (Nat.floor (10^1000 * Real.sqrt N)) % 10 := by
  have hgeom : ∀ k : ℕ, 9 * (∑ i ∈ Finset.range k, 10 ^ i) + 1 = 10 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hmod3 : ∀ k : ℕ, 10 ^ k % 3 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      calc
        10 ^ (k + 1) % 3 = (10 ^ k * 10) % 3 := by rw [Nat.pow_succ]
        _ = (10 ^ k % 3 * (10 % 3)) % 3 := Nat.mul_mod _ _ _
        _ = (1 * (10 % 3)) % 3 := by rw [ih]
        _ = 1 := by norm_num
  have h10_1999_ge : 100 ≤ 10 ^ 1999 := ten_pow_ge_100 1999 (by norm_num)
  set M : ℕ := (10 ^ 1999 - 7) / 3
  have hM3 : 3 * M + 7 = 10 ^ 1999 := by
    have hm := hmod3 1999
    omega
  have hM_mod : M % 10 = 1 := by
    have h10dvd : 10 ^ 1999 = 10 * 10 ^ 1998 := by
      rw [show (1999 : ℕ) = 1998 + 1 by norm_num, pow_succ']
    omega
  have h9N : (9 : ℝ) * (N : ℝ) + 1 = (10 : ℝ) ^ 1998 := by
    have h := hgeom 1998
    rw [← hN] at h
    have hc : ((9 * N + 1 : ℕ) : ℝ) = ((10 ^ 1998 : ℕ) : ℝ) := congrArg Nat.cast h
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hc
  have hsq_mid :
      (3 * ((10 : ℝ) ^ 1000 * Real.sqrt N)) ^ 2 = ((10 : ℝ) ^ 1999) ^ 2 - 10 * (10 : ℝ) ^ 1999 := by
    have hsq_sqrt : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    have h1 : (3 * ((10 : ℝ) ^ 1000 * Real.sqrt N)) ^ 2 =
        ((10 : ℝ) ^ 1000) ^ 2 * (9 * Real.sqrt N ^ 2) := by
      rw [mul_pow, mul_pow]
      have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
      rw [h9]
      ac_rfl
    have h2 : ((10 : ℝ) ^ 1000) ^ 2 = (10 : ℝ) ^ 2000 := by rw [← pow_mul]
    have h3 : (10 : ℝ) ^ 2000 = 10 * (10 : ℝ) ^ 1999 := by
      rw [show (2000 : ℕ) = 1999 + 1 by norm_num, pow_succ, mul_comm]
    have h4 : (10 : ℝ) ^ 2000 * (10 : ℝ) ^ 1998 = ((10 : ℝ) ^ 1999) ^ 2 := by
      rw [← pow_add, ← pow_mul]
    have h9N' : (9 : ℝ) * (N : ℝ) = (10 : ℝ) ^ 1998 - 1 := eq_sub_of_add_eq h9N
    rw [h1, h2, hsq_sqrt, h9N', mul_sub, mul_one, h4, h3]
  have hA_ge : (100 : ℝ) ≤ (10 : ℝ) ^ 1999 := by
    have h : ((100 : ℕ) : ℝ) ≤ ((10 ^ 1999 : ℕ) : ℝ) := Nat.cast_le.mpr h10_1999_ge
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have h3M : (3 : ℝ) * (M : ℝ) + 7 = (10 : ℝ) ^ 1999 := by
    have h : ((3 * M + 7 : ℕ) : ℝ) = ((10 ^ 1999 : ℕ) : ℝ) := congrArg Nat.cast hM3
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  have hX_nonneg : 0 ≤ (10 : ℝ) ^ 1000 * Real.sqrt N :=
    mul_nonneg (pow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  have hbounds : (M : ℝ) ≤ (10 : ℝ) ^ 1000 * Real.sqrt N ∧
      (10 : ℝ) ^ 1000 * Real.sqrt N < (M : ℝ) + 1 :=
    putnam_1998_b5_bounds ((10 : ℝ) ^ 1999) M ((10 : ℝ) ^ 1000 * Real.sqrt N)
      hA_ge h3M hX_nonneg hsq_mid
  have hfloor : Nat.floor ((10 : ℝ) ^ 1000 * Real.sqrt N) = M :=
    (Nat.floor_eq_iff hX_nonneg).mpr hbounds
  rw [hfloor, hM_mod]
