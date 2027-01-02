import Mathlib

open Topology Filter Polynomial Set
abbrev putnam_2001_b2_solution : Set (ℝ × ℝ) := {((3 ^ ((1 : ℝ) / 5) + 1) / 2, (3 ^ ((1 : ℝ) / 5) - 1) / 2)}

private lemma pow_five_inj {a b : ℝ} (h : a ^ 5 = b ^ 5) : a = b := by
  have hsub : (a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) = 0 := by
    linarith [show (a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) =
      a ^ 5 - b ^ 5 by ring]
  rcases mul_eq_zero.mp hsub with h1 | h2
  · linarith
  · have hsum : 2 * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) =
        (a ^ 2) ^ 2 + (b ^ 2) ^ 2 + (a ^ 2 + a * b) ^ 2 + (b ^ 2 + a * b) ^ 2 := by ring
    have ha2 : (a ^ 2) ^ 2 = 0 := by
      linarith [sq_nonneg (a ^ 2), sq_nonneg (b ^ 2),
        sq_nonneg (a ^ 2 + a * b), sq_nonneg (b ^ 2 + a * b)]
    have hb2 : (b ^ 2) ^ 2 = 0 := by
      linarith [sq_nonneg (a ^ 2), sq_nonneg (b ^ 2),
        sq_nonneg (a ^ 2 + a * b), sq_nonneg (b ^ 2 + a * b)]
    have ha : a = 0 := sq_eq_zero_iff.mp (sq_eq_zero_iff.mp ha2)
    have hb : b = 0 := sq_eq_zero_iff.mp (sq_eq_zero_iff.mp hb2)
    rw [ha, hb]

theorem putnam_2001_b2 (x y : ℝ)
    (hx : x ≠ 0)
    (hy : y ≠ 0)
    (eq1 eq2 : Prop)
    (heq1 : eq1 ↔ (1 / x + 1 / (2 * y) = (x ^ 2 + 3 * y ^ 2) * (3 * x ^ 2 + y ^ 2)))
    (heq2 : eq2 ↔ (1 / x - 1 / (2 * y) = 2 * (y ^ 4 - x ^ 4))) :
    eq1 ∧ eq2 ↔ (x, y) ∈ putnam_2001_b2_solution := by
  have hr5 : ((3 : ℝ) ^ ((1 : ℝ) / 5)) ^ 5 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [heq1, heq2, putnam_2001_b2_solution, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hadd : 2 / x = x ^ 4 + 10 * x ^ 2 * y ^ 2 + 5 * y ^ 4 := by
      calc 2 / x = (1 / x + 1 / (2 * y)) + (1 / x - 1 / (2 * y)) := by ring
        _ = (x ^ 2 + 3 * y ^ 2) * (3 * x ^ 2 + y ^ 2) + 2 * (y ^ 4 - x ^ 4) := by rw [h1, h2]
        _ = x ^ 4 + 10 * x ^ 2 * y ^ 2 + 5 * y ^ 4 := by ring
    have hsub : 1 / y = 5 * x ^ 4 + 10 * x ^ 2 * y ^ 2 + y ^ 4 := by
      calc 1 / y = (1 / x + 1 / (2 * y)) - (1 / x - 1 / (2 * y)) := by field_simp; ring
        _ = (x ^ 2 + 3 * y ^ 2) * (3 * x ^ 2 + y ^ 2) - 2 * (y ^ 4 - x ^ 4) := by rw [h1, h2]
        _ = 5 * x ^ 4 + 10 * x ^ 2 * y ^ 2 + y ^ 4 := by ring
    have hx5 : x ^ 5 + 10 * x ^ 3 * y ^ 2 + 5 * x * y ^ 4 = 2 := by
      have := congrArg (· * x) hadd
      field_simp at this
      linarith
    have hy5 : 5 * x ^ 4 * y + 10 * x ^ 2 * y ^ 3 + y ^ 5 = 1 := by
      have := congrArg (· * y) hsub
      field_simp at this
      linarith
    have hplus : (x + y) ^ 5 = ((3 : ℝ) ^ ((1 : ℝ) / 5)) ^ 5 := by
      rw [hr5]; linarith [show (x + y) ^ 5 = (x ^ 5 + 10 * x ^ 3 * y ^ 2 + 5 * x * y ^ 4) +
        (5 * x ^ 4 * y + 10 * x ^ 2 * y ^ 3 + y ^ 5) by ring]
    have hminus : (x - y) ^ 5 = (1 : ℝ) ^ 5 := by
      norm_num
      linarith [show (x - y) ^ 5 = (x ^ 5 + 10 * x ^ 3 * y ^ 2 + 5 * x * y ^ 4) -
        (5 * x ^ 4 * y + 10 * x ^ 2 * y ^ 3 + y ^ 5) by ring]
    have hp := pow_five_inj hplus
    have hm := pow_five_inj hminus
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    set r : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 5)
    have hA : ((r + 1) / 2) ^ 5 + 10 * ((r + 1) / 2) ^ 3 * ((r - 1) / 2) ^ 2 +
        5 * ((r + 1) / 2) * ((r - 1) / 2) ^ 4 = 2 := by
      have : 2 * (((r + 1) / 2) ^ 5 + 10 * ((r + 1) / 2) ^ 3 * ((r - 1) / 2) ^ 2 +
          5 * ((r + 1) / 2) * ((r - 1) / 2) ^ 4) = r ^ 5 + 1 := by ring
      linarith
    have hB : 5 * ((r + 1) / 2) ^ 4 * ((r - 1) / 2) +
        10 * ((r + 1) / 2) ^ 2 * ((r - 1) / 2) ^ 3 + ((r - 1) / 2) ^ 5 = 1 := by
      have : 2 * (5 * ((r + 1) / 2) ^ 4 * ((r - 1) / 2) +
          10 * ((r + 1) / 2) ^ 2 * ((r - 1) / 2) ^ 3 + ((r - 1) / 2) ^ 5) = r ^ 5 - 1 := by ring
      linarith
    have h1x : 2 / ((r + 1) / 2) = ((r + 1) / 2) ^ 4 +
        10 * ((r + 1) / 2) ^ 2 * ((r - 1) / 2) ^ 2 + 5 * ((r - 1) / 2) ^ 4 := by
      rw [div_eq_iff hx]
      linarith [show (((r + 1) / 2) ^ 4 + 10 * ((r + 1) / 2) ^ 2 * ((r - 1) / 2) ^ 2 +
          5 * ((r - 1) / 2) ^ 4) * ((r + 1) / 2) =
          ((r + 1) / 2) ^ 5 + 10 * ((r + 1) / 2) ^ 3 * ((r - 1) / 2) ^ 2 +
          5 * ((r + 1) / 2) * ((r - 1) / 2) ^ 4 by ring]
    have h1y : 1 / ((r - 1) / 2) = 5 * ((r + 1) / 2) ^ 4 +
        10 * ((r + 1) / 2) ^ 2 * ((r - 1) / 2) ^ 2 + ((r - 1) / 2) ^ 4 := by
      rw [div_eq_iff hy]
      linarith [show (5 * ((r + 1) / 2) ^ 4 + 10 * ((r + 1) / 2) ^ 2 * ((r - 1) / 2) ^ 2 +
          ((r - 1) / 2) ^ 4) * ((r - 1) / 2) =
          5 * ((r + 1) / 2) ^ 4 * ((r - 1) / 2) + 10 * ((r + 1) / 2) ^ 2 * ((r - 1) / 2) ^ 3 +
          ((r - 1) / 2) ^ 5 by ring]
    have hhalfy : 1 / (2 * ((r - 1) / 2)) = (1 / ((r - 1) / 2)) / 2 := by field_simp
    constructor
    · rw [hhalfy]
      have : 1 / ((r + 1) / 2) = (2 / ((r + 1) / 2)) / 2 := by field_simp
      rw [this, h1x, h1y]
      ring
    · rw [hhalfy]
      have : 1 / ((r + 1) / 2) = (2 / ((r + 1) / 2)) / 2 := by field_simp
      rw [this, h1x, h1y]
      ring
