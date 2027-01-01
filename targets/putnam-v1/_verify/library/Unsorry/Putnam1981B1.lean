import Mathlib

open Topology Filter Set Polynomial Function
abbrev putnam_1981_b1_solution : ℝ := -1

theorem putnam_1981_b1 (f : ℕ → ℝ)
(hf : f = fun n : ℕ => ((1 : ℝ)/n^5) * ∑ h ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, (5*(h : ℝ)^4 - 18*h^2*k^2 + 5*k^4))
: Tendsto f atTop (𝓝 putnam_1981_b1_solution) := by
  subst hf
  have hS2 : ∀ n : ℕ, 6 * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), mul_add, ih]
      push_cast
      ring
  have hS4 : ∀ n : ℕ, 30 * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4) =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), mul_add, ih]
      push_cast
      ring
  have hclosed : ∀ n : ℕ, 1 ≤ n →
      ((1 : ℝ) / (n : ℝ) ^ 5) *
        ∑ h ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n, (5 * (h : ℝ) ^ 4 - 18 * (h : ℝ) ^ 2 * (k : ℝ) ^ 2 + 5 * (k : ℝ) ^ 4) =
      -(1 + (19 : ℝ) / 6 * ((n : ℝ)⁻¹) + 3 * ((n : ℝ)⁻¹) ^ 2 + (5 : ℝ) / 6 * ((n : ℝ)⁻¹) ^ 3) := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    set S2 : ℝ := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2
    set S4 : ℝ := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4
    have hcard : ((Finset.Icc 1 n).card : ℝ) = (n : ℝ) := by
      rw [Nat.card_Icc]
      simp
    have hsum :
        ∑ h ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          (5 * (h : ℝ) ^ 4 - 18 * (h : ℝ) ^ 2 * (k : ℝ) ^ 2 + 5 * (k : ℝ) ^ 4) =
        10 * (n : ℝ) * S4 - 18 * S2 ^ 2 := by
      have hinner : ∀ h ∈ Finset.Icc 1 n,
          ∑ k ∈ Finset.Icc 1 n,
            (5 * (h : ℝ) ^ 4 - 18 * (h : ℝ) ^ 2 * (k : ℝ) ^ 2 + 5 * (k : ℝ) ^ 4) =
          5 * (n : ℝ) * (h : ℝ) ^ 4 - 18 * (h : ℝ) ^ 2 * S2 + 5 * S4 := by
        intro h _
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, hcard, S2, S4]
        ring
      rw [Finset.sum_congr rfl hinner]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul, hcard, S2, S4]
      ring
    rw [hsum]
    have h6S2 : 6 * S2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := hS2 n
    have h30S4 : 30 * S4 =
        (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * (3 * (n : ℝ) ^ 2 + 3 * (n : ℝ) - 1) := hS4 n
    have hnum : 6 * (10 * (n : ℝ) * S4 - 18 * S2 ^ 2) =
        -(6 * (n : ℝ) ^ 5 + 19 * (n : ℝ) ^ 4 + 18 * (n : ℝ) ^ 3 + 5 * (n : ℝ) ^ 2) := by
      have h1 : 6 * (10 * (n : ℝ) * S4 - 18 * S2 ^ 2) =
          2 * (n : ℝ) * (30 * S4) - 3 * (6 * S2) ^ 2 := by ring
      rw [h1, h30S4, h6S2]
      ring
    field_simp [hn0]
    linarith
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto
      (fun n : ℕ => -(1 + (19 : ℝ) / 6 * ((n : ℝ)⁻¹) + 3 * ((n : ℝ)⁻¹) ^ 2 + (5 : ℝ) / 6 * ((n : ℝ)⁻¹) ^ 3))
      atTop (𝓝 putnam_1981_b1_solution) := by
    have h0 : (putnam_1981_b1_solution : ℝ) =
        -(1 + (19 : ℝ) / 6 * 0 + 3 * (0 : ℝ) ^ 2 + (5 : ℝ) / 6 * (0 : ℝ) ^ 3) := by
      simp [putnam_1981_b1_solution]
    rw [h0]
    exact (((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
      (tendsto_const_nhds.mul (hinv.pow 2))).add
      (tendsto_const_nhds.mul (hinv.pow 3))).neg
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (hclosed n hn).symm
