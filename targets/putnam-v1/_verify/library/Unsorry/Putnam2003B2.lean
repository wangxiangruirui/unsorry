import Mathlib

open MvPolynomial Set

theorem putnam_2003_b2 (n : ℕ)
  (hn : n > 0)
  (seq : ℕ → ℕ → ℚ)
  (hinit : ∀ j ∈ Icc 1 n, seq 0 j = 1 / j)
  (havg : ∀ᵉ (k ∈ Icc 1 (n - 1)) (j ∈ Icc 1 (n - k)),
    seq k j = (seq (k - 1) j + seq (k - 1) (j + 1)) / 2) :
  (seq (n - 1) 1 < 2 / n) := by
  have hformula : ∀ k : ℕ, k ≤ n - 1 → ∀ j : ℕ, 1 ≤ j → j ≤ n - k →
      seq k j = (1 / (2 : ℚ) ^ k) *
        ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℚ) / ((j + i : ℕ) : ℚ) := by
    intro k
    induction k with
    | zero =>
      intro _ j hj1 hjn
      simpa using hinit j ⟨hj1, hjn⟩
    | succ k ih =>
      intro hk j hj1 hjn
      have hstep := havg (k + 1) ⟨by omega, hk⟩ j ⟨hj1, hjn⟩
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at hstep
      rw [hstep, ih (by omega) j hj1 (by omega), ih (by omega) (j + 1) (by omega) (by omega)]
      have hsum_eq :
          (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℚ) / ((j + i : ℕ) : ℚ)) +
          (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℚ) / ((j + 1 + i : ℕ) : ℚ)) =
          ∑ i ∈ Finset.range (k + 2), (Nat.choose (k + 1) i : ℚ) / ((j + i : ℕ) : ℚ) := by
        rw [Finset.sum_range_succ' (fun i => (Nat.choose (k + 1) i : ℚ) / ((j + i : ℕ) : ℚ)) (k + 1)]
        have hsucc : ∀ m ∈ Finset.range (k + 1),
            (Nat.choose (k + 1) (m + 1) : ℚ) / ((j + (m + 1) : ℕ) : ℚ) =
            (Nat.choose k m : ℚ) / ((j + 1 + m : ℕ) : ℚ) +
            (Nat.choose k (m + 1) : ℚ) / ((j + (m + 1) : ℕ) : ℚ) := by
          intro m _
          rw [Nat.choose_succ_succ, Nat.cast_add, add_div]
          have hidx : j + (m + 1) = j + 1 + m := by omega
          rw [hidx]
        rw [Finset.sum_congr rfl hsucc, Finset.sum_add_distrib]
        have hterm0 : (Nat.choose (k + 1) 0 : ℚ) / ((j + 0 : ℕ) : ℚ) =
            (Nat.choose k 0 : ℚ) / ((j + 0 : ℕ) : ℚ) := by simp
        rw [hterm0]
        have hshift :
            (∑ m ∈ Finset.range (k + 1), (Nat.choose k (m + 1) : ℚ) / ((j + (m + 1) : ℕ) : ℚ)) +
            (Nat.choose k 0 : ℚ) / ((j + 0 : ℕ) : ℚ) =
            ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℚ) / ((j + i : ℕ) : ℚ) := by
          rw [Finset.sum_range_succ (fun m => (Nat.choose k (m + 1) : ℚ) / ((j + (m + 1) : ℕ) : ℚ)) k,
            Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero, zero_div, add_zero,
            ← Finset.sum_range_succ' (fun i => (Nat.choose k i : ℚ) / ((j + i : ℕ) : ℚ)) k]
        linarith
      rw [← mul_add, hsum_eq, pow_succ]
      ring
  have hval := hformula (n - 1) le_rfl 1 le_rfl (by omega)
  have hnk : n - 1 + 1 = n := by omega
  rw [hnk] at hval
  have habsorb : ∀ i ∈ Finset.range n,
      (Nat.choose (n - 1) i : ℚ) / ((1 + i : ℕ) : ℚ) =
      (Nat.choose n (i + 1) : ℚ) / (n : ℚ) := by
    intro i _
    have hnat := Nat.add_one_mul_choose_eq (n - 1) i
    rw [hnk] at hnat
    have hq : (n : ℚ) * (Nat.choose (n - 1) i : ℚ) =
        (Nat.choose n (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hi_ne : ((1 + i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1i : ((1 + i : ℕ) : ℚ) = ((i + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [h1i] at hi_ne ⊢
    rw [div_eq_div_iff hi_ne hn_ne]
    linarith
  rw [Finset.sum_congr rfl habsorb, ← Finset.sum_div] at hval
  have hsum_choose : ∑ i ∈ Finset.range n, (Nat.choose n (i + 1) : ℚ) = (2 : ℚ) ^ n - 1 := by
    have hnat : ∑ i ∈ Finset.range (n + 1), Nat.choose n i = 2 ^ n := Nat.sum_range_choose n
    rw [Finset.sum_range_succ' (fun i => Nat.choose n i) n, Nat.choose_zero_right] at hnat
    have hq : (∑ i ∈ Finset.range n, (Nat.choose n (i + 1) : ℚ)) + 1 = (2 : ℚ) ^ n := by
      exact_mod_cast hnat
    linarith
  rw [hsum_choose] at hval
  rw [hval]
  have hn_pos : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have h2pow : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
    conv_lhs => rw [← hnk, pow_succ, mul_comm]
  have h2pos : (0 : ℚ) < (2 : ℚ) ^ (n - 1) := pow_pos (by norm_num) _
  rw [h2pow]
  have hrew : (1 : ℚ) / (2 : ℚ) ^ (n - 1) * ((2 * (2 : ℚ) ^ (n - 1) - 1) / (n : ℚ)) =
      2 / (n : ℚ) - 1 / ((2 : ℚ) ^ (n - 1) * (n : ℚ)) := by
    field_simp [ne_of_gt h2pos, ne_of_gt hn_pos]
  rw [hrew]
  have hpos : (0 : ℚ) < 1 / ((2 : ℚ) ^ (n - 1) * (n : ℚ)) := by positivity
  linarith
