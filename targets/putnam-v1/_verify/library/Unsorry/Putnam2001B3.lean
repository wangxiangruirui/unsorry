import Mathlib

open Topology Filter Polynomial Set
abbrev putnam_2001_b3_solution : ℝ := 3

private lemma sum_Icc_half_pow (a d : ℕ) :
    ∑ n ∈ Finset.Icc (a + 1) (a + d), (1 / 2 : ℝ) ^ n =
    (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ (a + d) := by
  induction d with
  | zero =>
    have hempty : Finset.Icc (a + 1) (a + 0) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, add_zero, sub_self]
  | succ d ih =>
    have hsplit : Finset.Icc (a + 1) (a + (d + 1)) =
        insert (a + d + 1) (Finset.Icc (a + 1) (a + d)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : a + d + 1 ∉ Finset.Icc (a + 1) (a + d) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    have hpow : (1 / 2 : ℝ) ^ (a + (d + 1)) = (1 / 2 : ℝ) ^ (a + d) * (1 / 2 : ℝ) := by
      rw [← add_assoc, pow_succ]
    have hpow2 : (1 / 2 : ℝ) ^ (a + d + 1) = (1 / 2 : ℝ) ^ (a + d) * (1 / 2 : ℝ) := by
      rw [pow_succ]
    linarith

private lemma round_sqrt_eq_of_mem {k n : ℕ} (hk : 1 ≤ k)
    (hlo : k ^ 2 - k + 1 ≤ n) (hhi : n ≤ k ^ 2 + k) :
    round (Real.sqrt (n : ℝ)) = (k : ℤ) := by
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2_ge : k ≤ k ^ 2 := by nlinarith
  have hloR : (k : ℝ) ^ 2 - (k : ℝ) + 1 ≤ (n : ℝ) := by
    have h1 : ((k ^ 2 - k : ℕ) : ℝ) = (k : ℝ) ^ 2 - (k : ℝ) := by
      rw [Nat.cast_sub hk2_ge, Nat.cast_pow]
    have h2 : ((k ^ 2 - k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
    push_cast at h2
    linarith
  have hhiR : (n : ℝ) ≤ (k : ℝ) ^ 2 + (k : ℝ) := by exact_mod_cast hhi
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hsqrt_nn : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have h1 : (k : ℝ) - 1 / 2 < Real.sqrt (n : ℝ) := by
    have hsq1 : ((k : ℝ) - 1 / 2) ^ 2 < Real.sqrt (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have h2 : Real.sqrt (n : ℝ) < (k : ℝ) + 1 / 2 := by
    have hsq2 : Real.sqrt (n : ℝ) ^ 2 < ((k : ℝ) + 1 / 2) ^ 2 := by nlinarith
    nlinarith
  have habs1 : |Real.sqrt (n : ℝ) - (k : ℝ)| < 1 / 2 := by
    rw [abs_lt]; constructor <;> linarith
  have habs2 : |Real.sqrt (n : ℝ) - (round (Real.sqrt (n : ℝ)) : ℝ)| ≤ 1 / 2 :=
    abs_sub_round (Real.sqrt (n : ℝ))
  have habs_diff : |(round (Real.sqrt (n : ℝ)) : ℝ) - (k : ℝ)| < 1 := by
    have htri : (round (Real.sqrt (n : ℝ)) : ℝ) - (k : ℝ) =
        -(Real.sqrt (n : ℝ) - (round (Real.sqrt (n : ℝ)) : ℝ)) + (Real.sqrt (n : ℝ) - (k : ℝ)) := by
      ring
    rw [htri]
    calc |-(Real.sqrt (n : ℝ) - (round (Real.sqrt (n : ℝ)) : ℝ)) + (Real.sqrt (n : ℝ) - (k : ℝ))|
        ≤ |-(Real.sqrt (n : ℝ) - (round (Real.sqrt (n : ℝ)) : ℝ))| + |Real.sqrt (n : ℝ) - (k : ℝ)| :=
          abs_add_le _ _
      _ = |Real.sqrt (n : ℝ) - (round (Real.sqrt (n : ℝ)) : ℝ)| + |Real.sqrt (n : ℝ) - (k : ℝ)| := by
          rw [abs_neg]
      _ < 1 / 2 + 1 / 2 := add_lt_add_of_le_of_lt habs2 habs1
      _ = 1 := by norm_num
  have hlt1 : (round (Real.sqrt (n : ℝ)) : ℝ) - (k : ℝ) < 1 := (abs_lt.mp habs_diff).2
  have hgt1 : -1 < (round (Real.sqrt (n : ℝ)) : ℝ) - (k : ℝ) := (abs_lt.mp habs_diff).1
  have hint_lt : round (Real.sqrt (n : ℝ)) - (k : ℤ) < 1 := by exact_mod_cast hlt1
  have hint_gt : -1 < round (Real.sqrt (n : ℝ)) - (k : ℤ) := by exact_mod_cast hgt1
  omega

theorem putnam_2001_b3 : ∑' n : Set.Ici 1, ((2 : ℝ) ^ (round (Real.sqrt n)) + (2 : ℝ) ^ (-round (Real.sqrt n))) / 2 ^ (n : ℝ) = putnam_2001_b3_solution := by
  let a : ℕ → ℝ := fun n =>
    ((2 : ℝ) ^ (round (Real.sqrt (n : ℝ))) + (2 : ℝ) ^ (-round (Real.sqrt (n : ℝ)))) /
    (2 : ℝ) ^ (n : ℝ)
  let c : ℕ → ℝ := fun m => (2 : ℝ) ^ (1 - ((m : ℤ) ^ 2))
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := by
    intro n
    dsimp only [a]
    refine div_nonneg (add_nonneg (zpow_nonneg (by norm_num) _) (zpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (by norm_num) _)
  have hblock : ∀ k : ℕ, 1 ≤ k →
      ∑ n ∈ Finset.Icc (k ^ 2 - k + 1) (k ^ 2 + k), a n = c (k - 1) - c (k + 1) := by
    intro k hk
    have hk2_ge : k ≤ k ^ 2 := by nlinarith
    have hterm : ∀ n ∈ Finset.Icc (k ^ 2 - k + 1) (k ^ 2 + k),
        a n = ((2 : ℝ) ^ (k : ℤ) + (2 : ℝ) ^ (-(k : ℤ))) * (1 / 2 : ℝ) ^ n := by
      intro n hn
      have hlo : k ^ 2 - k + 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hhi : n ≤ k ^ 2 + k := (Finset.mem_Icc.mp hn).2
      dsimp only [a]
      rw [round_sqrt_eq_of_mem hk hlo hhi, Real.rpow_natCast, div_eq_mul_inv, one_div, inv_pow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hlen : k ^ 2 + k = (k ^ 2 - k) + (2 * k) := by omega
    rw [hlen, sum_Icc_half_pow (k ^ 2 - k) (2 * k), ← hlen]
    have hpow_z : ∀ m : ℕ, (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℤ)) := by
      intro m
      rw [one_div, inv_pow, zpow_neg, zpow_natCast]
    rw [hpow_z, hpow_z]
    have h2ne : (2 : ℝ) ≠ 0 := two_ne_zero
    have h1 : (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-((k ^ 2 - k : ℕ) : ℤ)) = c (k - 1) := by
      dsimp only [c]
      rw [← zpow_add₀ h2ne]
      congr 1
      have hsub1 : ((k ^ 2 - k : ℕ) : ℤ) = (k : ℤ) ^ 2 - (k : ℤ) := by
        rw [Nat.cast_sub hk2_ge, Nat.cast_pow]
      have hsub2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
        rw [Nat.cast_sub hk, Nat.cast_one]
      rw [hsub1, hsub2]
      ring
    have h2 : (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-((k ^ 2 + k : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-((k : ℤ) ^ 2)) := by
      rw [← zpow_add₀ h2ne]
      congr 1
      push_cast
      ring
    have h3 : (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-((k ^ 2 - k : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-((k : ℤ) ^ 2)) := by
      rw [← zpow_add₀ h2ne]
      congr 1
      have hsub1 : ((k ^ 2 - k : ℕ) : ℤ) = (k : ℤ) ^ 2 - (k : ℤ) := by
        rw [Nat.cast_sub hk2_ge, Nat.cast_pow]
      rw [hsub1]
      ring
    have h4 : (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-((k ^ 2 + k : ℕ) : ℤ)) = c (k + 1) := by
      dsimp only [c]
      rw [← zpow_add₀ h2ne]
      congr 1
      push_cast
      ring
    calc ((2 : ℝ) ^ (k : ℤ) + (2 : ℝ) ^ (-(k : ℤ))) *
            ((2 : ℝ) ^ (-((k ^ 2 - k : ℕ) : ℤ)) - (2 : ℝ) ^ (-((k ^ 2 + k : ℕ) : ℤ)))
        = (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-((k ^ 2 - k : ℕ) : ℤ)) -
          (2 : ℝ) ^ (k : ℤ) * (2 : ℝ) ^ (-((k ^ 2 + k : ℕ) : ℤ)) +
          (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-((k ^ 2 - k : ℕ) : ℤ)) -
          (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ (-((k ^ 2 + k : ℕ) : ℤ)) := by ring
      _ = c (k - 1) - (2 : ℝ) ^ (-((k : ℤ) ^ 2)) + (2 : ℝ) ^ (-((k : ℤ) ^ 2)) - c (k + 1) := by
          rw [h1, h2, h3, h4]
      _ = c (k - 1) - c (k + 1) := by ring
  have hpartial : ∀ K : ℕ, ∑ n ∈ Finset.Icc 1 (K ^ 2 + K), a n = 3 - c K - c (K + 1) := by
    intro K
    induction K with
    | zero =>
      have hempty : Finset.Icc 1 (0 ^ 2 + 0) = ∅ := by decide
      rw [hempty, Finset.sum_empty]
      dsimp only [c]
      norm_num
    | succ K ih =>
      have hdisj : Disjoint (Finset.Icc 1 (K ^ 2 + K))
          (Finset.Icc ((K + 1) ^ 2 - (K + 1) + 1) ((K + 1) ^ 2 + (K + 1))) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        have hn1 := (Finset.mem_Icc.mp h1).2
        have hn2 := (Finset.mem_Icc.mp h2).1
        have hstep : (K + 1) ^ 2 - (K + 1) = K ^ 2 + K := by
          have : (K + 1) ^ 2 = K ^ 2 + 2 * K + 1 := by ring
          omega
        omega
      have hunion : Finset.Icc 1 ((K + 1) ^ 2 + (K + 1)) =
          Finset.Icc 1 (K ^ 2 + K) ∪
          Finset.Icc ((K + 1) ^ 2 - (K + 1) + 1) ((K + 1) ^ 2 + (K + 1)) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union]
        have hstep : (K + 1) ^ 2 - (K + 1) = K ^ 2 + K := by
          have : (K + 1) ^ 2 = K ^ 2 + 2 * K + 1 := by ring
          omega
        omega
      rw [hunion, Finset.sum_union hdisj, ih, hblock (K + 1) (Nat.succ_pos K)]
      have hsub : K + 1 - 1 = K := by omega
      rw [hsub]
      ring
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ => (2 : ℝ) * ((1 : ℝ) / 2) ^ m) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)).const_mul 2
      simpa using h
    refine squeeze_zero (fun m => zpow_nonneg (by norm_num) _) (fun m => ?_) hpow
    dsimp only [c]
    have h1 : (2 : ℝ) * ((1 : ℝ) / 2) ^ m = (2 : ℝ) ^ (1 - (m : ℤ)) := by
      rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast, one_div, inv_pow, div_eq_mul_inv]
    rw [h1]
    have hle : 1 - ((m : ℤ) ^ 2) ≤ 1 - (m : ℤ) := by
      have : (m : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith
      linarith
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
  have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, a (n + 1)) atTop (𝓝 3) := by
    have hsum_eq : ∀ N : ℕ, ∑ n ∈ Finset.range N, a (n + 1) = ∑ m ∈ Finset.Icc 1 N, a m := by
      intro N
      refine Finset.sum_nbij (fun n => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc]; omega
      · intro n1 _ n2 _ h; dsimp only at h; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        refine ⟨m - 1, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro _ _; rfl
    simp_rw [hsum_eq]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hc2 : Tendsto (fun K : ℕ => c K + c (K + 1)) atTop (𝓝 0) := by
      simpa using hc_tendsto.add (hc_tendsto.comp (tendsto_add_atTop_nat 1))
    rcases (Metric.tendsto_atTop.mp hc2) ε hε with ⟨K, hK⟩
    have hKε : c K + c (K + 1) < ε := by
      have h1 := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (zpow_nonneg (by norm_num) _)
        (zpow_nonneg (by norm_num) _))] at h1
      exact h1
    refine ⟨K ^ 2 + K, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have hlo : 3 - c K - c (K + 1) ≤ ∑ m ∈ Finset.Icc 1 N, a m := by
      rw [← hpartial K]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hN)
        (fun m _ _ => ha_nonneg m)
    have hhi : ∑ m ∈ Finset.Icc 1 N, a m ≤ 3 := by
      have hNle : N ≤ N ^ 2 + N := Nat.le_add_left N (N ^ 2)
      calc ∑ m ∈ Finset.Icc 1 N, a m
          ≤ ∑ m ∈ Finset.Icc 1 (N ^ 2 + N), a m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hNle)
              (fun m _ _ => ha_nonneg m)
        _ = 3 - c N - c (N + 1) := hpartial N
        _ ≤ 3 := by
            have h1 : 0 ≤ c N := zpow_nonneg (by norm_num) _
            have h2 : 0 ≤ c (N + 1) := zpow_nonneg (by norm_num) _
            linarith
    rw [abs_lt]
    constructor <;> linarith
  have hhas_nat : HasSum (fun n : ℕ => a (n + 1)) 3 :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n => ha_nonneg (n + 1)) 3).mpr htend
  let e : ℕ ≃ Set.Ici (1 : ℕ) :=
    { toFun := fun n => ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun x => x.1 - 1
      left_inv := fun n => by simp
      right_inv := fun x => by
        ext
        have hx : 1 ≤ x.1 := x.2
        dsimp
        omega }
  have hhas : HasSum (fun n : Set.Ici (1 : ℕ) => a n.1) 3 :=
    (Equiv.hasSum_iff e).mp hhas_nat
  exact hhas.tsum_eq
