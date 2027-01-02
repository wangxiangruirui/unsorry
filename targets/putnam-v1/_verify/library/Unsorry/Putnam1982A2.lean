import Mathlib

open Set Function Filter Topology Polynomial Real
abbrev putnam_1982_a2_solution : Prop := True

private lemma telescope_inv_log (m : ℕ) :
    ∑ j ∈ Finset.Icc 3 (m + 2), (1 / Real.log ((j - 1 : ℕ) : ℝ) - 1 / Real.log (j : ℝ)) =
    1 / Real.log 2 - 1 / Real.log ((m + 2 : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 3 (m + 1 + 2) = insert (m + 3) (Finset.Icc 3 (m + 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 3 ∉ Finset.Icc 3 (m + 2) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    have hsub : m + 3 - 1 = m + 2 := by omega
    rw [hsub]
    have hcast : ((m + 1 + 2 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    ring

theorem putnam_1982_a2 (B : ℕ → ℝ → ℝ)
(hB : B = fun (n : ℕ) (x : ℝ) ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ x)
(f : ℕ → ℝ)
(hf : f = fun n ↦ B n (logb n 2) / (n * logb 2 n) ^ 2)
: (∃ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.Icc 2 N, f j) atTop (𝓝 L)) ↔ putnam_1982_a2_solution := by
  subst hB hf
  simp only [putnam_1982_a2_solution, iff_true]
  let g : ℕ → ℝ := fun n => (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ logb (n : ℝ) 2) / ((n : ℝ) * logb 2 (n : ℝ)) ^ 2
  let S : ℕ → ℝ := fun N => ∑ j ∈ Finset.Icc 2 N, g j
  have hg_nonneg : ∀ j : ℕ, 0 ≤ g j := by
    intro j
    dsimp only [g]
    refine div_nonneg (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (Nat.cast_nonneg k) _) (sq_nonneg _)
  have hS_mono : Monotone S := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
      (fun j _ _ => hg_nonneg j)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg_bound : ∀ j : ℕ, 3 ≤ j →
      g j ≤ 2 * (Real.log 2) ^ 2 * (1 / Real.log ((j - 1 : ℕ) : ℝ) - 1 / Real.log (j : ℝ)) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hj_gt1 : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (show 1 < j by omega)
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < j - 1 by omega)
    have hj1_gt1 : (1 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < j - 1 by omega)
    have hlogj_pos : 0 < Real.log (j : ℝ) := Real.log_pos hj_gt1
    have hlogj1_pos : 0 < Real.log ((j - 1 : ℕ) : ℝ) := Real.log_pos hj1_gt1
    have hlogj1_le : Real.log ((j - 1 : ℕ) : ℝ) ≤ Real.log (j : ℝ) :=
      Real.log_le_log hj1_pos (by exact_mod_cast (show j - 1 ≤ j by omega))
    have hlogb_pos : 0 ≤ Real.logb (j : ℝ) 2 := by
      rw [Real.logb]
      exact div_nonneg (le_of_lt hlog2_pos) (le_of_lt hlogj_pos)
    have hB_le : (∑ k ∈ Finset.Icc 1 j, (k : ℝ) ^ Real.logb (j : ℝ) 2) ≤ 2 * (j : ℝ) := by
      have hterm : ∀ k ∈ Finset.Icc 1 j, (k : ℝ) ^ Real.logb (j : ℝ) 2 ≤ 2 := by
        intro k hk
        have hkj : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hrpow : (j : ℝ) ^ Real.logb (j : ℝ) 2 = 2 :=
          Real.rpow_logb hj_pos (ne_of_gt hj_gt1) (by norm_num)
        calc (k : ℝ) ^ Real.logb (j : ℝ) 2 ≤ (j : ℝ) ^ Real.logb (j : ℝ) 2 :=
              Real.rpow_le_rpow (Nat.cast_nonneg k) hkj hlogb_pos
          _ = 2 := hrpow
      calc (∑ k ∈ Finset.Icc 1 j, (k : ℝ) ^ Real.logb (j : ℝ) 2)
          ≤ ∑ _k ∈ Finset.Icc 1 j, (2 : ℝ) := Finset.sum_le_sum hterm
        _ = 2 * (j : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : j + 1 - 1 = j := by omega
            rw [this, mul_comm]
    have hden_pos : 0 < ((j : ℝ) * Real.logb 2 (j : ℝ)) ^ 2 := by
      have : 0 < Real.logb 2 (j : ℝ) := by
        rw [Real.logb]
        exact div_pos hlogj_pos hlog2_pos
      positivity
    have hg_le1 : g j ≤ 2 * (Real.log 2) ^ 2 / ((j : ℝ) * (Real.log (j : ℝ)) ^ 2) := by
      dsimp only [g]
      have h1 : (∑ k ∈ Finset.Icc 1 j, (k : ℝ) ^ Real.logb (j : ℝ) 2) /
          ((j : ℝ) * Real.logb 2 (j : ℝ)) ^ 2 ≤
          (2 * (j : ℝ)) / ((j : ℝ) * Real.logb 2 (j : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right hB_le (le_of_lt hden_pos)
      have h2 : (2 * (j : ℝ)) / ((j : ℝ) * Real.logb 2 (j : ℝ)) ^ 2 =
          2 * (Real.log 2) ^ 2 / ((j : ℝ) * (Real.log (j : ℝ)) ^ 2) := by
        rw [Real.logb]
        field_simp [ne_of_gt hj_pos, ne_of_gt hlog2_pos, ne_of_gt hlogj_pos]
      linarith
    have hlog_step : 1 / (j : ℝ) ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := by
      have hratio_pos : 0 < ((j - 1 : ℕ) : ℝ) / (j : ℝ) := div_pos hj1_pos hj_pos
      have hle := Real.log_le_sub_one_of_pos hratio_pos
      rw [Real.log_div (ne_of_gt hj1_pos) (ne_of_gt hj_pos)] at hle
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      have hcalc : ((j - 1 : ℕ) : ℝ) / (j : ℝ) - 1 = -(1 / (j : ℝ)) := by
        rw [hcast]
        field_simp [ne_of_gt hj_pos]
        ring
      linarith
    have hinv_step : 1 / ((j : ℝ) * (Real.log (j : ℝ)) ^ 2) ≤
        1 / Real.log ((j - 1 : ℕ) : ℝ) - 1 / Real.log (j : ℝ) := by
      have hrew : 1 / Real.log ((j - 1 : ℕ) : ℝ) - 1 / Real.log (j : ℝ) =
          (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) /
          (Real.log ((j - 1 : ℕ) : ℝ) * Real.log (j : ℝ)) := by
        field_simp [ne_of_gt hlogj1_pos, ne_of_gt hlogj_pos]
      rw [hrew]
      have h1 : (1 / (j : ℝ)) / (Real.log (j : ℝ)) ^ 2 ≤
          (1 / (j : ℝ)) / (Real.log ((j - 1 : ℕ) : ℝ) * Real.log (j : ℝ)) := by
        apply div_le_div_of_nonneg_left (le_of_lt (div_pos one_pos hj_pos))
          (mul_pos hlogj1_pos hlogj_pos)
        nlinarith
      have h2 : (1 / (j : ℝ)) / (Real.log ((j - 1 : ℕ) : ℝ) * Real.log (j : ℝ)) ≤
          (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) /
          (Real.log ((j - 1 : ℕ) : ℝ) * Real.log (j : ℝ)) :=
        div_le_div_of_nonneg_right hlog_step (le_of_lt (mul_pos hlogj1_pos hlogj_pos))
      have h3 : 1 / ((j : ℝ) * (Real.log (j : ℝ)) ^ 2) = (1 / (j : ℝ)) / (Real.log (j : ℝ)) ^ 2 := by
        rw [div_div]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hinv_step (by positivity : 0 ≤ 2 * (Real.log 2) ^ 2)
    have hmul_eq : 2 * (Real.log 2) ^ 2 * (1 / ((j : ℝ) * (Real.log (j : ℝ)) ^ 2)) =
        2 * (Real.log 2) ^ 2 / ((j : ℝ) * (Real.log (j : ℝ)) ^ 2) := by
      rw [mul_one_div]
    linarith
  have hS_bdd : BddAbove (Set.range S) := by
    refine ⟨g 2 + 2 * Real.log 2, ?_⟩
    rintro _ ⟨N, rfl⟩
    by_cases hN : N ≤ 2
    · have hle : S N ≤ S 2 := hS_mono hN
      have hS2 : S 2 = g 2 := by simp [S]
      linarith
    · have hN3 : 3 ≤ N := by omega
      have hsplit : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : 2 ∉ Finset.Icc 3 N := by simp
      have hSN : S N = g 2 + ∑ j ∈ Finset.Icc 3 N, g j := by
        dsimp only [S]
        rw [hsplit, Finset.sum_insert hnotmem]
      rw [hSN]
      have hsum_le : ∑ j ∈ Finset.Icc 3 N, g j ≤
          2 * (Real.log 2) ^ 2 *
          ∑ j ∈ Finset.Icc 3 N, (1 / Real.log ((j - 1 : ℕ) : ℝ) - 1 / Real.log (j : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => hg_bound j (Finset.mem_Icc.mp hj).1
      have hN_eq : N = (N - 2) + 2 := by omega
      have htel : ∑ j ∈ Finset.Icc 3 N,
          (1 / Real.log ((j - 1 : ℕ) : ℝ) - 1 / Real.log (j : ℝ)) =
          1 / Real.log 2 - 1 / Real.log (N : ℝ) := by
        conv_lhs => rw [hN_eq]
        rw [telescope_inv_log (N - 2), ← hN_eq]
      rw [htel] at hsum_le
      have hlogN_pos : 0 < Real.log (N : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < N by omega))
      have hinvN_nn : 0 ≤ 1 / Real.log (N : ℝ) := by positivity
      have hbound2 : 2 * (Real.log 2) ^ 2 * (1 / Real.log 2 - 1 / Real.log (N : ℝ)) ≤
          2 * Real.log 2 := by
        have hcalc : 2 * (Real.log 2) ^ 2 * (1 / Real.log 2) = 2 * Real.log 2 := by
          field_simp [ne_of_gt hlog2_pos]
        nlinarith [sq_pos_of_pos hlog2_pos]
      linarith
  exact ⟨⨆ N, S N, tendsto_atTop_ciSup hS_mono hS_bdd⟩
