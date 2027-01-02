import Mathlib

open Topology Filter
abbrev putnam_1992_a2_solution : ℝ := 1992

private lemma iteratedDeriv_one_add_rpow (α : ℝ) (n : ℕ) :
    ∀ x : ℝ, -1 < x →
      iteratedDeriv n (fun t : ℝ => (1 + t) ^ α) x =
        (∏ k ∈ Finset.range n, (α - (k : ℝ))) * (1 + x) ^ (α - (n : ℝ)) := by
  induction n with
  | zero =>
    intro x _
    simp
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun t : ℝ => (1 + t) ^ α) =ᶠ[𝓝 x]
        fun t : ℝ => (∏ k ∈ Finset.range n, (α - (k : ℝ))) * (1 + t) ^ (α - (n : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact ih t ht
    rw [hev.deriv_eq]
    have h1x : 1 + x ≠ 0 := by linarith
    have hbase : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have hrpow : HasDerivAt (fun t : ℝ => (1 + t) ^ (α - (n : ℝ)))
        (1 * (α - (n : ℝ)) * (1 + x) ^ (α - (n : ℝ) - 1)) x :=
      hbase.rpow_const (Or.inl h1x)
    have hmul := hrpow.const_mul (∏ k ∈ Finset.range n, (α - (k : ℝ)))
    rw [hmul.deriv, Finset.prod_range_succ, Nat.cast_succ]
    have hexp : α - ((n : ℝ) + 1) = α - (n : ℝ) - 1 := by ring
    rw [hexp]
    ring

private lemma hasDerivAt_prod_add_nat (s : Finset ℕ) (y : ℝ) (hne : ∀ k ∈ s, y + (k : ℝ) ≠ 0) :
    HasDerivAt (fun u : ℝ => ∏ k ∈ s, (u + (k : ℝ)))
      ((∏ k ∈ s, (y + (k : ℝ))) * ∑ k ∈ s, 1 / (y + (k : ℝ))) y := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const y (1 : ℝ)
  | insert a s ha ih =>
    have hfun : (fun u : ℝ => ∏ k ∈ insert a s, (u + (k : ℝ))) =
        fun u : ℝ => (u + (a : ℝ)) * ∏ k ∈ s, (u + (k : ℝ)) := by
      funext u; exact Finset.prod_insert ha
    rw [hfun]
    have ha_ne : y + (a : ℝ) ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hs_ne : ∀ k ∈ s, y + (k : ℝ) ≠ 0 := fun k hk => hne k (Finset.mem_insert_of_mem hk)
    have hd1 : HasDerivAt (fun u : ℝ => u + (a : ℝ)) 1 y := by
      simpa using (hasDerivAt_id y).add_const (a : ℝ)
    have hd2 := ih hs_ne
    convert hd1.mul hd2 using 1
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    field_simp [ha_ne]

private lemma prod_Icc_one_eq_factorial (m : ℕ) :
    (∏ k ∈ Finset.Icc 1 m, (k : ℝ)) = (Nat.factorial m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.prod_insert hnotmem, ih, Nat.factorial_succ]
    push_cast
    ring

theorem putnam_1992_a2 (C : ℝ → ℝ)
(hC : C = fun α ↦ taylorCoeffWithin (fun x ↦ (1 + x) ^ α) 1992 Set.univ 0)
: (∫ y in (0)..1, C (-y - 1) * ∑ k ∈ Finset.Icc (1 : ℕ) 1992, 1 / (y + k) = putnam_1992_a2_solution) := by
  have hC_eval : ∀ y : ℝ, C (-y - 1) =
      ((Nat.factorial 1992 : ℝ)⁻¹) * ∏ k ∈ Finset.Icc (1 : ℕ) 1992, (y + (k : ℝ)) := by
    intro y
    rw [hC]
    dsimp only [taylorCoeffWithin]
    rw [smul_eq_mul, iteratedDerivWithin_univ, iteratedDeriv_one_add_rpow (-y - 1) 1992 0 (by norm_num)]
    rw [add_zero, Real.one_rpow, mul_one]
    apply congrArg (((Nat.factorial 1992 : ℝ)⁻¹) * ·)
    have hneg : (∏ k ∈ Finset.range 1992, (-y - 1 - (k : ℝ))) =
        (∏ k ∈ Finset.range 1992, (-(y + ((k + 1 : ℕ) : ℝ)))) := by
      apply Finset.prod_congr rfl
      intro k _
      push_cast; ring
    rw [hneg, Finset.prod_neg, Finset.card_range]
    have hpow : (-1 : ℝ) ^ 1992 = 1 := by
      rw [show (1992 : ℕ) = 2 * 996 by rfl, pow_mul]
      norm_num
    rw [hpow, one_mul]
    refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro k _; rfl
  let G : ℝ → ℝ := fun y => ((Nat.factorial 1992 : ℝ)⁻¹) * ∏ k ∈ Finset.Icc (1 : ℕ) 1992, (y + (k : ℝ))
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (C (-y - 1) * ∑ k ∈ Finset.Icc (1 : ℕ) 1992, 1 / (y + (k : ℝ))) y := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    have hne : ∀ k ∈ Finset.Icc (1 : ℕ) 1992, y + (k : ℝ) ≠ 0 := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      linarith [hy.1]
    have hd := (hasDerivAt_prod_add_nat (Finset.Icc 1 1992) y hne).const_mul ((Nat.factorial 1992 : ℝ)⁻¹)
    convert hd using 1
    rw [hC_eval y]
    ring
  have hcont : ContinuousOn (fun y : ℝ => C (-y - 1) * ∑ k ∈ Finset.Icc (1 : ℕ) 1992, 1 / (y + (k : ℝ)))
      (Set.uIcc 0 1) := by
    have hC_cont : Continuous (fun y : ℝ => C (-y - 1)) := by
      have : (fun y : ℝ => C (-y - 1)) = G := funext hC_eval
      rw [this]
      exact continuous_const.mul (continuous_finset_prod _ fun k _ => continuous_id.add continuous_const)
    refine hC_cont.continuousOn.mul ?_
    refine continuousOn_finset_sum _ fun k hk => ?_
    refine continuousOn_const.div (continuousOn_id.add continuousOn_const) ?_
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    linarith [hy.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hfact_ne : (Nat.factorial 1992 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 1992)
  have hG0 : G 0 = 1 := by
    dsimp only [G]
    have h0 : (∏ k ∈ Finset.Icc (1 : ℕ) 1992, ((0 : ℝ) + (k : ℝ))) = (Nat.factorial 1992 : ℝ) := by
      simp only [zero_add]
      exact prod_Icc_one_eq_factorial 1992
    rw [h0, inv_mul_cancel₀ hfact_ne]
  have hG1 : G 1 = 1993 := by
    dsimp only [G]
    have h1 : (∏ k ∈ Finset.Icc (1 : ℕ) 1992, ((1 : ℝ) + (k : ℝ))) = (Nat.factorial 1993 : ℝ) := by
      have hshift : (∏ k ∈ Finset.Icc (1 : ℕ) 1992, ((1 : ℝ) + (k : ℝ))) =
          ∏ j ∈ Finset.Icc (2 : ℕ) 1993, (j : ℝ) := by
        refine Finset.prod_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ _ k₂ _ heq; dsimp only at heq; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_Icc.mpr (by omega), by dsimp only; omega⟩
        · intro k _; push_cast; ring
      rw [hshift]
      have hsplit : Finset.Icc (1 : ℕ) 1993 = insert 1 (Finset.Icc 2 1993) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 1993 := by simp only [Finset.mem_Icc]; omega
      have h1993 := prod_Icc_one_eq_factorial 1993
      rw [hsplit, Finset.prod_insert hnotmem, Nat.cast_one, one_mul] at h1993
      exact h1993
    have h1993_fac : (Nat.factorial 1993 : ℝ) = 1993 * (Nat.factorial 1992 : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [h1, h1993_fac]
    field_simp [hfact_ne]
  rw [hG1, hG0]
  norm_num [putnam_1992_a2_solution]
