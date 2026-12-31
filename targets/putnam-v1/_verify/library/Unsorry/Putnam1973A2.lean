import Mathlib

open Nat Set MeasureTheory Topology Filter
abbrev putnam_1973_a2_solution : Prop := True

theorem putnam_1973_a2 (L : List ℝ)
(hL : L.length = 8 ∧ ∀ i : Fin L.length, L[i] = 1 ∨ L[i] = -1)
(pluses : ℕ)
(hpluses : pluses = {i : Fin L.length | L[i] = 1}.ncard)
(S : ℕ → ℝ)
(hS : S = fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 n, L[i % 8]/i)
: (pluses = 4 → ∃ l : ℝ, Tendsto S atTop (𝓝 l)) ∧ (putnam_1973_a2_solution ↔ ((∃ l : ℝ, Tendsto S atTop (𝓝 l)) → pluses = 4)) := by
  let a : ℕ → ℝ := fun k => L[k % 8]'(by omega)
  have ha_pm : ∀ k : ℕ, a k = 1 ∨ a k = -1 := fun k => hL.2 ⟨k % 8, by omega⟩
  have ha_abs : ∀ k : ℕ, |a k| = 1 := by
    intro k
    rcases ha_pm k with h | h <;> simp [h]
  have ha_mod : ∀ m r : ℕ, a (8 * m + r) = a r := by
    intro m r
    dsimp only [a]
    congr 1
    omega
  have hS_eq : ∀ n : ℕ, S n = ∑ i ∈ Finset.Icc 1 n, a i / (i : ℝ) := by
    intro n
    rw [hS]
  let A : ℝ := ∑ r ∈ Finset.Icc 1 8, a r
  have hA_eq : A = 2 * (pluses : ℝ) - 8 := by
    have hbij : A = ∑ i : Fin L.length, L[i] := by
      dsimp only [A]
      refine Finset.sum_bij (fun r _ => (⟨r % 8, by omega⟩ : Fin L.length)) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_univ _
      · intro r1 hr1 r2 hr2 heq
        simp only [Finset.mem_Icc] at hr1 hr2
        have hval : r1 % 8 = r2 % 8 := congrArg Fin.val heq
        omega
      · intro i _
        by_cases hi0 : i.val = 0
        · refine ⟨8, by simp, ?_⟩
          ext; dsimp; omega
        · refine ⟨i.val, ?_, ?_⟩
          · simp only [Finset.mem_Icc]; omega
          · ext; dsimp; omega
      · intro r _; rfl
    rw [hbij]
    classical
    let P : Finset (Fin L.length) := Finset.univ.filter (fun i : Fin L.length => L[i] = 1)
    let N : Finset (Fin L.length) := Finset.univ.filter (fun i : Fin L.length => ¬ L[i] = 1)
    have hPcard : pluses = P.card := by
      rw [hpluses]
      have hset : {i : Fin L.length | L[i] = 1} = (P : Set (Fin L.length)) := by
        ext i; simp [P]
      rw [hset, Set.ncard_coe_finset]
    have hcard_add : P.card + N.card = 8 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L.length)))
        (p := fun i : Fin L.length => L[i] = 1)
      simp only [Finset.card_univ, Fintype.card_fin, hL.1] at h
      exact h
    have hsplit : ∑ i : Fin L.length, L[i] = (∑ i ∈ P, L[i]) + ∑ i ∈ N, L[i] :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin L.length => L[i] = 1)
        (fun i => L[i])).symm
    have hsumP : ∑ i ∈ P, L[i] = (P.card : ℝ) := by
      have h1 : ∀ i ∈ P, L[i] = 1 := fun i hi => (Finset.mem_filter.mp hi).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsumN : ∑ i ∈ N, L[i] = -(N.card : ℝ) := by
      have h1 : ∀ i ∈ N, L[i] = -1 := by
        intro i hi
        have hne : L[i] ≠ 1 := (Finset.mem_filter.mp hi).2
        exact (hL.2 i).resolve_left hne
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsplit, hsumP, hsumN, hPcard]
    have hcast : (P.card : ℝ) + (N.card : ℝ) = 8 := by exact_mod_cast hcard_add
    linarith
  let B : ℕ → ℝ := fun m => ∑ r ∈ Finset.Icc 1 8, a r / (8 * m + r : ℝ)
  let D : ℕ → ℝ := fun m => ∑ r ∈ Finset.Icc 1 8, a r * (1 / (8 * m + r : ℝ) - 1 / (8 * m + 8 : ℝ))
  have hBD : ∀ m : ℕ, B m = (A / 8) * (1 / (m + 1 : ℝ)) + D m := by
    intro m
    dsimp only [B, D, A]
    rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
    have h8m : (8 * (m : ℝ) + 8) ≠ 0 := by positivity
    field_simp [hm1, h8m]
    ring
  have hD_bound : ∀ m : ℕ, ‖D m‖ ≤ 64 * (1 / ((m + 1 : ℝ) ^ 2)) := by
    intro m
    rw [Real.norm_eq_abs]
    dsimp only [D]
    have h1 : |∑ r ∈ Finset.Icc 1 8, a r * (1 / (8 * m + r : ℝ) - 1 / (8 * m + 8 : ℝ))| ≤
        ∑ r ∈ Finset.Icc 1 8, |a r * (1 / (8 * m + r : ℝ) - 1 / (8 * m + 8 : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ r ∈ Finset.Icc 1 8, |a r * (1 / (8 * m + r : ℝ) - 1 / (8 * m + 8 : ℝ))| ≤
        ∑ _r ∈ Finset.Icc 1 8, (8 : ℝ) / ((m + 1 : ℝ) ^ 2) := by
      apply Finset.sum_le_sum
      intro r hr
      simp only [Finset.mem_Icc] at hr
      rw [abs_mul, ha_abs r, one_mul]
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
      have hr8 : (r : ℝ) ≤ 8 := by exact_mod_cast hr.2
      have hpos1 : (0 : ℝ) < 8 * (m : ℝ) + (r : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < 8 * (m : ℝ) + 8 := by positivity
      have hsub : 1 / (8 * (m : ℝ) + (r : ℝ)) - 1 / (8 * (m : ℝ) + 8) =
          (8 - (r : ℝ)) / ((8 * (m : ℝ) + (r : ℝ)) * (8 * (m : ℝ) + 8)) := by
        field_simp [hpos1.ne', hpos2.ne']
        ring
      rw [hsub, abs_of_nonneg (div_nonneg (by linarith) (mul_nonneg hpos1.le hpos2.le))]
      rw [div_le_div_iff₀ (mul_pos hpos1 hpos2) (by positivity)]
      nlinarith
    have hcard8 : (Finset.Icc 1 8).card = 8 := by decide
    rw [Finset.sum_const, hcard8, nsmul_eq_mul] at h2
    have hmul64 : ((8 : ℕ) : ℝ) * (8 / ((m + 1 : ℝ) ^ 2)) = 64 * (1 / ((m + 1 : ℝ) ^ 2)) := by
      push_cast; ring
    linarith
  have hD_summ : Summable D := by
    have hp2 : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have hshift : Summable (fun m : ℕ => 64 * (1 / ((m + 1 : ℝ) ^ 2))) := by
      have hs := (hp2.comp_injective Nat.succ_injective).mul_left 64
      convert hs using 1
      ext m
      simp only [Function.comp_apply, Nat.cast_succ]
    exact Summable.of_norm_bounded hshift hD_bound
  have hD_tendsto : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, D m) atTop (𝓝 (∑' m, D m)) :=
    hD_summ.hasSum.tendsto_sum_nat
  have hS_blocks : ∀ M : ℕ, S (8 * M) = ∑ m ∈ Finset.range M, B m := by
    intro M
    induction M with
    | zero =>
      rw [hS_eq]
      simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, hS_eq, hS_eq]
      have hunion : Finset.Icc 1 (8 * (k + 1)) = Finset.Icc 1 (8 * k) ∪ Finset.Icc (8 * k + 1) (8 * (k + 1)) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (8 * k)) (Finset.Icc (8 * k + 1) (8 * (k + 1))) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_Icc] at hi1 hi2
        omega
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      dsimp only [B]
      refine (Finset.sum_bij (fun r _ => 8 * k + r) ?_ ?_ ?_ ?_).symm
      · intro r hr
        simp only [Finset.mem_Icc] at hr ⊢
        omega
      · intro r1 _ r2 _ heq; dsimp at heq; omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        refine ⟨i - 8 * k, ?_, ?_⟩
        · simp only [Finset.mem_Icc]; omega
        · dsimp; omega
      · intro r _
        rw [ha_mod k r]
        push_cast
        rfl
  have hS_rem_tendsto : Tendsto (fun n : ℕ => S n - S (8 * (n / 8))) atTop (𝓝 0) := by
    have hrem_bd : ∀ n : ℕ, ‖S n - S (8 * (n / 8))‖ ≤ 8 / (8 * ((n / 8 : ℕ) : ℝ) + 1) := by
      intro n
      rw [Real.norm_eq_abs, hS_eq, hS_eq]
      let M := n / 8
      have hle : 8 * M ≤ n := Nat.mul_div_le n 8
      have hlt : n < 8 * M + 8 := by dsimp only [M]; omega
      have hunion : Finset.Icc 1 n = Finset.Icc 1 (8 * M) ∪ Finset.Icc (8 * M + 1) n := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (8 * M)) (Finset.Icc (8 * M + 1) n) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_Icc] at hi1 hi2
        omega
      have hsub : (∑ i ∈ Finset.Icc 1 n, a i / (i : ℝ)) -
          (∑ i ∈ Finset.Icc 1 (8 * M), a i / (i : ℝ)) =
          ∑ i ∈ Finset.Icc (8 * M + 1) n, a i / (i : ℝ) := by
        rw [hunion, Finset.sum_union hdisj]
        ring
      change |(∑ i ∈ Finset.Icc 1 n, a i / (i : ℝ)) -
          (∑ i ∈ Finset.Icc 1 (8 * M), a i / (i : ℝ))| ≤ 8 / (8 * (M : ℝ) + 1)
      rw [hsub]
      calc |∑ i ∈ Finset.Icc (8 * M + 1) n, a i / (i : ℝ)|
          ≤ ∑ i ∈ Finset.Icc (8 * M + 1) n, |a i / (i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Icc (8 * M + 1) n, 1 / (8 * (M : ℝ) + 1) := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [Finset.mem_Icc] at hi
            have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
            rw [abs_div, ha_abs i, abs_of_pos hi_pos]
            have hi_ge : 8 * (M : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hi.1
            exact one_div_le_one_div_of_le (by positivity) hi_ge
        _ = ((Finset.Icc (8 * M + 1) n).card : ℝ) * (1 / (8 * (M : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 8 * (1 / (8 * (M : ℝ) + 1)) := by
            have hcard : ((Finset.Icc (8 * M + 1) n).card : ℝ) ≤ 8 := by
              have hc : (Finset.Icc (8 * M + 1) n).card ≤ 8 := by
                rw [Nat.card_Icc]; omega
              exact_mod_cast hc
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 8 / (8 * (M : ℝ) + 1) := by ring
    have hdiv8_top : Tendsto (fun n : ℕ => n / 8) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨8 * b, fun n hn => by omega⟩
    have hbound_zero : Tendsto (fun M : ℕ => 8 / (8 * (M : ℝ) + 1)) atTop (𝓝 0) := by
      have hden : Tendsto (fun M : ℕ => 8 * (M : ℝ) + 1) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div_atTop hden
    exact squeeze_zero_norm hrem_bd (hbound_zero.comp hdiv8_top)
  constructor
  · intro hpl
    have hA0 : A = 0 := by rw [hA_eq, hpl]; norm_num
    have hS8 : ∀ M : ℕ, S (8 * M) = ∑ m ∈ Finset.range M, D m := by
      intro M
      rw [hS_blocks M]
      apply Finset.sum_congr rfl
      intro m _
      rw [hBD m, hA0]
      ring
    have hdiv8_top : Tendsto (fun n : ℕ => n / 8) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨8 * b, fun n hn => by omega⟩
    have hmain : Tendsto (fun n : ℕ => S (8 * (n / 8))) atTop (𝓝 (∑' m, D m)) := by
      have h1 : Tendsto (fun M : ℕ => S (8 * M)) atTop (𝓝 (∑' m, D m)) := by
        simpa only [hS8] using hD_tendsto
      exact h1.comp hdiv8_top
    refine ⟨∑' m, D m, ?_⟩
    have hadd := hmain.add hS_rem_tendsto
    simpa [add_zero] using hadd
  · simp only [putnam_1973_a2_solution, true_iff]
    rintro ⟨l, hl⟩
    by_contra hne4
    have hAne : A ≠ 0 := by
      rw [hA_eq]
      intro h0
      have hreal : (pluses : ℝ) = 4 := by linarith
      have : pluses = 4 := by exact_mod_cast hreal
      exact hne4 this
    have hmul8_top : Tendsto (fun M : ℕ => 8 * M) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b, fun M hM => by omega⟩
    have hl8 : Tendsto (fun M : ℕ => S (8 * M)) atTop (𝓝 l) := hl.comp hmul8_top
    have hS8_exp : ∀ M : ℕ, S (8 * M) =
        (A / 8) * (∑ m ∈ Finset.range M, 1 / (m + 1 : ℝ)) + ∑ m ∈ Finset.range M, D m := by
      intro M
      rw [hS_blocks M]
      simp_rw [hBD]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hH_eq : ∀ M : ℕ, ∑ m ∈ Finset.range M, 1 / (m + 1 : ℝ) =
        (8 / A) * (S (8 * M) - ∑ m ∈ Finset.range M, D m) := by
      intro M
      rw [hS8_exp M]
      field_simp [hAne]
      ring
    have hH_tendsto : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, 1 / (m + 1 : ℝ))
        atTop (𝓝 ((8 / A) * (l - ∑' m, D m))) := by
      simp_rw [hH_eq]
      exact (hl8.sub hD_tendsto).const_mul (8 / A)
    have hH_bdd : ∃ K : ℝ, ∀ M : ℕ, ∑ m ∈ Finset.range M, 1 / (m + 1 : ℝ) ≤ K := by
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hH_tendsto 1 one_pos
      let L0 : ℝ := (8 / A) * (l - ∑' m, D m)
      refine ⟨max (L0 + 1) (∑ m ∈ Finset.range N0, 1 / (m + 1 : ℝ)), fun M => ?_⟩
      by_cases hM : M < N0
      · apply le_trans _ (le_max_right _ _)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        · intro x _ _; positivity
      · have hdist := hN0 M (not_lt.mp hM)
        rw [Real.dist_eq] at hdist
        have hle : ∑ m ∈ Finset.range M, 1 / (m + 1 : ℝ) ≤ L0 + 1 := by
          linarith [(abs_lt.mp hdist).2]
        exact hle.trans (le_max_left _ _)
    obtain ⟨K, hK⟩ := hH_bdd
    have hsumm_shift : Summable (fun m : ℕ => 1 / (m + 1 : ℝ)) :=
      summable_of_sum_range_le (fun m => by positivity) hK
    have hsumm_harm : Summable (fun n : ℕ => 1 / (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      simpa using hsumm_shift
    exact Real.not_summable_one_div_natCast hsumm_harm
