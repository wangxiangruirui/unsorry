import Mathlib

open Filter Topology

theorem putnam_1994_a1 (a : ℕ → ℝ)
    (ha : ∀ n ≥ 1, 0 < a n ∧ a n ≤ a (2 * n) + a (2 * n + 1)) :
    Tendsto (fun N : ℕ => ∑ n : Set.Icc 1 N, a n) atTop atTop := by
  let D : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (2 ^ k), a (2 ^ k + j)
  let F : ℕ → ℝ := fun N => ∑ n ∈ Finset.Icc 1 N, a n
  have hpair : ∀ m r : ℕ,
      (∑ j ∈ Finset.range r, (a (2 * (m + j)) + a (2 * (m + j) + 1))) =
      ∑ j ∈ Finset.range (2 * r), a (2 * m + j) := by
    intro m r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have hr2 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [hr2, Finset.sum_range_succ, Finset.sum_range_succ]
      have e1 : 2 * (m + r) = 2 * m + 2 * r := by omega
      have e2 : 2 * (m + r) + 1 = 2 * m + (2 * r + 1) := by omega
      rw [e2, e1]
      ring
  have hD_step : ∀ k : ℕ, D k ≤ D (k + 1) := by
    intro k
    have hle : D k ≤ ∑ j ∈ Finset.range (2 ^ k),
        (a (2 * (2 ^ k + j)) + a (2 * (2 ^ k + j) + 1)) := by
      apply Finset.sum_le_sum
      intro j _
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      exact (ha (2 ^ k + j) (by omega)).2
    have heq : (∑ j ∈ Finset.range (2 ^ k),
        (a (2 * (2 ^ k + j)) + a (2 * (2 ^ k + j) + 1))) = D (k + 1) := by
      rw [hpair (2 ^ k) (2 ^ k)]
      have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      dsimp only [D]
      rw [hpow]
    linarith
  have hD : ∀ k : ℕ, a 1 ≤ D k := by
    intro k
    induction k with
    | zero =>
      dsimp only [D]
      simp
    | succ k ih =>
      exact le_trans ih (hD_step k)
  have hF_step : ∀ k : ℕ, (k : ℝ) * a 1 ≤ F (2 ^ k - 1) := by
    intro k
    induction k with
    | zero =>
      dsimp only [F]
      simp
    | succ k ih =>
      have hunion : Finset.Icc 1 (2 ^ (k + 1) - 1) =
          Finset.Icc 1 (2 ^ k - 1) ∪ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (2 ^ k - 1)) (Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
        refine Finset.disjoint_left.mpr fun n h1 h2 => ?_
        rw [Finset.mem_Icc] at h1
        rw [Finset.mem_Ico] at h2
        have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        omega
      have hIco : (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), a n) = D k := by
        symm
        refine Finset.sum_bij (fun j _ => 2 ^ k + j) ?_ ?_ ?_ ?_
        · intro j hj
          dsimp only
          rw [Finset.mem_range] at hj
          rw [Finset.mem_Ico]
          have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
          omega
        · intro j₁ _ j₂ _ h
          dsimp only at h
          omega
        · intro b hb
          rw [Finset.mem_Ico] at hb
          have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
          exact ⟨b - 2 ^ k, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro _ _
          rfl
      have hsplit : F (2 ^ (k + 1) - 1) = F (2 ^ k - 1) + D k := by
        dsimp only [F]
        rw [hunion, Finset.sum_union hdisj, hIco]
      have hDk : a 1 ≤ D k := hD k
      push_cast
      linarith
  have hF_mono : ∀ M N : ℕ, M ≤ N → F M ≤ F N := by
    intro M N hMN
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [Finset.mem_Icc] at hn ⊢
      omega
    · intro n hn _
      exact le_of_lt (ha n (Finset.mem_Icc.mp hn).1).1
  have hF_eq : ∀ N : ℕ, (∑ n : Set.Icc 1 N, a n) = F N := by
    intro N
    refine Finset.sum_bij (fun (x : Set.Icc 1 N) _ => (x : ℕ)) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_Icc.mpr x.2
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro b hb
      exact ⟨⟨b, Finset.mem_Icc.mp hb⟩, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have ha1 : 0 < a 1 := (ha 1 (le_refl 1)).1
  obtain ⟨k, hk⟩ := exists_nat_gt (B / a 1)
  have hBk : B < (k : ℝ) * a 1 := by
    have h := mul_lt_mul_of_pos_right hk ha1
    rwa [div_mul_cancel₀ B (ne_of_gt ha1)] at h
  refine ⟨2 ^ k - 1, fun N hN => ?_⟩
  rw [hF_eq N]
  exact le_trans (le_of_lt hBk) (le_trans (hF_step k) (hF_mono (2 ^ k - 1) N hN))
