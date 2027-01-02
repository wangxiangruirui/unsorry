import Mathlib

private lemma exists_subset_in_interval {α : Type*} [DecidableEq α] (A : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ A, f i ≤ 2) (x₀ r : ℝ) (hlo : x₀ ≤ r) (hhi : r ≤ x₀ + ∑ i ∈ A, f i) :
    ∃ A' ⊆ A, r ≤ x₀ + ∑ i ∈ A', f i ∧ x₀ + ∑ i ∈ A', f i ≤ r + 2 := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩ <;> simp at hhi ⊢ <;> linarith
  | @insert a A' ha ih =>
    rw [Finset.sum_insert ha] at hhi
    by_cases hA' : r ≤ x₀ + ∑ i ∈ A', f i
    · obtain ⟨S, hS_sub, hS1, hS2⟩ :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) hA'
      exact ⟨S, Finset.Subset.trans hS_sub (Finset.subset_insert a A'), hS1, hS2⟩
    · have hfa : f a ≤ 2 := hf a (Finset.mem_insert_self a A')
      refine ⟨insert a A', Finset.Subset.refl _, ?_, ?_⟩
      · rw [Finset.sum_insert ha]; linarith
      · rw [Finset.sum_insert ha]; linarith

theorem imosl_2019_c2 (n : ℕ) (blocks : Fin n → ℝ) (h1 : ∀ i, blocks i ≥ 1)
    (h2 : ∑ i, blocks i = 2 * n) :
    ∀ r : ℝ, 0 ≤ r ∧ r ≤ 2 * n - 2 →
      ∃ (s : Finset (Fin n)), (∑ i ∈ s, blocks i) ≥ r ∧ (∑ i ∈ s, blocks i) ≤ r + 2 := by
  classical
  intro r ⟨hr0, hr_hi⟩
  let A : Finset (Fin n) := Finset.univ.filter (fun i => blocks i ≤ 2)
  let B : Finset (Fin n) := Finset.univ.filter (fun i => ¬ blocks i ≤ 2)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    exact (Finset.mem_filter.mp hiB).2 (Finset.mem_filter.mp hiA).2
  have hunion : A ∪ B = Finset.univ := by
    ext i
    by_cases h : blocks i ≤ 2
    · simp [A, B, h]
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
      exact Or.inr h
  have hcard : A.card + B.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hsum_all : (∑ i ∈ A, blocks i) + (∑ i ∈ B, blocks i) = 2 * (n : ℝ) := by
    rw [← Finset.sum_union hdisj, hunion]
    exact h2
  have hSA_ge : (A.card : ℝ) ≤ ∑ i ∈ A, blocks i := by
    have : (∑ _i ∈ A, (1 : ℝ)) ≤ ∑ i ∈ A, blocks i :=
      Finset.sum_le_sum (fun i _ => h1 i)
    simpa using this
  have hA_le2 : ∀ i ∈ A, blocks i ≤ 2 := fun i hi => (Finset.mem_filter.mp hi).2
  have hb_le : ∀ j ∈ B, blocks j ≤ (∑ i ∈ A, blocks i) + 2 := by
    intro j hj
    have hsplit : (∑ i ∈ B, blocks i) = blocks j + ∑ i ∈ B.erase j, blocks i :=
      (Finset.add_sum_erase B blocks hj).symm
    have hB_erase : 2 * ((B.erase j).card : ℝ) ≤ ∑ i ∈ B.erase j, blocks i := by
      have : (∑ _i ∈ B.erase j, (2 : ℝ)) ≤ ∑ i ∈ B.erase j, blocks i := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hiB := (Finset.mem_erase.mp hi).2
        linarith [(Finset.mem_filter.mp hiB).2]
      simpa [mul_comm] using this
    have hcard_erase : ((B.erase j).card : ℝ) = (B.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hj]
      have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨j, hj⟩
      rw [Nat.cast_sub hBpos, Nat.cast_one]
    have hcard_real : (A.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard
    linarith
  let cand : Finset (Finset (Fin n)) := B.powerset.filter (fun T => ∑ i ∈ T, blocks i ≤ r)
  have hcand_ne : cand.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset B), ?_⟩⟩
    simpa using hr0
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image cand (fun T => ∑ i ∈ T, blocks i) hcand_ne
  have hT_sub : T ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hT_mem).1
  have hT_le : (∑ i ∈ T, blocks i) ≤ r := (Finset.mem_filter.mp hT_mem).2
  by_cases hTB : T = B
  · subst hTB
    obtain ⟨A', hA'_sub, hlo, hhi⟩ := exists_subset_in_interval A blocks hA_le2
      (∑ i ∈ B, blocks i) r hT_le (by linarith)
    have hdisjBA' : Disjoint B A' := Disjoint.mono_right hA'_sub hdisj.symm
    refine ⟨B ∪ A', ?_, ?_⟩
    · rw [Finset.sum_union hdisjBA']; linarith
    · rw [Finset.sum_union hdisjBA']; linarith
  · have hss : T ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hT_sub, hTB⟩
    obtain ⟨j, hjB, hjT⟩ := Finset.exists_of_ssubset hss
    have hgt : r < ∑ i ∈ insert j T, blocks i := by
      by_contra hle
      have hle' : ∑ i ∈ insert j T, blocks i ≤ r := not_lt.mp hle
      have hins_mem : insert j T ∈ cand :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hjB hT_sub), hle'⟩
      have hmax := hT_max (insert j T) hins_mem
      rw [Finset.sum_insert hjT] at hmax
      linarith [h1 j]
    by_cases hle2 : ∑ i ∈ insert j T, blocks i ≤ r + 2
    · exact ⟨insert j T, le_of_lt hgt, hle2⟩
    · have hhi : r ≤ (∑ i ∈ T, blocks i) + ∑ i ∈ A, blocks i := by
        rw [Finset.sum_insert hjT] at hle2
        linarith [hb_le j hjB]
      obtain ⟨A', hA'_sub, hlo, hhi'⟩ := exists_subset_in_interval A blocks hA_le2
        (∑ i ∈ T, blocks i) r hT_le hhi
      have hdisjTA' : Disjoint T A' := Disjoint.mono hT_sub hA'_sub hdisj.symm
      refine ⟨T ∪ A', ?_, ?_⟩
      · rw [Finset.sum_union hdisjTA']; linarith
      · rw [Finset.sum_union hdisjTA']; linarith
