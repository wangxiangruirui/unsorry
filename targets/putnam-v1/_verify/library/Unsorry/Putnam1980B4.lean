import Mathlib

theorem putnam_1980_b4 {T : Type}
(X : Finset T)
(A : Fin 1066 → Finset T)
(hX : X.card ≥ 10)
(hA : ∀ i : Fin 1066, A i ⊆ X ∧ (A i).card > ((1 : ℚ)/2) * X.card)
: ∃ Y : Finset T, Y ⊆ X ∧ Y.card = 10 ∧ ∀ i : Fin 1066, ∃ y ∈ Y, y ∈ A i := by
  classical
  have hA2 : ∀ i : Fin 1066, X.card < 2 * (A i).card := by
    intro i
    have hq : ((X.card : ℚ)) < 2 * ((A i).card : ℚ) := by linarith [(hA i).2]
    exact_mod_cast hq
  have hstep : ∀ S : Finset (Fin 1066), S.Nonempty →
      ∃ x ∈ X, 2 * (S.filter fun i => x ∉ A i).card < S.card := by
    intro S hS
    have hdouble :
        ∑ x ∈ X, (S.filter fun i => x ∈ A i).card = ∑ i ∈ S, (A i).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hA i).1]
    have hsum_gt : ∑ _x ∈ X, S.card < ∑ x ∈ X, 2 * (S.filter fun i => x ∈ A i).card := by
      rw [← Finset.mul_sum, hdouble, Finset.sum_const, smul_eq_mul, Finset.mul_sum]
      calc
        X.card * S.card = ∑ _i ∈ S, X.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ < ∑ i ∈ S, 2 * (A i).card := Finset.sum_lt_sum_of_nonempty hS fun i _ => hA2 i
    obtain ⟨x, hx, hxt⟩ := Finset.exists_lt_of_sum_lt hsum_gt
    refine ⟨x, hx, ?_⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun i => x ∈ A i)
    omega
  have hind : ∀ k : ℕ, ∀ S : Finset (Fin 1066), S.card ≤ 2 ^ (k + 1) - 2 →
      ∃ Y : Finset T, Y ⊆ X ∧ Y.card ≤ k ∧ ∀ i ∈ S, ∃ y ∈ Y, y ∈ A i := by
    intro k
    induction k with
    | zero =>
      intro S hS
      have h0 : S.card = 0 := by omega
      refine ⟨∅, Finset.empty_subset _, le_rfl, fun i hi => ?_⟩
      exact absurd hi (by rw [Finset.card_eq_zero.mp h0]; simp)
    | succ k ih =>
      intro S hS
      by_cases hne : S.Nonempty
      · obtain ⟨x, hx, hxcard⟩ := hstep S hne
        set S' := S.filter fun i => x ∉ A i
        have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
        have hS' : S'.card ≤ 2 ^ (k + 1) - 2 := by omega
        obtain ⟨Y', hY'sub, hY'card, hY'hit⟩ := ih S' hS'
        refine ⟨insert x Y', Finset.insert_subset hx hY'sub, ?_, ?_⟩
        · exact le_trans (Finset.card_insert_le x Y') (by omega)
        · intro i hi
          by_cases hxi : x ∈ A i
          · exact ⟨x, Finset.mem_insert_self x Y', hxi⟩
          · obtain ⟨y, hy, hyA⟩ := hY'hit i (Finset.mem_filter.mpr ⟨hi, hxi⟩)
            exact ⟨y, Finset.mem_insert_of_mem hy, hyA⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp⟩
  have huniv : (Finset.univ : Finset (Fin 1066)).card ≤ 2 ^ (10 + 1) - 2 := by
    simp
  obtain ⟨Y₀, hY₀sub, hY₀card, hY₀hit⟩ := hind 10 Finset.univ huniv
  have hsd : (X \ Y₀).card + Y₀.card = X.card := Finset.card_sdiff_add_card_eq_card hY₀sub
  obtain ⟨Z, hZsub, hZcard⟩ :=
    Finset.exists_subset_card_eq (show 10 - Y₀.card ≤ (X \ Y₀).card by omega)
  have hdisj : Disjoint Y₀ Z := Disjoint.mono_right hZsub Finset.disjoint_sdiff
  refine ⟨Y₀ ∪ Z, Finset.union_subset hY₀sub (hZsub.trans Finset.sdiff_subset), ?_, fun i => ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hZcard]
    omega
  · obtain ⟨y, hy, hyA⟩ := hY₀hit i (Finset.mem_univ i)
    exact ⟨y, Finset.mem_union_left Z hy, hyA⟩
