import Mathlib

abbrev Position : Type := Fin 2021 ≃ Fin 2021
def Position.swapped (p : Position) (k : Fin 2021) : Fin 2021 × Fin 2021 :=
  (p ((p.symm k) - 1), p ((p.symm k) + 1))
def move (p : Position × Fin 2021) : Position × Fin 2021 :=
  (p.1.trans (Equiv.swap (p.1.swapped p.2).1 (p.1.swapped p.2).2), p.2 + 1)
def Position.nth (p : Position) (n : Fin 2021) : Position := (move^[n] (p, 0)).1

private lemma move_iterate_snd (p : Position) (m : ℕ) (hm : m < 2021) :
    (move^[m] (p, 0)).2 = ⟨m, hm⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', move, ih (Nat.lt_of_succ_lt hm)]
    apply Fin.ext
    rw [Fin.val_add]
    have h1 : (1 : Fin 2021).val = 1 := rfl
    rw [h1]
    exact Nat.mod_eq_of_lt hm

private def bbSet (m : ℕ) (q : Position) : Finset (Fin 2021) :=
  Finset.univ.filter fun i : Fin 2021 => m ≤ (q i).val ∧ m ≤ (q (i + 1)).val

private lemma bbSet_step (p : Position) (m : ℕ) (hm : m < 2021)
    (hno : ¬ ((((p.nth ⟨m, hm⟩).swapped ⟨m, hm⟩).1 < ⟨m, hm⟩ ∧
                ⟨m, hm⟩ < ((p.nth ⟨m, hm⟩).swapped ⟨m, hm⟩).2) ∨
              (((p.nth ⟨m, hm⟩).swapped ⟨m, hm⟩).2 < ⟨m, hm⟩ ∧
                ⟨m, hm⟩ < ((p.nth ⟨m, hm⟩).swapped ⟨m, hm⟩).1))) :
    (bbSet (m + 1) (move^[m + 1] (p, 0)).1).card % 2 =
      (bbSet m (move^[m] (p, 0)).1).card % 2 := by
  set k : Fin 2021 := ⟨m, hm⟩
  set q : Position := p.nth k
  have hq : (move^[m] (p, 0)).1 = q := rfl
  have hsnd : (move^[m] (p, 0)).2 = k := move_iterate_snd p m hm
  set i₀ : Fin 2021 := q.symm k
  set a : Fin 2021 := q (i₀ - 1)
  set b : Fin 2021 := q (i₀ + 1)
  set q' : Position := q.trans (Equiv.swap a b)
  have hq' : (move^[m + 1] (p, 0)).1 = q' := by
    rw [Function.iterate_succ_apply', move, hsnd]
    rfl
  rw [hq, hq']
  have hi₀_sub_ne : i₀ - 1 ≠ i₀ := by
    intro h
    have h1 : (1 : Fin 2021) = 0 := sub_eq_self.mp h
    revert h1
    decide
  have hi₀_add_ne : i₀ + 1 ≠ i₀ := by
    intro h
    have h1 : (1 : Fin 2021) = 0 := add_eq_left.mp h
    revert h1
    decide
  have ha_ne_k : a ≠ k := by
    intro h
    apply hi₀_sub_ne
    exact q.injective (by simpa [a, i₀] using h)
  have hb_ne_k : b ≠ k := by
    intro h
    apply hi₀_add_ne
    exact q.injective (by simpa [b, i₀] using h)
  have hsame : m ≤ a.val ↔ m ≤ b.val := by
    rcases lt_or_gt_of_ne ha_ne_k with ha | ha <;>
      rcases lt_or_gt_of_ne hb_ne_k with hb | hb
    · have ha' : a.val < m := ha
      have hb' : b.val < m := hb
      omega
    · exact (hno (Or.inl ⟨ha, hb⟩)).elim
    · exact (hno (Or.inr ⟨hb, ha⟩)).elim
    · have ha' : m < a.val := ha
      have hb' : m < b.val := hb
      omega
  have hq'_blue : ∀ i : Fin 2021, m ≤ (q' i).val ↔ m ≤ (q i).val := by
    intro i
    change m ≤ (Equiv.swap a b (q i)).val ↔ m ≤ (q i).val
    by_cases h1 : q i = a
    · rw [h1, Equiv.swap_apply_left]
      exact hsame.symm
    · by_cases h2 : q i = b
      · rw [h2, Equiv.swap_apply_right]
        exact hsame
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hbb_eq : bbSet m q' = bbSet m q := by
    ext i
    simp [bbSet, hq'_blue]
  rw [← hbb_eq]
  have hq'_i₀ : q' i₀ = k := by
    change Equiv.swap a b (q i₀) = k
    rw [Equiv.apply_symm_apply, Equiv.swap_apply_of_ne_of_ne ha_ne_k.symm hb_ne_k.symm]
  have hq'_ne : ∀ i : Fin 2021, i ≠ i₀ → (m + 1 ≤ (q' i).val ↔ m ≤ (q' i).val) := by
    intro i hi
    have hne : q' i ≠ k := by
      intro h
      exact hi (q'.injective (h.trans hq'_i₀.symm))
    have hval : (q' i).val ≠ m := fun h => hne (Fin.ext h)
    omega
  by_cases hblue : m ≤ a.val
  · have hblue_b : m ≤ b.val := hsame.mp hblue
    have hS : bbSet m q' = insert i₀ (insert (i₀ - 1) (bbSet (m + 1) q')) := by
      ext i
      simp only [Finset.mem_insert, bbSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi1 : i = i₀
      · subst hi1
        simp only [true_or, iff_true]
        refine ⟨by rw [hq'_i₀], ?_⟩
        rw [hq'_blue]
        exact hblue_b
      · by_cases hi2 : i = i₀ - 1
        · subst hi2
          simp only [hi1, true_or, or_true, iff_true]
          refine ⟨?_, by rw [sub_add_cancel, hq'_i₀]⟩
          rw [hq'_blue]
          exact hblue
        · have hi3 : i + 1 ≠ i₀ := fun h => hi2 (eq_sub_of_add_eq h)
          simp only [hi1, hi2, false_or]
          rw [hq'_ne i hi1, hq'_ne (i + 1) hi3]
    have hnot1 : i₀ ∉ bbSet (m + 1) q' := by
      simp [bbSet, hq'_i₀, k]
    have hnot2 : i₀ - 1 ∉ bbSet (m + 1) q' := by
      simp [bbSet, sub_add_cancel, hq'_i₀, k]
    have hnot3 : i₀ ∉ insert (i₀ - 1) (bbSet (m + 1) q') := by
      simp [hi₀_sub_ne.symm, hnot1]
    rw [hS, Finset.card_insert_of_notMem hnot3, Finset.card_insert_of_notMem hnot2]
    omega
  · have hblue_b : ¬ m ≤ b.val := mt hsame.mpr hblue
    have hS : bbSet (m + 1) q' = bbSet m q' := by
      ext i
      simp only [bbSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi1 : i = i₀
      · subst hi1
        have h1 : ¬ m + 1 ≤ (q' i₀).val := by rw [hq'_i₀]; simp [k]
        have h2 : ¬ m ≤ (q' (i₀ + 1)).val := by rw [hq'_blue]; exact hblue_b
        exact ⟨fun h => (h1 h.1).elim, fun h => (h2 h.2).elim⟩
      · by_cases hi2 : i = i₀ - 1
        · subst hi2
          have h1 : ¬ m + 1 ≤ (q' ((i₀ - 1) + 1)).val := by
            rw [sub_add_cancel, hq'_i₀]; simp [k]
          have h2 : ¬ m ≤ (q' (i₀ - 1)).val := by rw [hq'_blue]; exact hblue
          exact ⟨fun h => (h1 h.2).elim, fun h => (h2 h.1).elim⟩
        · have hi3 : i + 1 ≠ i₀ := fun h => hi2 (eq_sub_of_add_eq h)
          rw [hq'_ne i hi1, hq'_ne (i + 1) hi3]
    rw [hS]

theorem imo2021p5 (p : Position) :
    ∃ k, (((p.nth k).swapped k).1 < k ∧ k < ((p.nth k).swapped k).2) ∨
      (((p.nth k).swapped k).2 < k ∧ k < ((p.nth k).swapped k).1) := by
  by_contra h
  have hno : ∀ (m : ℕ) (hm : m < 2021),
      ¬ ((((p.nth ⟨m, hm⟩).swapped ⟨m, hm⟩).1 < ⟨m, hm⟩ ∧
          ⟨m, hm⟩ < ((p.nth ⟨m, hm⟩).swapped ⟨m, hm⟩).2) ∨
        (((p.nth ⟨m, hm⟩).swapped ⟨m, hm⟩).2 < ⟨m, hm⟩ ∧
          ⟨m, hm⟩ < ((p.nth ⟨m, hm⟩).swapped ⟨m, hm⟩).1)) :=
    fun m hm hcontra => h ⟨⟨m, hm⟩, hcontra⟩
  have hinv : ∀ m ≤ 2021, (bbSet m (move^[m] (p, 0)).1).card % 2 = 1 := by
    intro m hm
    induction m with
    | zero =>
      have h0 : bbSet 0 (move^[0] (p, 0)).1 = Finset.univ := by
        ext i
        simp [bbSet]
      rw [h0, Finset.card_univ, Fintype.card_fin]
    | succ m ih =>
      have hm' : m < 2021 := Nat.lt_of_succ_le hm
      rw [bbSet_step p m hm' (hno m hm')]
      exact ih (Nat.le_of_lt hm')
  have hend := hinv 2021 (le_refl 2021)
  have h2021 : bbSet 2021 (move^[2021] (p, 0)).1 = ∅ := by
    ext i
    simp only [bbSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    intro hge
    exact absurd hge (not_le.mpr ((move^[2021] (p, 0)).1 i).isLt)
  rw [h2021, Finset.card_empty] at hend
  norm_num at hend
