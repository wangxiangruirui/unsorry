import Mathlib

open BigOperators Finset

private lemma take_sum_insert_le {L : List ℕ} {a j k : ℕ} (hj : j ≤ L.length) (hkj : k ≤ j) :
    ((L.take j ++ [a] ++ L.drop j).take k).sum = (L.take k).sum := by
  rw [List.append_assoc, List.take_append_of_le_length]
  · rw [List.take_take, Nat.min_eq_left hkj]
  · rw [List.length_take_of_le hj]
    exact hkj

private lemma take_sum_insert_gt {L : List ℕ} {a j k : ℕ} (hj : j ≤ L.length) (hjk : j < k) :
    ((L.take j ++ [a] ++ L.drop j).take k).sum = (L.take (k - 1)).sum + a := by
  have hlen_take : (L.take j).length = j := List.length_take_of_le hj
  have h1 : (L.take j ++ [a] ++ L.drop j).take k =
      L.take j ++ [a] ++ (L.drop j).take (k - 1 - j) := by
    rw [List.take_append]
    have hlen1 : (L.take j ++ [a]).length = j + 1 := by simp [hlen_take]
    have hle1 : (L.take j ++ [a]).length ≤ k := by omega
    rw [List.take_of_length_le hle1, hlen1]
    congr 2
    omega
  have h2 : L.take (k - 1) = L.take j ++ (L.drop j).take (k - 1 - j) := by
    conv_lhs => rw [← List.take_append_drop j L]
    rw [List.take_append, hlen_take, List.take_of_length_le (by rw [hlen_take]; omega)]
  rw [h1, h2]
  simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  omega

private lemma sum_take_mono {L : List ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (L.take k₁).sum ≤ (L.take k₂).sum := by
  have hsplit : L.take k₂ = L.take k₁ ++ (L.drop k₁).take (k₂ - k₁) := by
    conv_lhs => rw [← List.take_append_drop k₁ L]
    rw [List.take_append]
    by_cases hk : k₁ ≤ L.length
    · rw [List.length_take_of_le hk, List.take_of_length_le (by rw [List.length_take_of_le hk]; omega)]
    · have hge : L.length ≤ k₁ := by omega
      rw [List.take_of_length_le hge, List.drop_of_length_le hge, List.take_nil, List.append_nil,
        List.take_of_length_le (by omega), List.take_nil, List.append_nil]
  rw [hsplit, List.sum_append]
  omega

private lemma sum_take_pos {L : List ℕ} (hpos : ∀ x ∈ L, 0 < x) {k : ℕ}
    (hk1 : 1 ≤ k) (hkL : k ≤ L.length) : 0 < (L.take k).sum := by
  have h0 : 0 < L.length := by omega
  have hmem : L[0]'h0 ∈ L.take k := by
    have : 0 < (L.take k).length := by rw [List.length_take]; omega
    have hget : (L.take k)[0]'this = L[0]'h0 := List.getElem_take
    rw [← hget]
    exact List.getElem_mem this
  have hle : L[0]'h0 ≤ (L.take k).sum := List.le_sum_of_mem hmem
  have hp := hpos (L[0]'h0) (List.getElem_mem h0)
  omega

private lemma sum_take_lt_sum {L : List ℕ} (hpos : ∀ x ∈ L, 0 < x) {k : ℕ}
    (hkL : k < L.length) : (L.take k).sum < L.sum := by
  conv_rhs => rw [← List.take_append_drop k L]
  rw [List.sum_append]
  have hd_pos : 0 < (L.drop k).length := by rw [List.length_drop]; omega
  have hmem : (L.drop k)[0]'hd_pos ∈ L.drop k := List.getElem_mem hd_pos
  have hle : (L.drop k)[0]'hd_pos ≤ (L.drop k).sum := List.le_sum_of_mem hmem
  have hp := hpos _ (List.mem_of_mem_drop hmem)
  omega

private lemma sum_take_succ {L : List ℕ} {j : ℕ} (hj : j < L.length) :
    (L.take (j + 1)).sum = (L.take j).sum + L[j]'hj := by
  rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton]

private lemma list_sum_eq_toFinset_sum (L : List ℕ) (hnd : L.Nodup) :
    L.sum = ∑ x ∈ L.toFinset, x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by rw [List.mem_toFinset]; exact hnd.1), ih hnd.2]

private lemma insert_list_nodup_toFinset {L : List ℕ} {a j : ℕ} (hnd : L.Nodup) (hna : a ∉ L) :
    (L.take j ++ [a] ++ L.drop j).Nodup ∧
      (L.take j ++ [a] ++ L.drop j).toFinset = insert a L.toFinset := by
  have hperm : (L.take j ++ [a] ++ L.drop j).Perm (a :: L) := by
    have h1 : (L.take j ++ [a] ++ L.drop j).Perm ([a] ++ L.take j ++ L.drop j) :=
      List.Perm.append_right (L.drop j) List.perm_append_comm
    have h2 : [a] ++ L.take j ++ L.drop j = a :: L := by
      rw [List.append_assoc, List.take_append_drop]
      rfl
    rwa [h2] at h1
  constructor
  · exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hna, hnd⟩)
  · ext x
    simp only [List.mem_toFinset, Finset.mem_insert]
    rw [hperm.mem_iff, List.mem_cons]

private lemma exists_good_list :
    ∀ (n : ℕ), n ≥ 1 →
      ∀ (A M : Finset ℕ),
        A.card = n →
        (∀ x ∈ A, 0 < x) →
        M.card ≤ n - 1 →
        (∀ m ∈ M, 0 < m) →
        (∑ x ∈ A, x) ∉ M →
        ∃ L : List ℕ, L.Nodup ∧ L.toFinset = A ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ L.length → (L.take k).sum ∉ M := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ A M hA _ hM _ _
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA
      have hM0 : M = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hM0
      exact ⟨[x], List.nodup_singleton x, by simp, fun _ _ _ h => Finset.notMem_empty _ h⟩
    | succ m =>
      intro _ A M hA hApos hM hMpos hSM
      let S : ℕ := ∑ x ∈ A, x
      let M₀ : Finset ℕ := M.filter fun x => x < S
      have hM₀_le : M₀.card ≤ m + 1 := by
        have hsub : M₀.card ≤ M.card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      have hM₀_pos : ∀ x ∈ M₀, 0 < x := fun x hx => hMpos x (Finset.mem_filter.mp hx).1
      have hM₀_lt : ∀ x ∈ M₀, x < S := fun x hx => (Finset.mem_filter.mp hx).2
      suffices hsuff : ∃ L : List ℕ, L.Nodup ∧ L.toFinset = A ∧
          ∀ k : ℕ, 1 ≤ k → k ≤ L.length → (L.take k).sum ∉ M₀ by
        rcases hsuff with ⟨L, hnd, hfin, havoid⟩
        refine ⟨L, hnd, hfin, fun k hk1 hkL hmem => ?_⟩
        have hLsum : L.sum = S := by
          rw [list_sum_eq_toFinset_sum L hnd, hfin]
        have hleS : (L.take k).sum ≤ S := by
          rw [← hLsum]
          have := sum_take_mono (L := L) hkL
          rwa [List.take_length] at this
        rcases lt_or_eq_of_le hleS with hlt | heq
        · exact havoid k hk1 hkL (Finset.mem_filter.mpr ⟨hmem, hlt⟩)
        · rw [heq] at hmem; exact hSM hmem
      by_cases hsmall : M₀.card ≤ m
      · have hex_a : ∃ a ∈ A, S - a ∉ M₀ := by
          by_contra hall
          push_neg at hall
          have him : A.image (fun x => S - x) ⊆ M₀ := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
            exact hall x hx
          have hinj : Set.InjOn (fun x => S - x) (A : Set ℕ) := by
            intro x₁ hx₁ x₂ hx₂ heq
            have h1 : x₁ ≤ S := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) (Finset.mem_coe.mp hx₁)
            have h2 : x₂ ≤ S := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) (Finset.mem_coe.mp hx₂)
            dsimp only at heq
            omega
          have hcard := Finset.card_le_card him
          rw [Finset.card_image_of_injOn hinj, hA] at hcard
          omega
        obtain ⟨a, haA, hSa_not⟩ := hex_a
        let A' : Finset ℕ := A.erase a
        have hA'_card : A'.card = m + 1 := by
          rw [Finset.card_erase_of_mem haA, hA]; omega
        have hA'_sum : ∑ x ∈ A', x = S - a := by
          have hadd := Finset.add_sum_erase A (fun x => x) haA
          dsimp only [S, A'] at hadd ⊢
          omega
        have hSa_not' : (∑ x ∈ A', x) ∉ M₀ := by rw [hA'_sum]; exact hSa_not
        obtain ⟨L', hnd', hfin', havoid'⟩ := ih (by omega) A' M₀ hA'_card
          (fun x hx => hApos x (Finset.mem_of_mem_erase hx)) (by omega) hM₀_pos hSa_not'
        have ha_not_L' : a ∉ L' := by
          rw [← List.mem_toFinset, hfin']
          exact Finset.notMem_erase a A
        refine ⟨L' ++ [a], ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd', List.nodup_singleton a, fun x hx y hy heq => ?_⟩
          rw [List.mem_singleton] at hy
          subst hy; subst heq
          exact ha_not_L' hx
        · ext x
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.mem_union, Finset.mem_singleton, hfin', A', Finset.mem_erase]
          by_cases hx : x = a
          · subst hx; simp [haA]
          · simp [hx]
        · intro k hk1 hkL
          have hlen : (L' ++ [a]).length = L'.length + 1 := by simp
          by_cases hk : k ≤ L'.length
          · rw [List.take_append_of_le_length hk]
            exact havoid' k hk1 hk
          · have hkeq : k = (L' ++ [a]).length := by omega
            rw [hkeq, List.take_length, List.sum_append, List.sum_singleton]
            have hL'sum : L'.sum = S - a := by
              rw [list_sum_eq_toFinset_sum L' hnd', hfin', hA'_sum]
            have ha_le : a ≤ S := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) haA
            have heqS : L'.sum + a = S := by omega
            rw [heqS]
            intro hmem
            have := hM₀_lt S hmem
            omega
      · have hM₀_card : M₀.card = m + 1 := by omega
        have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
        let a : ℕ := A.max' hA_ne
        have haA : a ∈ A := Finset.max'_mem A hA_ne
        let A' : Finset ℕ := A.erase a
        have hA'_card : A'.card = m + 1 := by
          rw [Finset.card_erase_of_mem haA, hA]; omega
        have hA'_lt : ∀ x ∈ A', x < a := by
          intro x hx
          have hxA : x ∈ A := Finset.mem_of_mem_erase hx
          have hne : x ≠ a := Finset.ne_of_mem_erase hx
          exact lt_of_le_of_ne (Finset.le_max' A x hxA) hne
        have hA'_sum : ∑ x ∈ A', x = S - a := by
          have hadd := Finset.add_sum_erase A (fun x => x) haA
          dsimp only [S, A'] at hadd ⊢
          omega
        have ha_le_S : a ≤ S := Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) haA
        by_cases hgood : ∃ m₀ ∈ M₀, (S - a ∈ M₀ → m₀ ≤ S - a) ∧ (a ∈ M₀ → a ≤ m₀)
        · obtain ⟨m₀, hm₀M, hcond1, hcond2⟩ := hgood
          let M_L : Finset ℕ := M₀.filter fun x => x < m₀
          let M_R_pre : Finset ℕ := M₀.filter fun x => m₀ < x ∧ a < x
          let M_R : Finset ℕ := M_R_pre.image fun x => x - a
          let M' : Finset ℕ := M_L ∪ M_R
          have hM'_card : M'.card ≤ m := by
            have hdisj : Disjoint M_L M_R_pre := by
              rw [Finset.disjoint_left]
              intro x h1 h2
              have hlt1 := (Finset.mem_filter.mp h1).2
              have hgt2 := (Finset.mem_filter.mp h2).2.1
              omega
            have hsub : M_L ∪ M_R_pre ⊆ M₀.erase m₀ := by
              intro x hx
              rcases Finset.mem_union.mp hx with h1 | h2
              · rcases Finset.mem_filter.mp h1 with ⟨hxM, hlt⟩
                exact Finset.mem_erase.mpr ⟨by omega, hxM⟩
              · rcases Finset.mem_filter.mp h2 with ⟨hxM, hgt, _⟩
                exact Finset.mem_erase.mpr ⟨by omega, hxM⟩
            calc M'.card ≤ M_L.card + M_R.card := Finset.card_union_le _ _
              _ ≤ M_L.card + M_R_pre.card := Nat.add_le_add_left Finset.card_image_le _
              _ = (M_L ∪ M_R_pre).card := (Finset.card_union_of_disjoint hdisj).symm
              _ ≤ (M₀.erase m₀).card := Finset.card_le_card hsub
              _ = m := by rw [Finset.card_erase_of_mem hm₀M, hM₀_card]; omega
          have hM'_pos : ∀ x ∈ M', 0 < x := by
            intro x hx
            rcases Finset.mem_union.mp hx with hL | hR
            · exact hM₀_pos x (Finset.mem_filter.mp hL).1
            · rcases Finset.mem_image.mp hR with ⟨y, hy, rfl⟩
              have := (Finset.mem_filter.mp hy).2.2
              omega
          have hSa_not_M' : (∑ x ∈ A', x) ∉ M' := by
            rw [hA'_sum]
            intro hmem
            rcases Finset.mem_union.mp hmem with hL | hR
            · rcases Finset.mem_filter.mp hL with ⟨hSaM, hlt⟩
              have := hcond1 hSaM
              omega
            · rcases Finset.mem_image.mp hR with ⟨y, hy, heq⟩
              rcases Finset.mem_filter.mp hy with ⟨hyM, _, hya⟩
              have hyS : y = S := by omega
              have := hM₀_lt y hyM
              omega
          obtain ⟨L', hnd', hfin', havoid'⟩ := ih (by omega) A' M' hA'_card
            (fun x hx => hApos x (Finset.mem_of_mem_erase hx)) (by omega) hM'_pos hSa_not_M'
          have hL'_pos : ∀ x ∈ L', 0 < x := fun x hx =>
            hApos x (Finset.mem_of_mem_erase (hfin' ▸ List.mem_toFinset.mpr hx))
          have hL'_lt_a : ∀ x ∈ L', x < a := fun x hx =>
            hA'_lt x (hfin' ▸ List.mem_toFinset.mpr hx)
          have hL'_sum : L'.sum = S - a := by
            rw [list_sum_eq_toFinset_sum L' hnd', hfin', hA'_sum]
          have ha_not_L' : a ∉ L' := by
            rw [← List.mem_toFinset, hfin']
            exact Finset.notMem_erase a A
          let J : Finset ℕ := (Finset.range (L'.length + 1)).filter fun j => (L'.take j).sum < m₀
          have h0J : 0 ∈ J := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
            simpa using hM₀_pos m₀ hm₀M
          let j : ℕ := J.max' ⟨0, h0J⟩
          have hj_mem : j ∈ J := Finset.max'_mem J ⟨0, h0J⟩
          have hj_le : j ≤ L'.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
          have hj_lt_m0 : (L'.take j).sum < m₀ := (Finset.mem_filter.mp hj_mem).2
          have hj_jump : m₀ < (L'.take j).sum + a := by
            by_cases hjL : j < L'.length
            · have hnot : j + 1 ∉ J := fun h => by
                have := Finset.le_max' J (j + 1) h
                omega
              have hge : m₀ ≤ (L'.take (j + 1)).sum := by
                by_contra hlt
                push_neg at hlt
                exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩)
              rw [sum_take_succ hjL] at hge
              have hlt_a : L'[j]'hjL < a := hL'_lt_a _ (List.getElem_mem hjL)
              omega
            · have hjeq : j = L'.length := by omega
              rw [hjeq, List.take_length, hL'_sum]
              have := hM₀_lt m₀ hm₀M
              omega
          let L : List ℕ := L'.take j ++ [a] ++ L'.drop j
          obtain ⟨hnd, hfin⟩ := insert_list_nodup_toFinset (j := j) hnd' ha_not_L'
          have hfinA : L.toFinset = A := by
            rw [hfin, hfin']
            exact Finset.insert_erase haA
          refine ⟨L, hnd, hfinA, ?_⟩
          intro k hk1 hkL
          have hL_len : L.length = L'.length + 1 := by
            simp only [L, List.length_append, List.length_take, List.length_singleton, List.length_drop]
            omega
          by_cases hkj : k ≤ j
          · rw [take_sum_insert_le hj_le hkj]
            intro hmem
            have hlt : (L'.take k).sum < m₀ := lt_of_le_of_lt (sum_take_mono hkj) hj_lt_m0
            exact havoid' k hk1 (by omega) (Finset.mem_union_left M_R (Finset.mem_filter.mpr ⟨hmem, hlt⟩))
          · have hjk : j < k := by omega
            rw [take_sum_insert_gt hj_le hjk]
            intro hmem
            have hgt_m0 : m₀ < (L'.take (k - 1)).sum + a :=
              lt_of_lt_of_le hj_jump (Nat.add_le_add_right (sum_take_mono (by omega)) a)
            by_cases hk_one : k = 1
            · subst hk_one
              simp only [Nat.sub_self, List.take_zero, List.sum_nil, zero_add] at hmem hgt_m0
              have := hcond2 hmem
              omega
            · have hk1_pos : 1 ≤ k - 1 := by omega
              have hk1_le : k - 1 ≤ L'.length := by omega
              have hpos_pre : 0 < (L'.take (k - 1)).sum := sum_take_pos hL'_pos hk1_pos hk1_le
              have hmem_R : (L'.take (k - 1)).sum ∈ M_R := by
                refine Finset.mem_image.mpr ⟨(L'.take (k - 1)).sum + a, ?_, by omega⟩
                exact Finset.mem_filter.mpr ⟨hmem, hgt_m0, by omega⟩
              exact havoid' (k - 1) hk1_pos hk1_le (Finset.mem_union_right M_L hmem_R)
        · have hSaM : S - a ∈ M₀ := by
            by_contra hnot
            by_cases haM' : a ∈ M₀
            · exact hgood ⟨a, haM', fun h => absurd h hnot, fun _ => le_refl a⟩
            · obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by omega : 0 < M₀.card)
              exact hgood ⟨m₀, hm₀, fun h => absurd h hnot, fun h => absurd h haM'⟩
          have haM' : a ∈ M₀ := by
            by_contra hnot
            exact hgood ⟨S - a, hSaM, fun _ => le_refl _, fun h => absurd h hnot⟩
          have hSa_lt_a : S - a < a := by
            by_contra hge
            push_neg at hge
            exact hgood ⟨a, haM', fun _ => hge, fun _ => le_refl a⟩
          let M_1 : Finset ℕ := M₀.filter fun x => x < S - a
          let M_2_pre : Finset ℕ := M₀.filter fun x => a < x
          let M_2 : Finset ℕ := M_2_pre.image fun x => x - a
          let M' : Finset ℕ := M_1 ∪ M_2
          have hM'_card : M'.card ≤ m := by
            have hdisj : Disjoint M_1 M_2_pre := by
              rw [Finset.disjoint_left]
              intro x h1 h2
              have hlt1 := (Finset.mem_filter.mp h1).2
              have hgt2 := (Finset.mem_filter.mp h2).2
              omega
            have hsub : M_1 ∪ M_2_pre ⊆ (M₀.erase a).erase (S - a) := by
              intro x hx
              rcases Finset.mem_union.mp hx with h1 | h2
              · rcases Finset.mem_filter.mp h1 with ⟨hxM, hlt⟩
                exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hxM⟩⟩
              · rcases Finset.mem_filter.mp h2 with ⟨hxM, hgt⟩
                exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hxM⟩⟩
            have hSa_er : S - a ∈ M₀.erase a := Finset.mem_erase.mpr ⟨by omega, hSaM⟩
            calc M'.card ≤ M_1.card + M_2.card := Finset.card_union_le _ _
              _ ≤ M_1.card + M_2_pre.card := Nat.add_le_add_left Finset.card_image_le _
              _ = (M_1 ∪ M_2_pre).card := (Finset.card_union_of_disjoint hdisj).symm
              _ ≤ ((M₀.erase a).erase (S - a)).card := Finset.card_le_card hsub
              _ ≤ m := by
                  rw [Finset.card_erase_of_mem hSa_er, Finset.card_erase_of_mem haM', hM₀_card]
                  omega
          have hM'_pos : ∀ x ∈ M', 0 < x := by
            intro x hx
            rcases Finset.mem_union.mp hx with h1 | h2
            · exact hM₀_pos x (Finset.mem_filter.mp h1).1
            · rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
              have := (Finset.mem_filter.mp hy).2
              omega
          have hSa_not_M' : (∑ x ∈ A', x) ∉ M' := by
            rw [hA'_sum]
            intro hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · have := (Finset.mem_filter.mp h1).2
              omega
            · rcases Finset.mem_image.mp h2 with ⟨y, hy, heq⟩
              rcases Finset.mem_filter.mp hy with ⟨hyM, hya⟩
              have hyS : y = S := by omega
              have := hM₀_lt y hyM
              omega
          have hm_ge1 : 1 ≤ m := by
            have h2 : ({S - a, a} : Finset ℕ) ⊆ M₀ := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact hSaM
              · exact haM'
            have hcard2 := Finset.card_le_card h2
            rw [Finset.card_pair (by omega : S - a ≠ a), hM₀_card] at hcard2
            omega
          obtain ⟨L', hnd', hfin', havoid'⟩ := ih (by omega) A' M' hA'_card
            (fun x hx => hApos x (Finset.mem_of_mem_erase hx)) (by omega) hM'_pos hSa_not_M'
          have hL'_len : L'.length = m + 1 := by
            rw [← List.toFinset_card_of_nodup hnd', hfin', hA'_card]
          have hL'_pos : ∀ x ∈ L', 0 < x := fun x hx =>
            hApos x (Finset.mem_of_mem_erase (hfin' ▸ List.mem_toFinset.mpr hx))
          have hL'_sum : L'.sum = S - a := by
            rw [list_sum_eq_toFinset_sum L' hnd', hfin', hA'_sum]
          have ha_not_L' : a ∉ L' := by
            rw [← List.mem_toFinset, hfin']
            exact Finset.notMem_erase a A
          let L : List ℕ := L'.take 1 ++ [a] ++ L'.drop 1
          obtain ⟨hnd, hfin⟩ := insert_list_nodup_toFinset (j := 1) hnd' ha_not_L'
          have hfinA : L.toFinset = A := by
            rw [hfin, hfin']
            exact Finset.insert_erase haA
          refine ⟨L, hnd, hfinA, ?_⟩
          intro k hk1 hkL
          have hL_len : L.length = L'.length + 1 := by
            simp only [L, List.length_append, List.length_take, List.length_singleton, List.length_drop]
            omega
          by_cases hk_one : k ≤ 1
          · rw [take_sum_insert_le (by omega) hk_one]
            intro hmem
            have hlt : (L'.take k).sum < S - a := by
              rw [← hL'_sum]
              exact sum_take_lt_sum hL'_pos (by omega)
            exact havoid' k hk1 (by omega) (Finset.mem_union_left M_2 (Finset.mem_filter.mpr ⟨hmem, hlt⟩))
          · have h1k : 1 < k := by omega
            rw [take_sum_insert_gt (by omega) h1k]
            intro hmem
            have hk1_pos : 1 ≤ k - 1 := by omega
            have hk1_le : k - 1 ≤ L'.length := by omega
            have hpos_pre : 0 < (L'.take (k - 1)).sum := sum_take_pos hL'_pos hk1_pos hk1_le
            have hmem_2 : (L'.take (k - 1)).sum ∈ M_2 := by
              refine Finset.mem_image.mpr ⟨(L'.take (k - 1)).sum + a, ?_, by omega⟩
              exact Finset.mem_filter.mpr ⟨hmem, by omega⟩
            exact havoid' (k - 1) hk1_pos hk1_le (Finset.mem_union_right M_1 hmem_2)

theorem imo_2009_p6 (n : ℕ) (hn : n ≥ 1) (a : Fin n → ℕ) (ha : Function.Injective a) (M : Finset ℕ)
    (ha' : ∀ i, a i > 0) (hM : M.card = n - 1) (hM' : ∀ m ∈ M, m > 0) (haM : ∑ n, (a n) ∉ M) :
    ∃ (σ : Equiv.Perm (Fin n)), ∀ k, (∑ i ≤ k, (a ∘ σ) i) ∉ M := by
  classical
  let A : Finset ℕ := (Finset.univ : Finset (Fin n)).image a
  have hA_card : A.card = n := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have hA_pos : ∀ x ∈ A, 0 < x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact ha' i
  have hA_sum : ∑ x ∈ A, x = ∑ i : Fin n, a i := by
    rw [Finset.sum_image (fun _ _ _ _ h => ha h)]
  have hA_sum_not : (∑ x ∈ A, x) ∉ M := by rw [hA_sum]; exact haM
  obtain ⟨L, hnd, hfin, havoid⟩ := exists_good_list n hn A M hA_card hA_pos (le_of_eq hM) hM' hA_sum_not
  have hL_len : L.length = n := by
    rw [← List.toFinset_card_of_nodup hnd, hfin, hA_card]
  have hex : ∀ i : Fin n, ∃ j : Fin n, a j = L[i.1]'(by omega) := by
    intro i
    have hmem : L[i.1]'(by omega) ∈ A := by
      rw [← hfin, List.mem_toFinset]
      exact List.getElem_mem (by omega)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let f : Fin n → Fin n := fun i => (hex i).choose
  have hf_spec : ∀ i : Fin n, a (f i) = L[i.1]'(by omega) := fun i => (hex i).choose_spec
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have h1 : L[i₁.1]'(by omega) = L[i₂.1]'(by omega) := by
      rw [← hf_spec i₁, ← hf_spec i₂, heq]
    have hnd_inj := List.nodup_iff_injective_getElem.mp hnd
    have hval := congr_arg Fin.val (@hnd_inj ⟨i₁.1, by omega⟩ ⟨i₂.1, by omega⟩ h1)
    exact Fin.ext hval
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨σ, fun k => ?_⟩
  have hsum_eq : (∑ i ≤ k, (a ∘ σ) i) = (L.take (k.1 + 1)).sum := by
    have hIic : (∑ i ≤ k, (a ∘ σ) i) = ∑ i ∈ Finset.Iic k, L[i.1]'(by omega) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change a (f i) = _
      exact hf_spec i
    rw [hIic]
    have htake : ∀ m : ℕ, (hm : m ≤ n) →
        (L.take m).sum = ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i : Fin n => i.1 < m),
          L[i.1]'(by omega) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hm_lt : m < L.length := by omega
        rw [sum_take_succ hm_lt, ih (by omega)]
        have hfilt : ((Finset.univ : Finset (Fin n)).filter fun i : Fin n => i.1 < m + 1) =
            insert ⟨m, by omega⟩ ((Finset.univ : Finset (Fin n)).filter fun i : Fin n => i.1 < m) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnot : (⟨m, by omega⟩ : Fin n) ∉
            (Finset.univ : Finset (Fin n)).filter fun i : Fin n => i.1 < m := by
          simp
        rw [hfilt, Finset.sum_insert hnot, add_comm]
    rw [htake (k.1 + 1) (by omega)]
    congr 1
    ext i
    simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    omega
  rw [hsum_eq]
  exact havoid (k.1 + 1) (by omega) (by omega)
