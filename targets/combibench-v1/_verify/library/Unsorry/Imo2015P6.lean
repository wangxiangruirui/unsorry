import Mathlib

private lemma sum_Icc_lower {U : Finset ℕ} {c : ℕ}
    (hsub : U ⊆ Finset.Icc 2 2015) (hcard : U.card = c) :
    ∑ x ∈ Finset.Icc 2 (c + 1), x ≤ ∑ x ∈ U, x := by
  let L := Finset.Icc 2 (c + 1)
  have hLcard : L.card = c := by
    simp only [L, Nat.card_Icc]
    omega
  have hcard_eq : (L \ U).card = (U \ L).card := by
    have h1 := Finset.card_sdiff_add_card_inter L U
    have h2 := Finset.card_sdiff_add_card_inter U L
    rw [Finset.inter_comm] at h2
    omega
  have hU_split : ∑ x ∈ U, x = (∑ x ∈ U \ L, x) + (∑ x ∈ U ∩ L, x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U L), Finset.sdiff_union_inter]
  have hL_split : ∑ x ∈ L, x = (∑ x ∈ L \ U, x) + (∑ x ∈ L ∩ U, x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter L U), Finset.sdiff_union_inter]
  have hLU_le : ∑ x ∈ L \ U, x ≤ (L \ U).card * (c + 2) := by
    calc ∑ x ∈ L \ U, x
        ≤ ∑ _x ∈ L \ U, (c + 2) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxL : x ∈ L := (Finset.mem_sdiff.mp hx).1
          rw [Finset.mem_Icc] at hxL
          omega
      _ = (L \ U).card * (c + 2) := by rw [Finset.sum_const, smul_eq_mul]
  have hUL_ge : (U \ L).card * (c + 2) ≤ ∑ x ∈ U \ L, x := by
    calc (U \ L).card * (c + 2)
        = ∑ _x ∈ U \ L, (c + 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ U \ L, x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
          have hxnotL : x ∉ L := (Finset.mem_sdiff.mp hx).2
          have hxIcc := Finset.mem_Icc.mp (hsub hxU)
          simp only [L, Finset.mem_Icc, not_and_or, not_le] at hxnotL
          omega
  rw [hcard_eq] at hLU_le
  rw [hL_split, hU_split, Finset.inter_comm L U]
  omega

private lemma sum_Icc_upper {U : Finset ℕ} {c : ℕ}
    (hsub : U ⊆ Finset.Icc 2 2015) (hcard : U.card = c) :
    ∑ x ∈ U, x ≤ ∑ x ∈ Finset.Icc (2016 - c) 2015, x := by
  have hc_le : c ≤ 2014 := by
    have h1 := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at h1
    omega
  let R := Finset.Icc (2016 - c) 2015
  have hRcard : R.card = c := by
    simp only [R, Nat.card_Icc]
    omega
  have hcard_eq : (U \ R).card = (R \ U).card := by
    have h1 := Finset.card_sdiff_add_card_inter U R
    have h2 := Finset.card_sdiff_add_card_inter R U
    rw [Finset.inter_comm] at h2
    omega
  have hU_split : ∑ x ∈ U, x = (∑ x ∈ U \ R, x) + (∑ x ∈ U ∩ R, x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U R), Finset.sdiff_union_inter]
  have hR_split : ∑ x ∈ R, x = (∑ x ∈ R \ U, x) + (∑ x ∈ R ∩ U, x) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter R U), Finset.sdiff_union_inter]
  have hUR_le : ∑ x ∈ U \ R, x ≤ (U \ R).card * (2016 - c) := by
    calc ∑ x ∈ U \ R, x
        ≤ ∑ _x ∈ U \ R, (2016 - c) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
          have hxnotR : x ∉ R := (Finset.mem_sdiff.mp hx).2
          have hxIcc := Finset.mem_Icc.mp (hsub hxU)
          simp only [R, Finset.mem_Icc, not_and_or, not_le] at hxnotR
          omega
      _ = (U \ R).card * (2016 - c) := by rw [Finset.sum_const, smul_eq_mul]
  have hRU_ge : (R \ U).card * (2016 - c) ≤ ∑ x ∈ R \ U, x := by
    calc (R \ U).card * (2016 - c)
        = ∑ _x ∈ R \ U, (2016 - c) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R \ U, x := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxR : x ∈ R := (Finset.mem_sdiff.mp hx).1
          rw [Finset.mem_Icc] at hxR
          omega
  rw [hcard_eq] at hUR_le
  rw [hU_split, hR_split, Finset.inter_comm R U]
  omega

private lemma sum_Icc_upper_eq_lower_add (c : ℕ) (hc : c ≤ 2014) :
    ∑ x ∈ Finset.Icc (2016 - c) 2015, x =
      (∑ x ∈ Finset.Icc 2 (c + 1), x) + c * (2014 - c) := by
  have hshift : ∑ x ∈ Finset.Icc (2016 - c) 2015, x =
      ∑ x ∈ Finset.Icc 2 (c + 1), (x + (2014 - c)) := by
    symm
    refine Finset.sum_bij (fun x _ => x + (2014 - c)) ?_ ?_ ?_ ?_
    · intro x hx
      dsimp only
      rw [Finset.mem_Icc] at hx ⊢
      omega
    · intro x₁ _ x₂ _ h
      dsimp only at h
      omega
    · intro y hy
      rw [Finset.mem_Icc] at hy
      refine ⟨y - (2014 - c), Finset.mem_Icc.mpr (by omega), by dsimp only; omega⟩
    · intro _ _; rfl
  rw [hshift, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  congr 1

theorem imo_2015_p6 (a : ℕ+ → ℤ) (ha1 : ∀ j : ℕ+, 1 ≤ a j ∧ a j ≤ 2015)
    (ha2 : ∀ k l, k < l → k + a k ≠ l + a l) :
    ∃ b N : ℕ+, ∀ m n, n > m ∧ m ≥ N → |(∑ j ∈ Finset.Icc (m + 1) n, (a j - b))| ≤ 1007^2 := by
  let aN : ℕ → ℕ := fun j => if h : 0 < j then (a ⟨j, h⟩).toNat else 1
  have haN_cast : ∀ j : ℕ+, (aN j.1 : ℤ) = a j := by
    intro j
    dsimp only [aN]
    rw [dif_pos j.2]
    have hge : 0 ≤ a j := by have := (ha1 j).1; omega
    exact Int.toNat_of_nonneg hge
  have haN_bounds : ∀ j : ℕ, 1 ≤ aN j ∧ aN j ≤ 2015 := by
    intro j
    dsimp only [aN]
    split_ifs with h
    · have hb := ha1 ⟨j, h⟩
      omega
    · omega
  have haN_inj : ∀ k l : ℕ, 1 ≤ k → k < l → k + aN k ≠ l + aN l := by
    intro k l hk hkl heq
    have hlt : (⟨k, by omega⟩ : ℕ+) < ⟨l, by omega⟩ := hkl
    have hne := ha2 ⟨k, by omega⟩ ⟨l, by omega⟩ hlt
    apply hne
    have hk_cast : (aN k : ℤ) = a ⟨k, by omega⟩ := haN_cast ⟨k, by omega⟩
    have hl_cast : (aN l : ℤ) = a ⟨l, by omega⟩ := haN_cast ⟨l, by omega⟩
    have heq_z : (k : ℤ) + (aN k : ℤ) = (l : ℤ) + (aN l : ℤ) := by exact_mod_cast heq
    change (k : ℤ) + a ⟨k, by omega⟩ = (l : ℤ) + a ⟨l, by omega⟩
    linarith
  let S : ℕ → Finset ℕ := fun t =>
    ((Finset.Icc 1 t).image fun j => j + aN j).filter fun x => t < x
  have hS_sub : ∀ t : ℕ, S t ⊆ Finset.Icc (t + 1) (t + 2015) := by
    intro t x hx
    rcases Finset.mem_filter.mp hx with ⟨him, hgt⟩
    rcases Finset.mem_image.mp him with ⟨j, hj, rfl⟩
    have hj_le : j ≤ t := (Finset.mem_Icc.mp hj).2
    have ha_le : aN j ≤ 2015 := (haN_bounds j).2
    rw [Finset.mem_Icc]
    omega
  have hS_card_le : ∀ t : ℕ, (S t).card ≤ 2015 := by
    intro t
    calc (S t).card ≤ (Finset.Icc (t + 1) (t + 2015)).card := Finset.card_le_card (hS_sub t)
      _ = 2015 := by rw [Nat.card_Icc]; omega
  have hS_step : ∀ t : ℕ, S (t + 1) = insert (t + 1 + aN (t + 1)) ((S t).erase (t + 1)) := by
    intro t
    ext x
    simp only [S, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨j, ⟨hj1, hjt1⟩, rfl⟩, hgt⟩
      by_cases hjeq : j = t + 1
      · left; subst hjeq; rfl
      · right
        exact ⟨by omega, ⟨j, ⟨hj1, by omega⟩, rfl⟩, by omega⟩
    · rintro (rfl | ⟨hne, ⟨j, ⟨hj1, hjt⟩, rfl⟩, hgt⟩)
      · have ha1' := (haN_bounds (t + 1)).1
        exact ⟨⟨t + 1, ⟨by omega, le_refl _⟩, rfl⟩, by omega⟩
      · exact ⟨⟨j, ⟨hj1, by omega⟩, rfl⟩, by omega⟩
  have hS_notMem : ∀ t : ℕ, t + 1 + aN (t + 1) ∉ S t := by
    intro t hmem
    rcases Finset.mem_filter.mp hmem with ⟨him, _⟩
    rcases Finset.mem_image.mp him with ⟨j, hj, heq⟩
    have hj_icc := Finset.mem_Icc.mp hj
    exact haN_inj j (t + 1) hj_icc.1 (by omega) heq
  have hS_card_step : ∀ t : ℕ,
      (t + 1 ∈ S t → (S (t + 1)).card = (S t).card) ∧
      (t + 1 ∉ S t → (S (t + 1)).card = (S t).card + 1) := by
    intro t
    have hnot_er : t + 1 + aN (t + 1) ∉ (S t).erase (t + 1) :=
      fun h => hS_notMem t (Finset.mem_of_mem_erase h)
    rw [hS_step t, Finset.card_insert_of_notMem hnot_er]
    constructor
    · intro hmem
      rw [Finset.card_erase_of_mem hmem]
      have hpos : 0 < (S t).card := Finset.card_pos.mpr ⟨t + 1, hmem⟩
      omega
    · intro hnot
      rw [Finset.erase_eq_of_notMem hnot]
  have hS_mono : ∀ t₁ t₂ : ℕ, t₁ ≤ t₂ → (S t₁).card ≤ (S t₂).card := by
    intro t₁ t₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : (S (t₁ + d)).card ≤ (S (t₁ + d + 1)).card := by
        by_cases hmem : t₁ + d + 1 ∈ S (t₁ + d)
        · rw [(hS_card_step (t₁ + d)).1 hmem]
        · rw [(hS_card_step (t₁ + d)).2 hmem]; omega
      exact le_trans ih hstep
  have hS1_card : (S 1).card = 1 := by
    have h1 : S 1 = {1 + aN 1} := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, ⟨hj1, hj2⟩, rfl⟩, _⟩
        have : j = 1 := by omega
        subst this; rfl
      · rintro rfl
        have := (haN_bounds 1).1
        exact ⟨⟨1, ⟨le_refl _, le_refl _⟩, rfl⟩, by omega⟩
    rw [h1, Finset.card_singleton]
  have hex_max : ∃ N_nat : ℕ, 1 ≤ N_nat ∧ ∀ t : ℕ, N_nat ≤ t → (S t).card = (S N_nat).card := by
    classical
    let vals : Finset ℕ := (Finset.Icc 1 2015).filter fun c => ∃ t : ℕ, 1 ≤ t ∧ (S t).card = c
    have hvals_ne : vals.Nonempty := by
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), ⟨1, le_refl _, hS1_card⟩⟩⟩
    let b_max := vals.max' hvals_ne
    have hb_mem : b_max ∈ vals := Finset.max'_mem vals hvals_ne
    obtain ⟨N_nat, hN1, hSN⟩ := (Finset.mem_filter.mp hb_mem).2
    refine ⟨N_nat, hN1, fun t ht => ?_⟩
    have hge : b_max ≤ (S t).card := by rw [← hSN]; exact hS_mono N_nat t ht
    have hmem_t : (S t).card ∈ vals := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hS_card_le t⟩, ⟨t, by omega, rfl⟩⟩
      have := hS_mono 1 t (by omega)
      omega
    have hle : (S t).card ≤ b_max := Finset.le_max' vals _ hmem_t
    omega
  obtain ⟨N_nat, hN1, hS_const⟩ := hex_max
  let b_nat : ℕ := (S N_nat).card
  have hb_pos : 1 ≤ b_nat := by
    have := hS_mono 1 N_nat hN1
    omega
  have hb_le : b_nat ≤ 2015 := hS_card_le N_nat
  have hhit : ∀ t : ℕ, N_nat ≤ t → t + 1 ∈ S t := by
    intro t ht
    by_contra hnot
    have h1 := (hS_card_step t).2 hnot
    have h2 := hS_const t ht
    have h3 := hS_const (t + 1) (by omega)
    omega
  let b : ℕ+ := ⟨b_nat, by omega⟩
  let N : ℕ+ := ⟨N_nat, by omega⟩
  refine ⟨b, N, ?_⟩
  intro m n ⟨hmn, hmN⟩
  let Φ : ℕ → ℤ := fun t => (∑ x ∈ S t, (x : ℤ)) - (b_nat : ℤ) * (t : ℤ)
  have hΦ_step : ∀ t : ℕ, N_nat ≤ t → Φ (t + 1) - Φ t = (aN (t + 1) : ℤ) - (b_nat : ℤ) := by
    intro t ht
    have hmem : t + 1 ∈ S t := hhit t ht
    have hnot_er : t + 1 + aN (t + 1) ∉ (S t).erase (t + 1) :=
      fun h => hS_notMem t (Finset.mem_of_mem_erase h)
    have hsum_er : ((t + 1 : ℕ) : ℤ) + ∑ x ∈ (S t).erase (t + 1), (x : ℤ) = ∑ x ∈ S t, (x : ℤ) :=
      Finset.add_sum_erase (S t) (fun x : ℕ => (x : ℤ)) hmem
    have hsum_next : ∑ x ∈ S (t + 1), (x : ℤ) = (∑ x ∈ S t, (x : ℤ)) + (aN (t + 1) : ℤ) := by
      rw [hS_step t, Finset.sum_insert hnot_er]
      push_cast at hsum_er ⊢
      linarith
    dsimp only [Φ]
    rw [hsum_next]
    push_cast
    ring
  have htele : ∀ d : ℕ,
      ∑ j ∈ Finset.Icc (m.1 + 1) (m.1 + d), ((aN j : ℤ) - (b_nat : ℤ)) = Φ (m.1 + d) - Φ m.1 := by
    intro d
    induction d with
    | zero =>
      have hempty : Finset.Icc (m.1 + 1) (m.1 + 0) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty, Nat.add_zero, sub_self]
    | succ d ih =>
      have hIcc : Finset.Icc (m.1 + 1) (m.1 + (d + 1)) =
          insert (m.1 + d + 1) (Finset.Icc (m.1 + 1) (m.1 + d)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m.1 + d + 1 ∉ Finset.Icc (m.1 + 1) (m.1 + d) := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot, ih]
      have hm_ge : N_nat ≤ m.1 := hmN
      have hstep := hΦ_step (m.1 + d) (by omega)
      have heq : m.1 + (d + 1) = m.1 + d + 1 := by omega
      rw [heq]
      linarith
  have hsum_eq : ∑ j ∈ Finset.Icc (m + 1) n, (a j - (b : ℤ)) = Φ n.1 - Φ m.1 := by
    have hbij : ∑ j ∈ Finset.Icc (m + 1) n, (a j - (b : ℤ)) =
        ∑ j ∈ Finset.Icc (m.1 + 1) n.1, ((aN j : ℤ) - (b_nat : ℤ)) := by
      refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        rcases hj with ⟨h1, h2⟩
        exact ⟨h1, h2⟩
      · intro j₁ _ j₂ _ h; exact Subtype.ext h
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨⟨k, by omega⟩, Finset.mem_Icc.mpr ⟨hk.1, hk.2⟩, rfl⟩
      · intro j _
        rw [haN_cast j]
        rfl
    rw [hbij]
    have hle : m.1 ≤ n.1 := le_of_lt hmn
    have hd : m.1 + (n.1 - m.1) = n.1 := by omega
    have ht := htele (n.1 - m.1)
    rwa [hd] at ht
  rw [hsum_eq]
  let c : ℕ := b_nat - 1
  have hc_le : c ≤ 2014 := by omega
  have hΦ_bounds : ∀ t : ℕ, N_nat ≤ t →
      (1 + (∑ x ∈ Finset.Icc 2 (c + 1), x : ℕ) : ℤ) ≤ Φ t ∧
      Φ t ≤ (1 + (∑ x ∈ Finset.Icc (2016 - c) 2015, x : ℕ) : ℤ) := by
    intro t ht
    let H : Finset ℕ := (S t).image fun x => x - t
    have hH_sub : H ⊆ Finset.Icc 1 2015 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxIcc := Finset.mem_Icc.mp (hS_sub t hx)
      rw [Finset.mem_Icc]
      omega
    have h1H : 1 ∈ H := by
      refine Finset.mem_image.mpr ⟨t + 1, hhit t ht, by omega⟩
    have hH_card : H.card = b_nat := by
      rw [Finset.card_image_of_injOn, hS_const t ht]
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_Icc.mp (hS_sub t hx₁)).1
      have h2 := (Finset.mem_Icc.mp (hS_sub t hx₂)).1
      dsimp only at heq
      omega
    have hΦ_eq_H : Φ t = ∑ y ∈ H, (y : ℤ) := by
      have hsum_H : ∑ y ∈ H, (y : ℤ) = ∑ x ∈ S t, ((x - t : ℕ) : ℤ) := by
        rw [Finset.sum_image]
        intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Finset.mem_Icc.mp (hS_sub t hx₁)).1
        have h2 := (Finset.mem_Icc.mp (hS_sub t hx₂)).1
        dsimp only at heq
        omega
      rw [hsum_H]
      have hsub_cast : ∀ x ∈ S t, ((x - t : ℕ) : ℤ) = (x : ℤ) - (t : ℤ) := by
        intro x hx
        have h1 := (Finset.mem_Icc.mp (hS_sub t hx)).1
        omega
      rw [Finset.sum_congr rfl hsub_cast, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        hS_const t ht]
    let U : Finset ℕ := H.erase 1
    have hU_sub : U ⊆ Finset.Icc 2 2015 := by
      intro y hy
      have hne1 : y ≠ 1 := (Finset.mem_erase.mp hy).1
      have hyH : y ∈ H := (Finset.mem_erase.mp hy).2
      have hyIcc := Finset.mem_Icc.mp (hH_sub hyH)
      rw [Finset.mem_Icc]
      omega
    have hU_card : U.card = c := by
      rw [Finset.card_erase_of_mem h1H, hH_card]
    have hΦ_eq_U : Φ t = 1 + (∑ y ∈ U, y : ℕ) := by
      rw [hΦ_eq_H, ← Finset.add_sum_erase H (fun y : ℕ => (y : ℤ)) h1H]
      push_cast
      rfl
    have hlow := sum_Icc_lower hU_sub hU_card
    have hhigh := sum_Icc_upper hU_sub hU_card
    rw [hΦ_eq_U]
    constructor
    · exact_mod_cast Nat.add_le_add_left hlow 1
    · exact_mod_cast Nat.add_le_add_left hhigh 1
  have hm_ge : N_nat ≤ m.1 := hmN
  have hn_ge : N_nat ≤ n.1 := le_trans hm_ge (le_of_lt hmn)
  obtain ⟨hm_lo, hm_hi⟩ := hΦ_bounds m.1 hm_ge
  obtain ⟨hn_lo, hn_hi⟩ := hΦ_bounds n.1 hn_ge
  have hdiff_nat := sum_Icc_upper_eq_lower_add c hc_le
  have hdiff_int : ((∑ x ∈ Finset.Icc (2016 - c) 2015, x : ℕ) : ℤ) -
      ((∑ x ∈ Finset.Icc 2 (c + 1), x : ℕ) : ℤ) = (c : ℤ) * (2014 - (c : ℤ)) := by
    have h1 : ((∑ x ∈ Finset.Icc (2016 - c) 2015, x : ℕ) : ℤ) =
        ((∑ x ∈ Finset.Icc 2 (c + 1), x : ℕ) : ℤ) + (c : ℤ) * ((2014 - c : ℕ) : ℤ) := by
      exact_mod_cast hdiff_nat
    have h2 : ((2014 - c : ℕ) : ℤ) = 2014 - (c : ℤ) := by omega
    rw [h1, h2]
    ring
  have hquad : (c : ℤ) * (2014 - (c : ℤ)) ≤ 1007 ^ 2 := by
    nlinarith [sq_nonneg ((c : ℤ) - 1007)]
  rw [abs_le]
  constructor <;> linarith
