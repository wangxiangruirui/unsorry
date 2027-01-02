import Mathlib

def valid_n : Set ℕ := { n : ℕ |
  ∀ s : Finset (Fin 1000 × Fin 1000),
    s.card = n →
      ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s,
        a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        a.1 = b.1 ∧ a.2 = c.2}

theorem usamo_2000_p4 : IsLeast valid_n ((1999) : ℕ+ ).1 := by
  classical
  refine ⟨?_, ?_⟩
  · intro s hs
    have hs' : s.card = 1999 := hs
    by_contra hno
    have hnot : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
        a ≠ b → b ≠ c → a ≠ c → a.1 = b.1 → a.2 ≠ c.2 := by
      intro a ha b hb c hc hab hbc hac h1 h2
      exact hno ⟨a, ha, b, hb, c, hc, hab, hbc, hac, h1, h2⟩
    let R : Finset (Fin 1000 × Fin 1000) := s.filter (fun a => ∀ b ∈ s, b.1 = a.1 → b = a)
    let C : Finset (Fin 1000 × Fin 1000) := s \ R
    have hC_uniq : ∀ a ∈ C, ∀ c ∈ s, c.2 = a.2 → c = a := by
      intro a ha c hc h2
      have ha_s : a ∈ s := (Finset.mem_sdiff.mp ha).1
      have ha_nR : a ∉ R := (Finset.mem_sdiff.mp ha).2
      have hex_b : ∃ b ∈ s, b.1 = a.1 ∧ b ≠ a := by
        by_contra h
        apply ha_nR
        refine Finset.mem_filter.mpr ⟨ha_s, fun b hb h1 => ?_⟩
        by_contra hne
        exact h ⟨b, hb, h1, hne⟩
      obtain ⟨b, hb_s, hb1, hba⟩ := hex_b
      by_contra hca
      have hbc : b ≠ c := by
        intro hEq
        apply hba
        exact Prod.ext hb1 (by rw [hEq, h2])
      exact hnot a ha_s b hb_s c hc hba.symm hbc (Ne.symm hca) hb1.symm h2.symm
    have hR_inj : Set.InjOn Prod.fst (R : Set (Fin 1000 × Fin 1000)) := by
      intro x hx y hy hxy
      exact ((Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).1 hxy.symm).symm
    have hC_inj : Set.InjOn Prod.snd (C : Set (Fin 1000 × Fin 1000)) := by
      intro x hx y hy hxy
      exact (hC_uniq x hx y (Finset.mem_sdiff.mp hy).1 hxy.symm).symm
    have hsum : C.card + R.card = s.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ s)
    have hR_le : R.card ≤ 1000 := by
      rw [← Finset.card_image_of_injOn hR_inj]
      calc (R.image Prod.fst).card ≤ (Finset.univ : Finset (Fin 1000)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 1000 := by simp
    have hC_le : C.card ≤ 1000 := by
      rw [← Finset.card_image_of_injOn hC_inj]
      calc (C.image Prod.snd).card ≤ (Finset.univ : Finset (Fin 1000)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 1000 := by simp
    by_cases hR0 : R = ∅
    · rw [hR0, Finset.card_empty, add_zero] at hsum
      omega
    · by_cases hC0 : C = ∅
      · rw [hC0, Finset.card_empty, zero_add] at hsum
        omega
      · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hR0
        obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hC0
        have hy₀_not : y₀.1 ∉ R.image Prod.fst := by
          intro hmem
          obtain ⟨x, hxR, hx1⟩ := Finset.mem_image.mp hmem
          have hEq : y₀ = x := (Finset.mem_filter.mp hxR).2 y₀ (Finset.mem_sdiff.mp hy₀).1 hx1.symm
          exact (Finset.mem_sdiff.mp hy₀).2 (hEq ▸ hxR)
        have hx₀_not : x₀.2 ∉ C.image Prod.snd := by
          intro hmem
          obtain ⟨y, hyC, hy2⟩ := Finset.mem_image.mp hmem
          have hEq : x₀ = y := hC_uniq y hyC x₀ (Finset.mem_filter.mp hx₀).1 hy2.symm
          exact (Finset.mem_sdiff.mp hyC).2 (hEq ▸ hx₀)
        have hR_le999 : R.card ≤ 999 := by
          rw [← Finset.card_image_of_injOn hR_inj]
          have hsub : R.image Prod.fst ⊆ Finset.univ.erase y₀.1 := by
            intro r hr
            exact Finset.mem_erase.mpr ⟨fun heq => hy₀_not (heq ▸ hr), Finset.mem_univ r⟩
          calc (R.image Prod.fst).card ≤ (Finset.univ.erase y₀.1).card := Finset.card_le_card hsub
            _ = 999 := by simp
        have hC_le999 : C.card ≤ 999 := by
          rw [← Finset.card_image_of_injOn hC_inj]
          have hsub : C.image Prod.snd ⊆ Finset.univ.erase x₀.2 := by
            intro c hc
            exact Finset.mem_erase.mpr ⟨fun heq => hx₀_not (heq ▸ hc), Finset.mem_univ c⟩
          calc (C.image Prod.snd).card ≤ (Finset.univ.erase x₀.2).card := Finset.card_le_card hsub
            _ = 999 := by simp
        omega
  · intro n hn
    by_contra hlt
    have hn_le : n ≤ 1998 := by
      change ¬ 1999 ≤ n at hlt
      omega
    let S₁ : Finset (Fin 1000 × Fin 1000) :=
      (Finset.univ.erase (0 : Fin 1000)).image (fun j => ((0 : Fin 1000), j))
    let S₂ : Finset (Fin 1000 × Fin 1000) :=
      (Finset.univ.erase (0 : Fin 1000)).image (fun i => (i, (0 : Fin 1000)))
    let S₀ : Finset (Fin 1000 × Fin 1000) := S₁ ∪ S₂
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hx2
      have h0 : i = 0 := congrArg Prod.fst heq
      exact (Finset.mem_erase.mp hi).1 h0
    have hS₁ : S₁.card = 999 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
      simp
    have hS₂ : S₂.card = 999 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
      simp
    have hS₀ : S₀.card = 1998 := by
      rw [Finset.card_union_of_disjoint hdisj, hS₁, hS₂]
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq (by omega : n ≤ S₀.card)
    obtain ⟨a, ha, b, hb, c, hc, hab, -, hac, h1, h2⟩ := hn s hs_card
    have ha0 := hs_sub ha
    have hb0 := hs_sub hb
    have hc0 := hs_sub hc
    rcases Finset.mem_union.mp ha0 with ha1 | ha2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha1
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      rcases Finset.mem_union.mp hc0 with hc1 | hc2
      · obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hc1
        dsimp only at h2
        exact hac (Prod.ext rfl h2)
      · obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hc2
        dsimp only at h2
        exact hj0 h2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha2
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      rcases Finset.mem_union.mp hb0 with hb1 | hb2
      · obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hb1
        dsimp only at h1
        exact hi0 h1
      · obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hb2
        dsimp only at h1
        exact hab (Prod.ext h1 rfl)
