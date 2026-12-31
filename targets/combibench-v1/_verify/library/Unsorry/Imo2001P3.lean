import Mathlib

def solved_by_at_least_three {n : ℕ} (problem : ℕ) (solved_problems: Fin n → Finset ℕ) : Prop :=
  ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ problem ∈ solved_problems a ∩ solved_problems b ∩ solved_problems c

private lemma solved_by_at_least_three_of_card {n : ℕ} (p : ℕ) (f : Fin n → Finset ℕ)
    (hcard : 3 ≤ (Finset.univ.filter fun x => p ∈ f x).card) :
    solved_by_at_least_three p f := by
  set S := Finset.univ.filter fun x : Fin n => p ∈ f x
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hS1 : 2 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
  have hS2 : 1 ≤ ((S.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcS : c ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  refine ⟨a, b, c, hba.symm, hcb.symm, hca.symm, ?_⟩
  simp only [Finset.mem_inter]
  exact ⟨⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hbS).2⟩, (Finset.mem_filter.mp hcS).2⟩

theorem imo_2001_p3 (solved_problems_girls: Fin 21 → Finset ℕ)
    (solved_problems_boys: Fin 21 → Finset ℕ)
    (h_max_6_girls: ∀ girl: Fin 21, (solved_problems_girls girl).card ≤ 6)
    (h_max_6_boys: ∀ boy: Fin 21, (solved_problems_boys boy).card ≤ 6)
    (h_pairs: ∀ boy girl: Fin 21, solved_problems_boys boy ∩ solved_problems_girls girl ≠ ∅):
    ∃ problem: ℕ, solved_by_at_least_three problem solved_problems_girls ∧
    solved_by_at_least_three problem solved_problems_boys := by
  classical
  by_contra hnone
  push_neg at hnone
  let boyRare : ℕ → Prop := fun p =>
    (Finset.univ.filter fun b : Fin 21 => p ∈ solved_problems_boys b).card ≤ 2
  let girlRare : ℕ → Prop := fun p =>
    (Finset.univ.filter fun g : Fin 21 => p ∈ solved_problems_girls g).card ≤ 2
  have hcover_prob : ∀ p : ℕ, boyRare p ∨ girlRare p := by
    intro p
    by_contra hnot
    push_neg at hnot
    have hg3 : 3 ≤ (Finset.univ.filter fun g : Fin 21 => p ∈ solved_problems_girls g).card := by
      dsimp only [girlRare] at hnot; omega
    have hb3 : 3 ≤ (Finset.univ.filter fun b : Fin 21 => p ∈ solved_problems_boys b).card := by
      dsimp only [boyRare] at hnot; omega
    exact hnone p (solved_by_at_least_three_of_card p solved_problems_girls hg3)
      (solved_by_at_least_three_of_card p solved_problems_boys hb3)
  have hgirls_rare_le5 : ∀ g : Fin 21, ((solved_problems_girls g).filter boyRare).card ≤ 5 := by
    intro g
    have h6 := h_max_6_girls g
    by_contra hgt
    have heq_card : ((solved_problems_girls g).filter boyRare).card = (solved_problems_girls g).card := by
      have hle := Finset.card_filter_le (solved_problems_girls g) boyRare
      omega
    have hall_rare : ∀ p ∈ solved_problems_girls g, boyRare p := by
      have hsub : (solved_problems_girls g).filter boyRare = solved_problems_girls g :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq heq_card.symm)
      intro p hp
      rw [← hsub] at hp
      exact (Finset.mem_filter.mp hp).2
    have hcov : (Finset.univ : Finset (Fin 21)) ⊆
        (solved_problems_girls g).biUnion fun p =>
          Finset.univ.filter fun b : Fin 21 => p ∈ solved_problems_boys b := by
      intro b _
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr (h_pairs b g)
      rcases Finset.mem_inter.mp hp with ⟨hpb, hpg⟩
      exact Finset.mem_biUnion.mpr ⟨p, hpg, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpb⟩⟩
    have h21 : 21 ≤ 12 := by
      calc 21 = (Finset.univ : Finset (Fin 21)).card := by rw [Finset.card_univ, Fintype.card_fin]
        _ ≤ ((solved_problems_girls g).biUnion fun p =>
              Finset.univ.filter fun b : Fin 21 => p ∈ solved_problems_boys b).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ p ∈ solved_problems_girls g,
              (Finset.univ.filter fun b : Fin 21 => p ∈ solved_problems_boys b).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ solved_problems_girls g, 2 :=
            Finset.sum_le_sum fun p hp => hall_rare p hp
        _ = (solved_problems_girls g).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 12 := by omega
    omega
  have hboys_rare_le5 : ∀ b : Fin 21, ((solved_problems_boys b).filter girlRare).card ≤ 5 := by
    intro b
    have h6 := h_max_6_boys b
    by_contra hgt
    have heq_card : ((solved_problems_boys b).filter girlRare).card = (solved_problems_boys b).card := by
      have hle := Finset.card_filter_le (solved_problems_boys b) girlRare
      omega
    have hall_rare : ∀ p ∈ solved_problems_boys b, girlRare p := by
      have hsub : (solved_problems_boys b).filter girlRare = solved_problems_boys b :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq heq_card.symm)
      intro p hp
      rw [← hsub] at hp
      exact (Finset.mem_filter.mp hp).2
    have hcov : (Finset.univ : Finset (Fin 21)) ⊆
        (solved_problems_boys b).biUnion fun p =>
          Finset.univ.filter fun g : Fin 21 => p ∈ solved_problems_girls g := by
      intro g _
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr (h_pairs b g)
      rcases Finset.mem_inter.mp hp with ⟨hpb, hpg⟩
      exact Finset.mem_biUnion.mpr ⟨p, hpb, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hpg⟩⟩
    have h21 : 21 ≤ 12 := by
      calc 21 = (Finset.univ : Finset (Fin 21)).card := by rw [Finset.card_univ, Fintype.card_fin]
        _ ≤ ((solved_problems_boys b).biUnion fun p =>
              Finset.univ.filter fun g : Fin 21 => p ∈ solved_problems_girls g).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ p ∈ solved_problems_boys b,
              (Finset.univ.filter fun g : Fin 21 => p ∈ solved_problems_girls g).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ solved_problems_boys b, 2 :=
            Finset.sum_le_sum fun p hp => hall_rare p hp
        _ = (solved_problems_boys b).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 12 := by omega
    omega
  let S_red : Finset (Fin 21 × Fin 21) := Finset.univ.filter fun bg =>
    ∃ p ∈ solved_problems_boys bg.1 ∩ solved_problems_girls bg.2, boyRare p
  let S_blue : Finset (Fin 21 × Fin 21) := Finset.univ.filter fun bg =>
    ∃ p ∈ solved_problems_boys bg.1 ∩ solved_problems_girls bg.2, girlRare p
  have hunion : S_red ∪ S_blue = Finset.univ := by
    ext ⟨b, g⟩
    simp only [S_red, S_blue, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr (h_pairs b g)
    rcases hcover_prob p with hr | hb
    · exact Or.inl ⟨p, hp, hr⟩
    · exact Or.inr ⟨p, hp, hb⟩
  have hred_le : S_red.card ≤ 210 := by
    have hsub : S_red ⊆ (Finset.univ : Finset (Fin 21)).biUnion fun g =>
        ((solved_problems_girls g).filter boyRare).biUnion fun p =>
          (Finset.univ.filter fun b : Fin 21 => p ∈ solved_problems_boys b).image fun b => (b, g) := by
      intro ⟨b, g⟩ hbg
      rcases (Finset.mem_filter.mp hbg).2 with ⟨p, hp, hr⟩
      rcases Finset.mem_inter.mp hp with ⟨hpb, hpg⟩
      refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hpg, hr⟩, Finset.mem_image.mpr
          ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpb⟩, rfl⟩⟩⟩
    calc S_red.card
        ≤ ((Finset.univ : Finset (Fin 21)).biUnion fun g =>
            ((solved_problems_girls g).filter boyRare).biUnion fun p =>
              (Finset.univ.filter fun b : Fin 21 => p ∈ solved_problems_boys b).image fun b => (b, g)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ g : Fin 21, (((solved_problems_girls g).filter boyRare).biUnion fun p =>
              (Finset.univ.filter fun b : Fin 21 => p ∈ solved_problems_boys b).image fun b => (b, g)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ g : Fin 21, ∑ p ∈ (solved_problems_girls g).filter boyRare,
              ((Finset.univ.filter fun b : Fin 21 => p ∈ solved_problems_boys b).image fun b => (b, g)).card :=
          Finset.sum_le_sum fun g _ => Finset.card_biUnion_le
      _ ≤ ∑ g : Fin 21, ∑ _p ∈ (solved_problems_girls g).filter boyRare, 2 := by
          refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun p hp => ?_
          calc ((Finset.univ.filter fun b : Fin 21 => p ∈ solved_problems_boys b).image fun b => (b, g)).card
              ≤ (Finset.univ.filter fun b : Fin 21 => p ∈ solved_problems_boys b).card := Finset.card_image_le
            _ ≤ 2 := (Finset.mem_filter.mp hp).2
      _ ≤ ∑ _g : Fin 21, 10 := by
          refine Finset.sum_le_sum fun g _ => ?_
          rw [Finset.sum_const, smul_eq_mul]
          have := hgirls_rare_le5 g
          omega
      _ = 210 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hblue_le : S_blue.card ≤ 210 := by
    have hsub : S_blue ⊆ (Finset.univ : Finset (Fin 21)).biUnion fun b =>
        ((solved_problems_boys b).filter girlRare).biUnion fun p =>
          (Finset.univ.filter fun g : Fin 21 => p ∈ solved_problems_girls g).image fun g => (b, g) := by
      intro ⟨b, g⟩ hbg
      rcases (Finset.mem_filter.mp hbg).2 with ⟨p, hp, hr⟩
      rcases Finset.mem_inter.mp hp with ⟨hpb, hpg⟩
      refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hpb, hr⟩, Finset.mem_image.mpr
          ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hpg⟩, rfl⟩⟩⟩
    calc S_blue.card
        ≤ ((Finset.univ : Finset (Fin 21)).biUnion fun b =>
            ((solved_problems_boys b).filter girlRare).biUnion fun p =>
              (Finset.univ.filter fun g : Fin 21 => p ∈ solved_problems_girls g).image fun g => (b, g)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b : Fin 21, (((solved_problems_boys b).filter girlRare).biUnion fun p =>
              (Finset.univ.filter fun g : Fin 21 => p ∈ solved_problems_girls g).image fun g => (b, g)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ b : Fin 21, ∑ p ∈ (solved_problems_boys b).filter girlRare,
              ((Finset.univ.filter fun g : Fin 21 => p ∈ solved_problems_girls g).image fun g => (b, g)).card :=
          Finset.sum_le_sum fun b _ => Finset.card_biUnion_le
      _ ≤ ∑ b : Fin 21, ∑ _p ∈ (solved_problems_boys b).filter girlRare, 2 := by
          refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun p hp => ?_
          calc ((Finset.univ.filter fun g : Fin 21 => p ∈ solved_problems_girls g).image fun g => (b, g)).card
              ≤ (Finset.univ.filter fun g : Fin 21 => p ∈ solved_problems_girls g).card := Finset.card_image_le
            _ ≤ 2 := (Finset.mem_filter.mp hp).2
      _ ≤ ∑ _b : Fin 21, 10 := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [Finset.sum_const, smul_eq_mul]
          have := hboys_rare_le5 b
          omega
      _ = 210 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h441 : (Finset.univ : Finset (Fin 21 × Fin 21)).card = 441 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hle := Finset.card_union_le S_red S_blue
  rw [hunion, h441] at hle
  omega
