import Mathlib

open Nat

theorem putnam_2002_a3 (n Tn : ℤ)
(hn : n ≥ 2)
(hTn : Tn = Set.ncard {S : Set ℤ | S ⊆ Set.Icc 1 n ∧ Nonempty S ∧ ∃ k : ℤ, k = ((1 : ℝ) / S.ncard) * (∑' s : S, s.1)})
: Even (Tn - n) := by
  classical
  let I : Finset ℤ := Finset.Icc 1 n
  have hI_coe : (I : Set ℤ) = Set.Icc 1 n := by
    ext x
    simp [I]
  have hI_card : (I.card : ℤ) = n := by
    simp only [I, Int.card_Icc]
    omega
  let G : Finset (Finset ℤ) :=
    I.powerset.filter (fun A => A.Nonempty ∧ ∃ k : ℤ, ∑ s ∈ A, s = k * (A.card : ℤ))
  have hset_eq :
      {S : Set ℤ | S ⊆ Set.Icc 1 n ∧ Nonempty S ∧
        ∃ k : ℤ, (k : ℝ) = ((1 : ℝ) / (S.ncard : ℝ)) * ((∑' s : S, s.1 : ℤ) : ℝ)} =
      ((G.image (fun A : Finset ℤ => (A : Set ℤ)) : Finset (Set ℤ)) : Set (Set ℤ)) := by
    ext S
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image, G, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hne, k, hk⟩
      have hfin : S.Finite := (Set.finite_Icc 1 n).subset hsub
      let A : Finset ℤ := hfin.toFinset
      have hA_coe : (A : Set ℤ) = S := hfin.coe_toFinset
      refine ⟨A, ⟨?_, ?_, k, ?_⟩, hA_coe⟩
      · intro x hx
        have hxS : x ∈ S := hfin.mem_toFinset.mp hx
        exact Finset.mem_Icc.mpr (hsub hxS)
      · rcases hne with ⟨x, hx⟩
        exact ⟨x, hfin.mem_toFinset.mpr hx⟩
      · have hcard : (S.ncard : ℝ) = (A.card : ℝ) := by
          rw [← hA_coe, Set.ncard_coe_finset]
        have htsum : (∑' s : S, s.1) = ∑ s ∈ A, s := by
          rw [← hA_coe, tsum_fintype]
          exact Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_coe.mp x.2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, Finset.mem_coe.mpr hb⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hcard, htsum] at hk
        have hA_pos : (0 : ℝ) < (A.card : ℝ) := by
          rcases hne with ⟨x, hx⟩
          have : 0 < A.card := Finset.card_pos.mpr ⟨x, hfin.mem_toFinset.mpr hx⟩
          exact_mod_cast this
        have hmul : (k : ℝ) * (A.card : ℝ) = ((∑ s ∈ A, s : ℤ) : ℝ) := by
          rw [hk]
          field_simp [ne_of_gt hA_pos]
        exact_mod_cast hmul.symm
    · rintro ⟨A, ⟨hsub, hne, k, hk⟩, rfl⟩
      refine ⟨?_, ?_, k, ?_⟩
      · intro x hx
        exact hI_coe ▸ hsub hx
      · rcases hne with ⟨x, hx⟩
        exact ⟨⟨x, hx⟩⟩
      · have hcard : ((A : Set ℤ).ncard : ℝ) = (A.card : ℝ) := by
          rw [Set.ncard_coe_finset]
        have htsum : (∑' s : (A : Set ℤ), s.1) = ∑ s ∈ A, s := by
          rw [tsum_fintype]
          exact Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_coe.mp x.2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, Finset.mem_coe.mpr hb⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hcard, htsum]
        have hA_pos : (0 : ℝ) < (A.card : ℝ) := by
          have : 0 < A.card := Finset.card_pos.mpr hne
          exact_mod_cast this
        have hkR : ((∑ s ∈ A, s : ℤ) : ℝ) = (k : ℝ) * (A.card : ℝ) := by exact_mod_cast hk
        rw [hkR]
        field_simp [ne_of_gt hA_pos]
  have hTn_eq : Tn = (G.card : ℤ) := by
    rw [hTn, hset_eq, Set.ncard_coe_finset,
      Finset.card_image_of_injective G Finset.coe_injective]
  let G1 : Finset (Finset ℤ) := G.filter (fun A => A.card = 1)
  let G2 : Finset (Finset ℤ) := G.filter (fun A => 2 ≤ A.card)
  have hG_union : G1 ∪ G2 = G := by
    ext A
    simp only [Finset.mem_union, Finset.mem_filter, G1, G2]
    constructor
    · rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> exact hA
    · intro hA
      have hne : A.Nonempty := (Finset.mem_filter.mp hA).2.1
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr hne
      rcases (show A.card = 1 ∨ 2 ≤ A.card by omega) with h1 | h2
      · exact Or.inl ⟨hA, h1⟩
      · exact Or.inr ⟨hA, h2⟩
  have hG_disj : Disjoint G1 G2 := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    have c1 : A.card = 1 := (Finset.mem_filter.mp h1).2
    have c2 : 2 ≤ A.card := (Finset.mem_filter.mp h2).2
    omega
  have hG1_eq : G1 = I.image (fun x : ℤ => ({x} : Finset ℤ)) := by
    ext A
    simp only [G1, G, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨⟨hsub, _, _⟩, hcard⟩
      rcases Finset.card_eq_one.mp hcard with ⟨x, rfl⟩
      exact ⟨x, hsub (Finset.mem_singleton_self x), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨Finset.singleton_subset_iff.mpr hx, Finset.singleton_nonempty x, x, ?_⟩,
        Finset.card_singleton x⟩
      simp
  have hG1_card : (G1.card : ℤ) = n := by
    rw [hG1_eq, Finset.card_image_of_injective I Finset.singleton_injective, hI_card]
  have hG_card : (G.card : ℤ) = (G1.card : ℤ) + (G2.card : ℤ) := by
    have : G.card = G1.card + G2.card := by
      rw [← hG_union, Finset.card_union_of_disjoint hG_disj]
    exact_mod_cast this
  let μ : Finset ℤ → ℤ := fun A => (∑ s ∈ A, s) / (A.card : ℤ)
  have hμ_spec : ∀ A ∈ G, ∑ s ∈ A, s = μ A * (A.card : ℤ) := by
    intro A hA
    rcases (Finset.mem_filter.mp hA).2 with ⟨hne, k, hk⟩
    have hc : (A.card : ℤ) ≠ 0 := by
      have : 0 < A.card := Finset.card_pos.mpr hne
      omega
    have hμk : μ A = k := by
      dsimp only [μ]
      rw [hk, Int.mul_ediv_cancel _ hc]
    rw [hμk, hk]
  have hμ_mem_I : ∀ A ∈ G, μ A ∈ I := by
    intro A hA
    have hsub : A ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hne : A.Nonempty := (Finset.mem_filter.mp hA).2.1
    have hpos : (0 : ℤ) < (A.card : ℤ) := by
      have : 0 < A.card := Finset.card_pos.mpr hne
      omega
    have hlo : (A.card : ℤ) ≤ ∑ s ∈ A, s := by
      have h1 : ∑ _s ∈ A, (1 : ℤ) ≤ ∑ s ∈ A, s :=
        Finset.sum_le_sum fun s hs => (Finset.mem_Icc.mp (hsub hs)).1
      simpa using h1
    have hhi : ∑ s ∈ A, s ≤ (A.card : ℤ) * n := by
      have h1 : ∑ s ∈ A, s ≤ ∑ _s ∈ A, n :=
        Finset.sum_le_sum fun s hs => (Finset.mem_Icc.mp (hsub hs)).2
      simpa using h1
    have hsum := hμ_spec A hA
    rw [hsum] at hlo hhi
    simp only [I, Finset.mem_Icc]
    constructor <;> nlinarith
  let G2_out : Finset (Finset ℤ) := G2.filter (fun A => μ A ∉ A)
  let G2_in : Finset (Finset ℤ) := G2.filter (fun A => μ A ∈ A)
  have hG2_card : G2.card = G2_out.card + G2_in.card := by
    have hunion : G2_out ∪ G2_in = G2 := by
      ext A
      simp only [Finset.mem_union, Finset.mem_filter, G2_out, G2_in]
      tauto
    have hdisj : Disjoint G2_out G2_in := by
      rw [Finset.disjoint_left]
      intro A h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hbij : G2_out.card = G2_in.card := by
    refine Finset.card_bij (fun A _ => insert (μ A) A) ?_ ?_ ?_
    · intro A hA
      have hAG2 : A ∈ G2 := (Finset.mem_filter.mp hA).1
      have hnot : μ A ∉ A := (Finset.mem_filter.mp hA).2
      have hAG : A ∈ G := (Finset.mem_filter.mp hAG2).1
      have hAcard : 2 ≤ A.card := (Finset.mem_filter.mp hAG2).2
      have hsub : A ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hAG).1
      have hsumA : ∑ s ∈ A, s = μ A * (A.card : ℤ) := hμ_spec A hAG
      have hcard_ins : (insert (μ A) A).card = A.card + 1 := Finset.card_insert_of_notMem hnot
      have hsum_ins : ∑ s ∈ insert (μ A) A, s = μ A * ((insert (μ A) A).card : ℤ) := by
        rw [Finset.sum_insert hnot, hsumA, hcard_ins]
        push_cast
        ring
      have hμ_ins : μ (insert (μ A) A) = μ A := by
        dsimp only [μ]
        rw [hsum_ins, Int.mul_ediv_cancel _ (by omega : ((insert (μ A) A).card : ℤ) ≠ 0)]
      simp only [G2_in, G2, G, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨⟨Finset.insert_subset (hμ_mem_I A hAG) hsub,
        Finset.insert_nonempty _ _, μ A, hsum_ins⟩, by omega⟩, ?_⟩
      rw [hμ_ins]
      exact Finset.mem_insert_self _ _
    · intro A1 hA1 A2 hA2 heq
      dsimp only at heq
      have h1G : A1 ∈ G := (Finset.mem_filter.mp (Finset.mem_filter.mp hA1).1).1
      have h2G : A2 ∈ G := (Finset.mem_filter.mp (Finset.mem_filter.mp hA2).1).1
      have h1not : μ A1 ∉ A1 := (Finset.mem_filter.mp hA1).2
      have h2not : μ A2 ∉ A2 := (Finset.mem_filter.mp hA2).2
      have hμ1 : μ (insert (μ A1) A1) = μ A1 := by
        have hsum : ∑ s ∈ insert (μ A1) A1, s = μ A1 * ((insert (μ A1) A1).card : ℤ) := by
          rw [Finset.sum_insert h1not, hμ_spec A1 h1G, Finset.card_insert_of_notMem h1not]
          push_cast; ring
        have hc : ((insert (μ A1) A1).card : ℤ) ≠ 0 := by
          rw [Finset.card_insert_of_notMem h1not]; omega
        dsimp only [μ]; rw [hsum, Int.mul_ediv_cancel _ hc]
      have hμ2 : μ (insert (μ A2) A2) = μ A2 := by
        have hsum : ∑ s ∈ insert (μ A2) A2, s = μ A2 * ((insert (μ A2) A2).card : ℤ) := by
          rw [Finset.sum_insert h2not, hμ_spec A2 h2G, Finset.card_insert_of_notMem h2not]
          push_cast; ring
        have hc : ((insert (μ A2) A2).card : ℤ) ≠ 0 := by
          rw [Finset.card_insert_of_notMem h2not]; omega
        dsimp only [μ]; rw [hsum, Int.mul_ediv_cancel _ hc]
      have hμ_eq : μ A1 = μ A2 := by rw [← hμ1, ← hμ2, heq]
      calc A1 = (insert (μ A1) A1).erase (μ A1) := (Finset.erase_insert h1not).symm
        _ = (insert (μ A2) A2).erase (μ A2) := by rw [heq, hμ_eq]
        _ = A2 := Finset.erase_insert h2not
    · intro B hB
      have hBG2 : B ∈ G2 := (Finset.mem_filter.mp hB).1
      have hmem : μ B ∈ B := (Finset.mem_filter.mp hB).2
      have hBG : B ∈ G := (Finset.mem_filter.mp hBG2).1
      have hBcard : 2 ≤ B.card := (Finset.mem_filter.mp hBG2).2
      have hsub : B ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hBG).1
      have hsumB : ∑ s ∈ B, s = μ B * (B.card : ℤ) := hμ_spec B hBG
      let A := B.erase (μ B)
      have hAcard_eq : A.card = B.card - 1 := Finset.card_erase_of_mem hmem
      have hBcard_ge3 : 3 ≤ B.card := by
        by_contra hlt
        have hB2 : B.card = 2 := by omega
        have hA1 : A.card = 1 := by omega
        rcases Finset.card_eq_one.mp hA1 with ⟨a, ha⟩
        have hBa : B = insert (μ B) {a} := by
          rw [← ha]
          exact (Finset.insert_erase hmem).symm
        have ha_ne : μ B ∉ ({a} : Finset ℤ) := by
          rw [← ha]
          exact Finset.notMem_erase (μ B) B
        have hsum2 : ∑ s ∈ B, s = μ B + a := by
          conv_lhs => rw [hBa]
          rw [Finset.sum_insert ha_ne, Finset.sum_singleton]
        rw [hB2] at hsumB
        push_cast at hsumB
        have : a = μ B := by linarith
        exact ha_ne (Finset.mem_singleton.mpr this.symm)
      have hAcard_ge2 : 2 ≤ A.card := by omega
      have hsumA : ∑ s ∈ A, s = μ B * (A.card : ℤ) := by
        have h1 : ∑ s ∈ A, s + μ B = ∑ s ∈ B, s := Finset.sum_erase_add B _ hmem
        have h2 : (A.card : ℤ) + 1 = (B.card : ℤ) := by omega
        rw [← h2] at hsumB
        linarith [show μ B * ((A.card : ℤ) + 1) = μ B * (A.card : ℤ) + μ B by ring]
      have hμA : μ A = μ B := by
        dsimp only [μ]
        rw [hsumA, Int.mul_ediv_cancel _ (by omega : (A.card : ℤ) ≠ 0)]
      refine ⟨A, ?_, ?_⟩
      · simp only [G2_out, G2, G, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨⟨Finset.Subset.trans (Finset.erase_subset _ _) hsub,
          Finset.card_pos.mp (by omega), μ B, hsumA⟩, hAcard_ge2⟩, ?_⟩
        rw [hμA]
        exact Finset.notMem_erase (μ B) B
      · dsimp only
        rw [hμA]
        exact Finset.insert_erase hmem
  refine ⟨(G2_out.card : ℤ), ?_⟩
  have h2 : (G2.card : ℤ) = (G2_out.card : ℤ) + (G2_out.card : ℤ) := by
    have : G2.card = G2_out.card + G2_out.card := by rw [hG2_card, hbij]
    exact_mod_cast this
  linarith
