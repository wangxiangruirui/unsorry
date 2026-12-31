import Mathlib

open Filter Topology Nat

private def mkMat (a b c d : ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of ![![a, b], ![c, d]]

private lemma mkMat_inj {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (h : mkMat a₁ b₁ c₁ d₁ = mkMat a₂ b₂ c₂ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [mkMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
  exact ⟨h00, h01, h10, h11⟩

private lemma mkMat_diag_comm (a₁ d₁ a₂ d₂ : ℕ) :
    mkMat a₁ 0 0 d₁ * mkMat a₂ 0 0 d₂ = mkMat a₂ 0 0 d₂ * mkMat a₁ 0 0 d₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mkMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma mkMat_upper_comm (a₁ b₁ a₂ b₂ : ℕ) :
    mkMat a₁ b₁ 0 a₁ * mkMat a₂ b₂ 0 a₂ = mkMat a₂ b₂ 0 a₂ * mkMat a₁ b₁ 0 a₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mkMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma putnam_1990_b3_aux (Q : Finset ℕ) (hQ_card : Q.card = 15) (h0Q : 0 ∈ Q)
    (S : Set (Matrix (Fin 2) (Fin 2) ℕ))
    (hentry : ∀ A ∈ S, ∀ i j : Fin 2, A i j ∈ Q)
    (hcard : S.encard > 50387) :
    ∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧ A * B = B * A := by
  let Q' : Finset ℕ := Q.erase 0
  have hQ'_card : Q'.card = 14 := by
    rw [Finset.card_erase_of_mem h0Q, hQ_card]
  let U : Finset (Matrix (Fin 2) (Fin 2) ℕ) :=
    (Q ×ˢ (Q ×ˢ (Q ×ˢ Q))).image (fun p => mkMat p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hU_card : U.card = 50625 := by
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_product, hQ_card]
    · intro p₁ p₂ h
      obtain ⟨h1, h2, h3, h4⟩ := mkMat_inj h
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  let D : Finset (Matrix (Fin 2) (Fin 2) ℕ) :=
    (Q ×ˢ Q).image (fun p => mkMat p.1 0 0 p.2)
  have hD_card : D.card = 225 := by
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_product, hQ_card]
    · intro p₁ p₂ h
      obtain ⟨h1, _, _, h4⟩ := mkMat_inj h
      exact Prod.ext h1 h4
  let T : Finset (Matrix (Fin 2) (Fin 2) ℕ) :=
    (Q ×ˢ Q').image (fun p => mkMat p.1 p.2 0 p.1)
  have hT_card : T.card = 210 := by
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_product, hQ_card, hQ'_card]
    · intro p₁ p₂ h
      obtain ⟨h1, h2, _, _⟩ := mkMat_inj h
      exact Prod.ext h1 h2
  have hD_sub : D ⊆ U := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨⟨a, d⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨ha, hd⟩
    exact Finset.mem_image.mpr ⟨(a, 0, 0, d),
      Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨h0Q, Finset.mem_product.mpr ⟨h0Q, hd⟩⟩⟩,
      rfl⟩
  have hT_sub : T ⊆ U := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨⟨a, b⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    have hbQ : b ∈ Q := Finset.mem_of_mem_erase hb
    exact Finset.mem_image.mpr ⟨(a, b, 0, a),
      Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hbQ, Finset.mem_product.mpr ⟨h0Q, ha⟩⟩⟩,
      rfl⟩
  have hDT_disj : Disjoint D T := by
    refine Finset.disjoint_left.mpr fun A hAD hAT => ?_
    rcases Finset.mem_image.mp hAD with ⟨⟨a₁, d₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hAT with ⟨⟨a₂, b₂⟩, hp, heq⟩
    obtain ⟨_, hb0, _, _⟩ := mkMat_inj heq
    have hbne : b₂ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
    exact hbne hb0
  have hSU : S ⊆ (U : Set (Matrix (Fin 2) (Fin 2) ℕ)) := by
    intro A hA
    have hA_eq : A = mkMat (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mkMat]
    rw [Finset.mem_coe, hA_eq]
    exact Finset.mem_image.mpr ⟨(A 0 0, A 0 1, A 1 0, A 1 1),
      Finset.mem_product.mpr ⟨hentry A hA 0 0,
        Finset.mem_product.mpr ⟨hentry A hA 0 1,
          Finset.mem_product.mpr ⟨hentry A hA 1 0, hentry A hA 1 1⟩⟩⟩,
      rfl⟩
  have hS_fin : S.Finite := U.finite_toSet.subset hSU
  let Sfin : Finset (Matrix (Fin 2) (Fin 2) ℕ) := hS_fin.toFinset
  have hS_card : 50387 < Sfin.card := by
    have henc : S.encard = (Sfin.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      congr 1
      exact (Set.Finite.coe_toFinset hS_fin).symm
    rw [henc] at hcard
    exact ENat.coe_lt_coe.mp hcard
  by_contra hcontra
  push_neg at hcontra
  have hSD_le : (Sfin ∩ D).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun A hA B hB => ?_
    by_contra hne
    have hAS : A ∈ S := hS_fin.mem_toFinset.mp (Finset.mem_inter.mp hA).1
    have hBS : B ∈ S := hS_fin.mem_toFinset.mp (Finset.mem_inter.mp hB).1
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hA).2 with ⟨⟨a₁, d₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hB).2 with ⟨⟨a₂, d₂⟩, _, rfl⟩
    exact hcontra _ hAS _ hBS hne (mkMat_diag_comm a₁ d₁ a₂ d₂)
  have hST_le : (Sfin ∩ T).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun A hA B hB => ?_
    by_contra hne
    have hAS : A ∈ S := hS_fin.mem_toFinset.mp (Finset.mem_inter.mp hA).1
    have hBS : B ∈ S := hS_fin.mem_toFinset.mp (Finset.mem_inter.mp hB).1
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hA).2 with ⟨⟨a₁, b₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hB).2 with ⟨⟨a₂, b₂⟩, _, rfl⟩
    exact hcontra _ hAS _ hBS hne (mkMat_upper_comm a₁ b₁ a₂ b₂)
  have hSfin_sub : Sfin ⊆ (Sfin ∩ D) ∪ (Sfin ∩ T) ∪ (U \ (D ∪ T)) := by
    intro A hA
    by_cases hAD : A ∈ D
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hA, hAD⟩))
    · by_cases hAT : A ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hA, hAT⟩))
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
        · exact Finset.mem_coe.mp (hSU (hS_fin.mem_toFinset.mp hA))
        · simp [hAD, hAT]
  have hDT_sub : D ∪ T ⊆ U := Finset.union_subset hD_sub hT_sub
  have hDT_card : (D ∪ T).card = 435 := by
    rw [Finset.card_union_of_disjoint hDT_disj, hD_card, hT_card]
  have hsdiff_card : (U \ (D ∪ T)).card = 50190 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hDT_sub, hU_card, hDT_card]
  have hle_total : Sfin.card ≤ (Sfin ∩ D).card + (Sfin ∩ T).card + (U \ (D ∪ T)).card := by
    calc Sfin.card
        ≤ ((Sfin ∩ D) ∪ (Sfin ∩ T) ∪ (U \ (D ∪ T))).card := Finset.card_le_card hSfin_sub
      _ ≤ ((Sfin ∩ D) ∪ (Sfin ∩ T)).card + (U \ (D ∪ T)).card := Finset.card_union_le _ _
      _ ≤ (Sfin ∩ D).card + (Sfin ∩ T).card + (U \ (D ∪ T)).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
  omega

theorem putnam_1990_b3 (S : Set (Matrix (Fin 2) (Fin 2) ℕ))
(hS : ∀ A ∈ S, ∀ i j : Fin 2, (∃ x : ℤ, A i j = x ^ 2) ∧ A i j ≤ 200)
: (S.encard > 50387) → (∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧ A * B = B * A) := by
  intro hcard
  let Q : Finset ℕ := (Finset.range 15).image (fun n => n ^ 2)
  have hsq_inj : Function.Injective (fun n : ℕ => n ^ 2) := by
    intro a b h
    nlinarith
  have hQ_card : Q.card = 15 := by
    dsimp only [Q]
    rw [Finset.card_image_of_injective _ hsq_inj, Finset.card_range]
  have h0Q : 0 ∈ Q := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by norm_num⟩
  have hentry : ∀ A ∈ S, ∀ i j : Fin 2, A i j ∈ Q := by
    intro A hA i j
    obtain ⟨⟨x, hx⟩, hle⟩ := hS A hA i j
    have hnat : A i j = x.natAbs ^ 2 := by
      have hz : ((A i j : ℕ) : ℤ) = ((x.natAbs ^ 2 : ℕ) : ℤ) := by
        rw [hx]
        push_cast
        rw [sq_abs]
      exact Int.ofNat.inj hz
    have hlt : x.natAbs < 15 := by nlinarith
    exact Finset.mem_image.mpr ⟨x.natAbs, Finset.mem_range.mpr hlt, hnat.symm⟩
  exact putnam_1990_b3_aux Q hQ_card h0Q S hentry hcard
