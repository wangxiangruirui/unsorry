import Mathlib

open Nat

private lemma factorial_lt_of_le_pred {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 1) :
    k ! < n ! := by
  have h1 : k ! ≤ (n - 1)! := Nat.factorial_le hk
  have h2 : n ! = n * (n - 1)! := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [Nat.factorial_succ]
    congr 1
    omega
  have hpos : 0 < (n - 1)! := Nat.factorial_pos (n - 1)
  nlinarith

private lemma base_four (S : Finset (Nat.Partition (4!)))
    (hS : ∀ p, p ∈ S ↔ ∀ i ∈ p.parts, ∃ k ∈ Finset.Icc 1 3, i = Nat.factorial k) :
    4! ≤ S.card := by
  let B : Finset (Fin 4 × Fin 13) :=
    Finset.univ.filter (fun x => 6 * x.1.1 + 2 * x.2.1 ≤ 24)
  have hB : 24 ≤ B.card := by decide
  let mkPart : Fin 4 × Fin 13 → Nat.Partition (4!) := fun x =>
    if h : 6 * x.1.1 + 2 * x.2.1 ≤ 24 then
      { parts := Multiset.replicate x.1.1 6 + Multiset.replicate x.2.1 2 +
            Multiset.replicate (24 - 6 * x.1.1 - 2 * x.2.1) 1
        parts_pos := by
          intro i hi
          simp only [Multiset.mem_add, Multiset.mem_replicate] at hi
          rcases hi with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
        parts_sum := by
          simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          change x.1.1 * 6 + x.2.1 * 2 + (24 - 6 * x.1.1 - 2 * x.2.1) = 24
          omega }
    else
      { parts := Multiset.replicate 24 1
        parts_pos := by
          intro i hi
          simp only [Multiset.mem_replicate] at hi
          omega
        parts_sum := by simp [Nat.factorial] }
  have hmaps : ∀ x ∈ B, mkPart x ∈ S := by
    intro x hx
    have hle : 6 * x.1.1 + 2 * x.2.1 ≤ 24 := (Finset.mem_filter.mp hx).2
    rw [hS]
    intro i hi
    simp only [mkPart, dif_pos hle, Multiset.mem_add, Multiset.mem_replicate] at hi
    rcases hi with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  have hinj : Set.InjOn mkPart (B : Set (Fin 4 × Fin 13)) := by
    intro x hx y hy heq
    have hxle : 6 * x.1.1 + 2 * x.2.1 ≤ 24 := (Finset.mem_filter.mp hx).2
    have hyle : 6 * y.1.1 + 2 * y.2.1 ≤ 24 := (Finset.mem_filter.mp hy).2
    have hparts := congrArg Nat.Partition.parts heq
    simp only [mkPart, dif_pos hxle, dif_pos hyle] at hparts
    have h6 := congrArg (Multiset.count 6) hparts
    have h2 := congrArg (Multiset.count 2) hparts
    simp only [Multiset.count_add, Multiset.count_replicate] at h6 h2
    have h1eq : x.1 = y.1 := Fin.ext (by simpa using h6)
    have h2eq : x.2 = y.2 := Fin.ext (by simpa using h2)
    exact Prod.ext h1eq h2eq
  have hle_card : B.card ≤ S.card :=
    Finset.card_le_card_of_injOn mkPart hmaps hinj
  exact le_trans hB hle_card

private lemma factParts_step {n : ℕ} (hn : 2 ≤ n)
    (Sn : Finset (Nat.Partition (n !)))
    (hSn : ∀ p, p ∈ Sn ↔ ∀ i ∈ p.parts, ∃ k ∈ Finset.Icc 1 (n - 1), i = Nat.factorial k)
    (Sn1 : Finset (Nat.Partition ((n + 1)!)))
    (hSn1 : ∀ p, p ∈ Sn1 ↔ ∀ i ∈ p.parts, ∃ k ∈ Finset.Icc 1 n, i = Nat.factorial k) :
    (n + 1) * Sn.card ≤ Sn1.card := by
  let S := (Finset.univ : Finset (Fin (n + 1))) ×ˢ Sn
  let mkPart : Fin (n + 1) × Nat.Partition (n !) → Nat.Partition ((n + 1)!) := fun x =>
    { parts := Multiset.replicate x.1.1 (n !) + x.2.parts +
          Multiset.replicate ((n - x.1.1) * n !) 1
      parts_pos := by
        intro i hi
        simp only [Multiset.mem_add, Multiset.mem_replicate] at hi
        rcases hi with (⟨_, rfl⟩ | hip) | ⟨_, rfl⟩
        · exact Nat.factorial_pos n
        · exact x.2.parts_pos hip
        · omega
      parts_sum := by
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
          x.2.parts_sum, Nat.factorial_succ]
        have hx : x.1.1 ≤ n := by omega
        calc x.1.1 * n ! + n ! + (n - x.1.1) * n !
            = (x.1.1 + (n - x.1.1) + 1) * n ! := by ring
          _ = (n + 1) * n ! := by rw [Nat.add_sub_of_le hx] }
  have hmaps : ∀ x ∈ S, mkPart x ∈ Sn1 := by
    intro x hx
    have hparts2 := (hSn x.2).mp (Finset.mem_product.mp hx).2
    rw [hSn1]
    intro i hi
    simp only [mkPart, Multiset.mem_add, Multiset.mem_replicate] at hi
    rcases hi with (⟨_, rfl⟩ | hip) | ⟨_, rfl⟩
    · exact ⟨n, Finset.mem_Icc.mpr (by omega), rfl⟩
    · obtain ⟨k, hk, rfl⟩ := hparts2 i hip
      rw [Finset.mem_Icc] at hk
      exact ⟨k, Finset.mem_Icc.mpr (by omega), rfl⟩
    · exact ⟨1, Finset.mem_Icc.mpr (by omega), rfl⟩
  have h1_lt : 1 < n ! := by
    have := factorial_lt_of_le_pred hn (k := 1) (by omega)
    simpa using this
  have hinj : Set.InjOn mkPart (S : Set (Fin (n + 1) × Nat.Partition (n !))) := by
    intro x hx y hy heq
    have hx2 := (hSn x.2).mp (Finset.mem_product.mp hx).2
    have hy2 := (hSn y.2).mp (Finset.mem_product.mp hy).2
    have hparts := congrArg Nat.Partition.parts heq
    dsimp only [mkPart] at hparts
    have hnot_x : n ! ∉ x.2.parts := by
      intro hmem
      obtain ⟨k, hk, hkeq⟩ := hx2 (n !) hmem
      have := factorial_lt_of_le_pred hn (Finset.mem_Icc.mp hk).2
      omega
    have hnot_y : n ! ∉ y.2.parts := by
      intro hmem
      obtain ⟨k, hk, hkeq⟩ := hy2 (n !) hmem
      have := factorial_lt_of_le_pred hn (Finset.mem_Icc.mp hk).2
      omega
    have h1ne : (1 : ℕ) ≠ n ! := by omega
    have hcnt := congrArg (Multiset.count (n !)) hparts
    simp only [Multiset.count_add, Multiset.count_replicate,
      Multiset.count_eq_zero.mpr hnot_x, Multiset.count_eq_zero.mpr hnot_y,
      h1ne, ↓reduceIte, add_zero] at hcnt
    have h1eq : x.1 = y.1 := Fin.ext hcnt
    rw [h1eq] at hparts
    have hparts' : x.2.parts = y.2.parts :=
      add_left_cancel (add_right_cancel hparts)
    exact Prod.ext h1eq (Nat.Partition.ext hparts')
  have hle : S.card ≤ Sn1.card :=
    Finset.card_le_card_of_injOn mkPart hmaps hinj
  simpa [S, Finset.card_product, Finset.card_univ, Fintype.card_fin] using hle

private lemma card_factParts_ge : ∀ n : ℕ, 4 ≤ n →
    ∀ (S : Finset (Nat.Partition (n !))),
      (∀ p, p ∈ S ↔ ∀ i ∈ p.parts, ∃ k ∈ Finset.Icc 1 (n - 1), i = Nat.factorial k) →
      n ! ≤ S.card
  | 0, h, _, _ => by omega
  | 1, h, _, _ => by omega
  | 2, h, _, _ => by omega
  | 3, h, _, _ => by omega
  | 4, _, S, hS => base_four S hS
  | n + 5, _, S, hS => by
    classical
    let Sprev : Finset (Nat.Partition ((n + 4)!)) :=
      Finset.univ.filter
        (fun p => ∀ i ∈ p.parts, ∃ k ∈ Finset.Icc 1 ((n + 4) - 1), i = Nat.factorial k)
    have hSprev : ∀ p, p ∈ Sprev ↔
        ∀ i ∈ p.parts, ∃ k ∈ Finset.Icc 1 ((n + 4) - 1), i = Nat.factorial k := by
      intro p
      simp [Sprev]
    have ih := card_factParts_ge (n + 4) (by omega) Sprev hSprev
    have hstep := factParts_step (n := n + 4) (by omega) Sprev hSprev S hS
    calc (n + 5)!
        = (n + 4 + 1) * (n + 4)! := Nat.factorial_succ (n + 4)
      _ ≤ (n + 4 + 1) * Sprev.card := Nat.mul_le_mul_left _ ih
      _ ≤ S.card := hstep

theorem izho_2019_p1 : ((@Finset.univ 100!.Partition).filter
    (fun p => ∀ i ∈ p.parts, ∃ k ∈ Finset.Icc 1 99, i = Nat.factorial k)).card ≥ 100! := by
  refine card_factParts_ge 100 (by decide) _ (fun p => ?_)
  simp
