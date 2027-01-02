import Mathlib

open Nat Topology Filter

private def InvMat (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℕ) :=
  {A | (∀ i j, A i j = A j i) ∧ (∀ j, (∑ i, A i j) = 1)}

private def InvPerm (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {σ | ∀ i, σ (σ i) = i}

private lemma invMat_col_unique {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : A ∈ InvMat n) (j : Fin n) :
    ∃! i : Fin n, A i j = 1 := by
  have hsum : ∑ i : Fin n, A i j = 1 := hA.2 j
  have hex : ∃ i : Fin n, A i j ≠ 0 := by
    by_contra hall
    push_neg at hall
    have : ∑ i : Fin n, A i j = 0 := Finset.sum_eq_zero (fun i _ => hall i)
    omega
  rcases hex with ⟨i₀, hi₀⟩
  have hle : A i₀ j ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun i => A i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
  have hi₀_eq : A i₀ j = 1 := by omega
  refine ⟨i₀, hi₀_eq, ?_⟩
  intro i hi
  by_contra hne
  have h2 : A i₀ j + A i j ≤ ∑ k : Fin n, A k j := by
    have hsub : ({i₀, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle' := Finset.sum_le_sum_of_subset (f := fun k => A k j) hsub
    rwa [Finset.sum_pair (Ne.symm hne)] at hle'
  omega

private lemma invMat_entry_zero_of_ne {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} (hA : A ∈ InvMat n)
    {i₀ i j : Fin n} (h1 : A i₀ j = 1) (hne : i ≠ i₀) : A i j = 0 := by
  have hsum : ∑ k : Fin n, A k j = 1 := hA.2 j
  have h2 : A i₀ j + A i j ≤ ∑ k : Fin n, A k j := by
    have hsub : ({i₀, i} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle' := Finset.sum_le_sum_of_subset (f := fun k => A k j) hsub
    rwa [Finset.sum_pair (Ne.symm hne)] at hle'
  omega

private noncomputable def invMatEquivInvPerm (n : ℕ) : InvMat n ≃ InvPerm n where
  toFun A :=
    let f : Fin n → Fin n := fun j => Classical.choose (invMat_col_unique A.2 j)
    have hf1 : ∀ j, A.1 (f j) j = 1 := fun j => (Classical.choose_spec (invMat_col_unique A.2 j)).1
    have hf_uniq : ∀ j i, A.1 i j = 1 → i = f j :=
      fun j i hi => (Classical.choose_spec (invMat_col_unique A.2 j)).2 i hi
    have hinv : ∀ j, f (f j) = j := by
      intro j
      have hsym : A.1 j (f j) = 1 := by rw [A.2.1]; exact hf1 j
      exact (hf_uniq (f j) j hsym).symm
    ⟨⟨f, f, hinv, hinv⟩, hinv⟩
  invFun σ :=
    ⟨Matrix.of (fun i j => if i = σ.1 j then 1 else 0), by
      constructor
      · intro i j
        simp only [Matrix.of_apply]
        have hiff : i = σ.1 j ↔ j = σ.1 i := by
          constructor
          · intro h; rw [h, σ.2 j]
          · intro h; rw [h, σ.2 i]
        simp [hiff]
      · intro j
        simp only [Matrix.of_apply]
        rw [Finset.sum_ite_eq']
        simp⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    set f : Fin n → Fin n := fun k => Classical.choose (invMat_col_unique A.2 k)
    have hf1 : A.1 (f j) j = 1 := (Classical.choose_spec (invMat_col_unique A.2 j)).1
    change (if i = f j then 1 else 0) = A.1 i j
    by_cases h : i = f j
    · rw [if_pos h, h, hf1]
    · rw [if_neg h, invMat_entry_zero_of_ne A.2 hf1 h]
  right_inv σ := by
    apply Subtype.ext
    ext j
    have hspec := Classical.choose_spec (invMat_col_unique (A := Matrix.of (fun i k => if i = σ.1 k then 1 else 0)) (by
      constructor
      · intro i k
        simp only [Matrix.of_apply]
        have hiff : i = σ.1 k ↔ k = σ.1 i := ⟨fun h => by rw [h, σ.2], fun h => by rw [h, σ.2]⟩
        simp [hiff]
      · intro k; simp [Matrix.of_apply]) j)
    have h1 : (if σ.1 j = σ.1 j then 1 else 0) = 1 := by simp
    exact congrArg Fin.val (hspec.2 (σ.1 j) h1).symm

private def swapInLast (m : ℕ) (j : Fin (m + 1)) : Equiv.Perm (Fin (m + 2)) :=
  Equiv.swap j.castSucc (Fin.last m).castSucc

private lemma swapInLast_last (m : ℕ) (j : Fin (m + 1)) :
    swapInLast m j (Fin.last (m + 1)) = Fin.last (m + 1) := by
  apply Equiv.swap_apply_of_ne_of_ne
  · exact (Fin.castSucc_lt_last j).ne'
  · exact (Fin.castSucc_lt_last (Fin.last m)).ne'

private lemma swapInLast_invol (m : ℕ) (j : Fin (m + 1)) (x : Fin (m + 2)) :
    swapInLast m j (swapInLast m j x) = x :=
  Equiv.swap_apply_self _ _ x

private def restrictFixed (m : ℕ) (σ : Equiv.Perm (Fin (m + 2)))
    (hfix : σ (Fin.last (m + 1)) = Fin.last (m + 1)) : Equiv.Perm (Fin (m + 1)) where
  toFun i := ⟨(σ i.castSucc).val, by
    have hne : σ i.castSucc ≠ Fin.last (m + 1) := by
      intro h
      have := σ.injective (h.trans hfix.symm)
      exact (Fin.castSucc_lt_last i).ne this
    have hlt := (σ i.castSucc).isLt
    have hval_ne : (σ i.castSucc).val ≠ m + 1 := fun hv => hne (Fin.ext hv)
    omega⟩
  invFun i := ⟨(σ.symm i.castSucc).val, by
    have hsymm_fix : σ.symm (Fin.last (m + 1)) = Fin.last (m + 1) := by
      apply σ.injective; rw [σ.apply_symm_apply, hfix]
    have hne : σ.symm i.castSucc ≠ Fin.last (m + 1) := by
      intro h
      have := σ.symm.injective (h.trans hsymm_fix.symm)
      exact (Fin.castSucc_lt_last i).ne this
    have hlt := (σ.symm i.castSucc).isLt
    have hval_ne : (σ.symm i.castSucc).val ≠ m + 1 := fun hv => hne (Fin.ext hv)
    omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hcast : ∀ h : (σ i.castSucc).val < m + 1,
        (⟨(σ i.castSucc).val, h⟩ : Fin (m + 1)).castSucc = σ i.castSucc := fun _ => Fin.ext rfl
    rw [hcast, σ.symm_apply_apply]; rfl
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hcast : ∀ h : (σ.symm i.castSucc).val < m + 1,
        (⟨(σ.symm i.castSucc).val, h⟩ : Fin (m + 1)).castSucc = σ.symm i.castSucc := fun _ => Fin.ext rfl
    rw [hcast, σ.apply_symm_apply]; rfl

private def extendFixed (m : ℕ) (τ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 2)) where
  toFun x := if h : x.val < m + 1 then (τ ⟨x.val, h⟩).castSucc else Fin.last (m + 1)
  invFun x := if h : x.val < m + 1 then (τ.symm ⟨x.val, h⟩).castSucc else Fin.last (m + 1)
  left_inv x := by
    by_cases h : x.val < m + 1
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
      exact Fin.ext rfl
    · have hx : x = Fin.last (m + 1) := Fin.ext (by rw [Fin.val_last]; omega)
      subst hx
      simp [Fin.last]
  right_inv x := by
    by_cases h : x.val < m + 1
    · simp only [h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
      exact Fin.ext rfl
    · have hx : x = Fin.last (m + 1) := Fin.ext (by rw [Fin.val_last]; omega)
      subst hx
      simp [Fin.last]

private def extendSwapLastTwo (m : ℕ) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 2)) where
  toFun x :=
    if h : x.val < m then ⟨(τ ⟨x.val, h⟩).val, by omega⟩
    else if x.val = m then Fin.last (m + 1)
    else (Fin.last m).castSucc
  invFun x :=
    if h : x.val < m then ⟨(τ.symm ⟨x.val, h⟩).val, by omega⟩
    else if x.val = m then Fin.last (m + 1)
    else (Fin.last m).castSucc
  left_inv x := by
    by_cases h : x.val < m
    · simp only [h, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.symm_apply_apply]
    · by_cases hm : x.val = m
      · simp only [hm, ↓reduceDIte, ↓reduceIte, Fin.val_last, lt_self_iff_false, Nat.not_lt.mpr (Nat.le_succ m)]
        simp [Fin.ext_iff, hm]
      · have hx : x.val = m + 1 := by omega
        simp only [h, hm, ↓reduceDIte, ↓reduceIte, Fin.val_castSucc, Fin.val_last, lt_self_iff_false]
        exact Fin.ext hx.symm
  right_inv x := by
    by_cases h : x.val < m
    · simp only [h, ↓reduceDIte, Fin.is_lt, Fin.eta, Equiv.apply_symm_apply]
    · by_cases hm : x.val = m
      · simp only [hm, ↓reduceDIte, ↓reduceIte, Fin.val_last, lt_self_iff_false, Nat.not_lt.mpr (Nat.le_succ m)]
        simp [Fin.ext_iff, hm]
      · have hx : x.val = m + 1 := by omega
        simp only [h, hm, ↓reduceDIte, ↓reduceIte, Fin.val_castSucc, Fin.val_last, lt_self_iff_false]
        exact Fin.ext hx.symm

private def restrictSwapLastTwo (m : ℕ) (σ : Equiv.Perm (Fin (m + 2)))
    (h1 : σ (Fin.last (m + 1)) = (Fin.last m).castSucc)
    (h2 : σ (Fin.last m).castSucc = Fin.last (m + 1)) : Equiv.Perm (Fin m) where
  toFun i := ⟨(σ ⟨i.val, by omega⟩).val, by
    have hne1 : σ ⟨i.val, by omega⟩ ≠ Fin.last (m + 1) := by
      intro h; have := σ.injective (h.trans h2.symm)
      have hv : i.val = m := congrArg Fin.val this; omega
    have hne2 : σ ⟨i.val, by omega⟩ ≠ (Fin.last m).castSucc := by
      intro h; have := σ.injective (h.trans h1.symm)
      have hv : i.val = m + 1 := congrArg Fin.val this; omega
    have hv1 : (σ ⟨i.val, by omega⟩).val ≠ m + 1 := fun hv => hne1 (Fin.ext hv)
    have hv2 : (σ ⟨i.val, by omega⟩).val ≠ m := fun hv => hne2 (Fin.ext hv)
    have hlt := (σ ⟨i.val, by omega⟩).isLt
    omega⟩
  invFun i := ⟨(σ.symm ⟨i.val, by omega⟩).val, by
    have hs1 : σ.symm (Fin.last (m + 1)) = (Fin.last m).castSucc := by
      apply σ.injective; rw [σ.apply_symm_apply, h2]
    have hs2 : σ.symm (Fin.last m).castSucc = Fin.last (m + 1) := by
      apply σ.injective; rw [σ.apply_symm_apply, h1]
    have hne1 : σ.symm ⟨i.val, by omega⟩ ≠ Fin.last (m + 1) := by
      intro h; have := σ.symm.injective (h.trans hs2.symm)
      have hv : i.val = m := congrArg Fin.val this; omega
    have hne2 : σ.symm ⟨i.val, by omega⟩ ≠ (Fin.last m).castSucc := by
      intro h; have := σ.symm.injective (h.trans hs1.symm)
      have hv : i.val = m + 1 := congrArg Fin.val this; omega
    have hv1 : (σ.symm ⟨i.val, by omega⟩).val ≠ m + 1 := fun hv => hne1 (Fin.ext hv)
    have hv2 : (σ.symm ⟨i.val, by omega⟩).val ≠ m := fun hv => hne2 (Fin.ext hv)
    have hlt := (σ.symm ⟨i.val, by omega⟩).isLt
    omega⟩
  left_inv i := by
    apply Fin.ext
    have hcast : (⟨(σ ⟨i.val, by omega⟩).val, by omega⟩ : Fin (m + 2)) = σ ⟨i.val, by omega⟩ := Fin.ext rfl
    show (σ.symm ⟨(σ ⟨i.val, by omega⟩).val, _⟩).val = i.val
    rw [hcast, σ.symm_apply_apply]
  right_inv i := by
    apply Fin.ext
    have hcast : (⟨(σ.symm ⟨i.val, by omega⟩).val, by omega⟩ : Fin (m + 2)) = σ.symm ⟨i.val, by omega⟩ := Fin.ext rfl
    show (σ ⟨(σ.symm ⟨i.val, by omega⟩).val, _⟩).val = i.val
    rw [hcast, σ.apply_symm_apply]

private def invPermRecEquiv (m : ℕ) : InvPerm (m + 2) ≃ InvPerm (m + 1) ⊕ (Fin (m + 1) × InvPerm m) where
  toFun σ :=
    if hfix : σ.1 (Fin.last (m + 1)) = Fin.last (m + 1) then
      Sum.inl ⟨restrictFixed m σ.1 hfix, by
        intro i; apply Fin.ext
        have hcast : (restrictFixed m σ.1 hfix i).castSucc = σ.1 i.castSucc := Fin.ext rfl
        show (σ.1 (restrictFixed m σ.1 hfix i).castSucc).val = i.val
        rw [hcast, σ.2 i.castSucc]; rfl⟩
    else
      let j : Fin (m + 1) := ⟨(σ.1 (Fin.last (m + 1))).val, by
        have hne : (σ.1 (Fin.last (m + 1))).val ≠ m + 1 := fun hv => hfix (Fin.ext hv)
        have hlt := (σ.1 (Fin.last (m + 1))).isLt
        omega⟩
      let t := swapInLast m j
      let σ' : Equiv.Perm (Fin (m + 2)) := t * σ.1 * t
      have hj_eq : j.castSucc = σ.1 (Fin.last (m + 1)) := Fin.ext rfl
      have h1 : σ' (Fin.last (m + 1)) = (Fin.last m).castSucc := by
        simp only [σ', Equiv.Perm.mul_apply, t, swapInLast_last]
        rw [← hj_eq]
        exact Equiv.swap_apply_left _ _
      have h2 : σ' (Fin.last m).castSucc = Fin.last (m + 1) := by
        simp only [σ', Equiv.Perm.mul_apply, t, swapInLast, Equiv.swap_apply_right, hj_eq,
          σ.2 (Fin.last (m + 1))]
        exact swapInLast_last m j
      have hinv' : ∀ x, σ' (σ' x) = x := by
        intro x
        simp only [σ', Equiv.Perm.mul_apply, t, swapInLast_invol]
        rw [σ.2, swapInLast_invol]
      Sum.inr (j, ⟨restrictSwapLastTwo m σ' h1 h2, by
        intro i; apply Fin.ext
        have hcast : (⟨(restrictSwapLastTwo m σ' h1 h2 i).val, by omega⟩ : Fin (m + 2)) =
            σ' ⟨i.val, by omega⟩ := Fin.ext rfl
        show (σ' ⟨(restrictSwapLastTwo m σ' h1 h2 i).val, _⟩).val = i.val
        rw [hcast, hinv']⟩)
  invFun s :=
    match s with
    | Sum.inl τ =>
      ⟨extendFixed m τ.1, by
        intro x
        by_cases h : x.val < m + 1
        · simp only [extendFixed, Equiv.coe_fn_mk, h, ↓reduceDIte, Fin.val_castSucc, Fin.is_lt,
            Fin.eta]
          rw [τ.2]; exact Fin.ext rfl
        · have hx : x = Fin.last (m + 1) := Fin.ext (by rw [Fin.val_last]; omega)
          subst hx; simp [extendFixed, Fin.last]⟩
    | Sum.inr (j, τ) =>
      let t := swapInLast m j
      let σ' := extendSwapLastTwo m τ.1
      ⟨t * σ' * t, by
        intro x
        have hinv' : ∀ y, σ' (σ' y) = y := by
          intro y
          by_cases h : y.val < m
          · simp only [σ', extendSwapLastTwo, Equiv.coe_fn_mk, h, ↓reduceDIte, Fin.is_lt, Fin.eta]
            apply Fin.ext
            exact congrArg (Fin.val (n := m)) (τ.2 ⟨y.val, h⟩)
          · by_cases hm : y.val = m
            · simp only [σ', extendSwapLastTwo, Equiv.coe_fn_mk, hm, ↓reduceIte]
              simp [Fin.ext_iff, hm]
            · have hy : y.val = m + 1 := by omega
              simp only [σ', extendSwapLastTwo, Equiv.coe_fn_mk, h, hm, ↓reduceDIte, ↓reduceIte,
                Fin.val_castSucc, Fin.val_last, lt_self_iff_false]
              exact Fin.ext hy.symm
        simp only [Equiv.Perm.mul_apply, t, swapInLast_invol, hinv']⟩
  left_inv σ := by
    apply Subtype.ext
    ext x
    by_cases hfix : σ.1 (Fin.last (m + 1)) = Fin.last (m + 1)
    · simp only [hfix, ↓reduceDIte, extendFixed, restrictFixed, Equiv.coe_fn_mk]
      by_cases hx : x.val < m + 1
      · simp only [hx, ↓reduceDIte, Fin.val_castSucc]
        have hxeq : (⟨x.val, hx⟩ : Fin (m + 1)).castSucc = x := Fin.ext rfl
        rw [hxeq]
      · have hxl : x = Fin.last (m + 1) := Fin.ext (by rw [Fin.val_last]; omega)
        subst hxl; simp [hfix]
    · simp only [hfix, ↓reduceDIte]
      set j : Fin (m + 1) := ⟨(σ.1 (Fin.last (m + 1))).val, by
        have hne : (σ.1 (Fin.last (m + 1))).val ≠ m + 1 := fun hv => hfix (Fin.ext hv)
        have hlt := (σ.1 (Fin.last (m + 1))).isLt
        omega⟩
      set t := swapInLast m j
      set σ' : Equiv.Perm (Fin (m + 2)) := t * σ.1 * t
      have hj_eq : j.castSucc = σ.1 (Fin.last (m + 1)) := Fin.ext rfl
      have h1 : σ' (Fin.last (m + 1)) = (Fin.last m).castSucc := by
        simp only [σ', Equiv.Perm.mul_apply, t, swapInLast_last]
        rw [← hj_eq]
        exact Equiv.swap_apply_left _ _
      have h2 : σ' (Fin.last m).castSucc = Fin.last (m + 1) := by
        simp only [σ', Equiv.Perm.mul_apply, t, swapInLast, Equiv.swap_apply_right, hj_eq,
          σ.2 (Fin.last (m + 1))]
        exact swapInLast_last m j
      have hext : extendSwapLastTwo m (restrictSwapLastTwo m σ' h1 h2) = σ' := by
        ext y
        simp only [extendSwapLastTwo, restrictSwapLastTwo, Equiv.coe_fn_mk]
        by_cases hy : y.val < m
        · simp only [hy, ↓reduceDIte]
        · by_cases hym : y.val = m
          · simp only [hym, lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
            have hyeq : y = (Fin.last m).castSucc := Fin.ext hym
            rw [hyeq, h2]
          · simp only [hy, hym, ↓reduceDIte, ↓reduceIte]
            have hyeq : y = Fin.last (m + 1) := Fin.ext (by rw [Fin.val_last]; omega)
            rw [hyeq, h1]
      change ((t * extendSwapLastTwo m (restrictSwapLastTwo m σ' h1 h2) * t) x).val = (σ.1 x).val
      rw [hext]
      simp only [σ', Equiv.Perm.mul_apply, t, swapInLast_invol]
  right_inv s := by
    cases s with
    | inl τ =>
      have hfix : extendFixed m τ.1 (Fin.last (m + 1)) = Fin.last (m + 1) := by
        simp [extendFixed, Fin.last]
      simp only [hfix, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      ext i
      simp [restrictFixed, extendFixed]
      rw [if_pos (Nat.le_of_lt_succ i.isLt)]
      rfl
    | inr p =>
      rcases p with ⟨j, τ⟩
      set t := swapInLast m j
      set σ' := extendSwapLastTwo m τ.1
      have hlast : (t * σ' * t) (Fin.last (m + 1)) = j.castSucc := by
        simp only [Equiv.Perm.mul_apply, t, swapInLast_last]
        have hσ' : σ' (Fin.last (m + 1)) = (Fin.last m).castSucc := by
          simp [σ', extendSwapLastTwo, Fin.last]
        rw [hσ']
        exact Equiv.swap_apply_right _ _
      have hnotfix : (t * σ' * t) (Fin.last (m + 1)) ≠ Fin.last (m + 1) := by
        rw [hlast]; exact (Fin.castSucc_lt_last j).ne
      dsimp only
      rw [dif_neg hnotfix]
      have hj' : ∀ hlt, (⟨((t * σ' * t) (Fin.last (m + 1))).val, hlt⟩ : Fin (m + 1)) = j := fun _ =>
        Fin.ext (by dsimp only; rw [hlast]; rfl)
      congr 1
      refine Prod.ext (hj' _) ?_
      apply Subtype.ext
      ext i
      have hconj : ∀ hlt, swapInLast m ⟨((t * σ' * t) (Fin.last (m + 1))).val, hlt⟩ * (t * σ' * t) *
          swapInLast m ⟨((t * σ' * t) (Fin.last (m + 1))).val, hlt⟩ = σ' := by
        intro hlt
        rw [hj' hlt]
        ext y; simp [Equiv.Perm.mul_apply, t, swapInLast_invol]
      simp only [restrictSwapLastTwo, Equiv.coe_fn_mk]
      rw [hconj]
      simp only [σ', extendSwapLastTwo, Equiv.coe_fn_mk, i.isLt, ↓reduceDIte]

private lemma invMat_ncard_eq_invPerm (n : ℕ) : (InvMat n).ncard = (InvPerm n).ncard := by
  have h1 : (InvMat n).ncard = Nat.card (InvMat n) := (Nat.card_coe_set_eq _).symm
  have h2 : (InvPerm n).ncard = Nat.card (InvPerm n) := (Nat.card_coe_set_eq _).symm
  rw [h1, h2]
  exact Nat.card_congr (invMatEquivInvPerm n)

private lemma invPerm_rec (m : ℕ) :
    (InvPerm (m + 2)).ncard = (InvPerm (m + 1)).ncard + (m + 1) * (InvPerm m).ncard := by
  have hcard : ∀ k, (InvPerm k).ncard = Nat.card (InvPerm k) := fun k => (Nat.card_coe_set_eq _).symm
  rw [hcard (m + 2), hcard (m + 1), hcard m]
  rw [Nat.card_congr (invPermRecEquiv m), Nat.card_sum, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Fin (m + 1)), Fintype.card_fin]

private lemma invPerm_zero : (InvPerm 0).ncard = 1 := by
  have h1 : (InvPerm 0).ncard = Nat.card (InvPerm 0) := (Nat.card_coe_set_eq _).symm
  rw [h1]
  have hsub : Subsingleton (InvPerm 0) := by
    constructor; intro a b; apply Subtype.ext; ext i; exact i.elim0
  have hne : Nonempty (InvPerm 0) := ⟨⟨1, fun i => i.elim0⟩⟩
  exact Nat.card_unique

private lemma invPerm_one : (InvPerm 1).ncard = 1 := by
  have h1 : (InvPerm 1).ncard = Nat.card (InvPerm 1) := (Nat.card_coe_set_eq _).symm
  rw [h1]
  have hsub : Subsingleton (InvPerm 1) := by
    constructor; intro a b; apply Subtype.ext; ext i
    fin_cases i
    have ha := (a.1 0).isLt
    have hb := (b.1 0).isLt
    omega
  have hne : Nonempty (InvPerm 1) := ⟨⟨1, fun _ => rfl⟩⟩
  exact Nat.card_unique

private noncomputable def coeffC (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1), 1 / (((n - 2 * k)! : ℝ) * (2 : ℝ) ^ k * (k ! : ℝ))

private lemma coeffC_rec (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) * coeffC (n + 2) = coeffC (n + 1) + coeffC n := by
  unfold coeffC
  rw [Finset.mul_sum]
  have hsplit : ∀ k ∈ Finset.range ((n + 2) / 2 + 1),
      ((n + 2 : ℕ) : ℝ) * (1 / (((n + 2 - 2 * k)! : ℝ) * 2 ^ k * (k ! : ℝ))) =
      (if 2 * k ≤ n + 1 then 1 / (((n + 1 - 2 * k)! : ℝ) * 2 ^ k * (k ! : ℝ)) else 0) +
      (if k = 0 then 0 else 1 / (((n - 2 * (k - 1))! : ℝ) * 2 ^ (k - 1) * ((k - 1)! : ℝ))) := by
    intro k hk
    have hkle : 2 * k ≤ n + 2 := by
      have := Finset.mem_range.mp hk; omega
    have hsum_nat : ((n + 2 : ℕ) : ℝ) = ((n + 2 - 2 * k : ℕ) : ℝ) + (2 * k : ℝ) := by
      have : n + 2 = (n + 2 - 2 * k) + 2 * k := by omega
      exact_mod_cast this
    have hterm1 : ((n + 2 - 2 * k : ℕ) : ℝ) / (((n + 2 - 2 * k)! : ℝ) * 2 ^ k * (k ! : ℝ)) =
        if 2 * k ≤ n + 1 then 1 / (((n + 1 - 2 * k)! : ℝ) * 2 ^ k * (k ! : ℝ)) else 0 := by
      by_cases h : 2 * k ≤ n + 1
      · rw [if_pos h]
        have hsucc : n + 2 - 2 * k = (n + 1 - 2 * k) + 1 := by omega
        rw [hsucc, Nat.factorial_succ]
        push_cast
        have hne : ((n + 1 - 2 * k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have hfac : ((n + 1 - 2 * k)! : ℝ) ≠ 0 := by positivity
        have hkfac : (k ! : ℝ) ≠ 0 := by positivity
        have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hne, hfac, hkfac, hpow]
      · rw [if_neg h]
        have h0 : n + 2 - 2 * k = 0 := by omega
        simp [h0]
    have hterm2 : (2 * k : ℝ) / (((n + 2 - 2 * k)! : ℝ) * 2 ^ k * (k ! : ℝ)) =
        if k = 0 then 0 else 1 / (((n - 2 * (k - 1))! : ℝ) * 2 ^ (k - 1) * ((k - 1)! : ℝ)) := by
      by_cases hk0 : k = 0
      · simp [hk0]
      · rw [if_neg hk0]
        have hksucc : k = (k - 1) + 1 := by omega
        have hsub : n + 2 - 2 * k = n - 2 * (k - 1) := by omega
        rw [hsub]
        conv_lhs => rw [hksucc]
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        have hne1 : ((k - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have hfac : ((n - 2 * (k - 1))! : ℝ) ≠ 0 := by positivity
        have hkfac : ((k - 1)! : ℝ) ≠ 0 := by positivity
        have hpow : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
        field_simp [hne1, hfac, hkfac, hpow]
    rw [← hterm1, ← hterm2]
    have hden : (((n + 2 - 2 * k)! : ℝ) * 2 ^ k * (k ! : ℝ)) ≠ 0 := by positivity
    rw [← add_div, ← hsum_nat, mul_one_div]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · have hsub_range : (n + 1) / 2 + 1 ≤ (n + 2) / 2 + 1 := by omega
    rw [← Finset.sum_subset (Finset.range_mono hsub_range)]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk_lt := Finset.mem_range.mp hk
      rw [if_pos (by omega)]
    · intro k hk1 hk2
      have h1 := Finset.mem_range.mp hk1
      have h2 : ¬(k < (n + 1) / 2 + 1) := by simpa [Finset.mem_range] using hk2
      rw [if_neg (by omega)]
  · have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
    rw [hdiv, Finset.sum_range_succ']
    simp

theorem putnam_1967_a2 (S : ℕ → ℤ)
    (hS0 : S 0 = 1)
    (hSn : ∀ n ≥ 1, S n = {A : Matrix (Fin n) (Fin n) ℕ | (∀ i j, A i j = A j i) ∧ (∀ j, (∑ i, A i j) = 1)}.ncard) :
    (∀ n ≥ 1, S (n + 1) = S n + n * S (n - 1)) ∧
    (∀ x : ℝ, (∑' n : ℕ, S n * (x ^ n / (n)!)) = Real.exp (x + x ^ 2 / 2)) := by
  have hS_inv : ∀ n : ℕ, S n = ((InvPerm n).ncard : ℤ) := by
    intro n
    cases n with
    | zero => rw [hS0, invPerm_zero]; rfl
    | succ k =>
      rw [hSn (k + 1) (Nat.succ_pos k)]
      exact_mod_cast invMat_ncard_eq_invPerm (k + 1)
  have hrec : ∀ n ≥ 1, S (n + 1) = S n + n * S (n - 1) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 : 1 + m + 1 = m + 2 := by omega
    have h2 : 1 + m = m + 1 := by omega
    have h3 : 1 + m - 1 = m := by omega
    rw [h3, h1, h2, hS_inv (m + 2), hS_inv (m + 1), hS_inv m, invPerm_rec m]
    push_cast
    ring
  refine ⟨hrec, ?_⟩
  have hS_coeffC : ∀ n : ℕ, (S n : ℝ) = (n ! : ℝ) * coeffC n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp [hS0, coeffC]
      | 1 =>
        have hS1 : S 1 = 1 := by rw [hS_inv 1, invPerm_one]; rfl
        simp [hS1, coeffC]
      | m + 2 =>
        have hm1 : S (m + 2) = S (m + 1) + (m + 1 : ℤ) * S m := by
          have := hrec (m + 1) (by omega)
          simpa using this
        have hcast : (S (m + 2) : ℝ) = (S (m + 1) : ℝ) + ((m + 1 : ℕ) : ℝ) * (S m : ℝ) := by
          exact_mod_cast hm1
        rw [hcast, ih (m + 1) (by omega), ih m (by omega)]
        have hcr := coeffC_rec m
        have hfac1 : ((m + 2)! : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1)! : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac2 : ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hfac1, mul_comm ((m + 2 : ℕ) : ℝ) ((m + 1)! : ℝ), mul_assoc, hcr, mul_add, hfac2]
        ring
  intro x
  let f : ℕ → ℝ := fun a => x ^ a / (a ! : ℝ)
  let g : ℕ → ℝ := fun m => if Even m then (x ^ 2 / 2) ^ (m / 2) / ((m / 2)! : ℝ) else 0
  have hf_norm : Summable (fun a : ℕ => ‖f a‖) := by
    have h := Real.summable_pow_div_factorial |x|
    refine h.congr (fun a => ?_)
    simp [f]
  have hg_norm : Summable (fun m : ℕ => ‖g m‖) := by
    have hbase := Real.summable_pow_div_factorial |x ^ 2 / 2|
    have hcomp : Summable (fun k : ℕ => ‖g (2 * k)‖) := by
      refine hbase.congr (fun k => ?_)
      have hev : Even (2 * k) := ⟨k, by ring⟩
      have hdiv : 2 * k / 2 = k := by omega
      simp [g, hev, hdiv, abs_div, abs_pow]
    have hemb : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp only at h; omega
    refine (Function.Injective.summable_iff hemb ?_).mp hcomp
    intro m hm
    have hnot : ¬Even m := by
      rintro ⟨k, rfl⟩
      exact hm ⟨k, by ring⟩
    simp [g, hnot]
  have hexp1 : ∑' a : ℕ, f a = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hexp2 : ∑' m : ℕ, g m = Real.exp (x ^ 2 / 2) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    refine tsum_eq_tsum_of_ne_zero_bij (fun k => 2 * k.1) ?_ ?_ ?_
    · intro a b hab; apply Subtype.ext; dsimp at hab; omega
    · intro m hm
      have hev : Even m := by
        by_contra hnot
        have hgm : g m = 0 := by simp only [g, if_neg hnot]
        exact hm hgm
      rcases hev with ⟨k, rfl⟩
      have hk_ne : (x ^ 2 / 2) ^ k / (k ! : ℝ) ≠ 0 := by
        have hdiv : (k + k) / 2 = k := by omega
        have hev' : Even (k + k) := ⟨k, rfl⟩
        have hgm : g (k + k) = (x ^ 2 / 2) ^ k / (k ! : ℝ) := by simp only [g, if_pos hev', hdiv]
        rwa [← hgm]
      exact ⟨⟨k, hk_ne⟩, by ring⟩
    · intro ⟨k, _⟩
      have hev : Even (2 * k) := ⟨k, by ring⟩
      have hdiv : 2 * k / 2 = k := by omega
      simp only [g, if_pos hev, hdiv]
  rw [add_comm x (x ^ 2 / 2), Real.exp_add, ← hexp1, ← hexp2,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hg_norm hf_norm]
  congr 1
  funext n
  rw [hS_coeffC n]
  have hfac_ne : (n ! : ℝ) ≠ 0 := by positivity
  have hlhs : (n ! : ℝ) * coeffC n * (x ^ n / (n ! : ℝ)) = coeffC n * x ^ n := by
    field_simp [hfac_ne]
  rw [hlhs]
  unfold coeffC
  rw [Finset.sum_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m a => g m * f a)]
  symm
  refine Finset.sum_bij_ne_zero (fun m _ _ => m / 2) ?_ ?_ ?_ ?_
  · intro m hm _
    have hlt : m < n + 1 := Finset.mem_range.mp hm
    exact Finset.mem_range.mpr (by dsimp only; omega)
  · intro m₁ _ hne₁ m₂ _ hne₂ hdiv
    dsimp only at hdiv
    have hev1 : Even m₁ := by
      by_contra hnot; exact hne₁ (by simp [g, hnot])
    have hev2 : Even m₂ := by
      by_contra hnot; exact hne₂ (by simp [g, hnot])
    rcases hev1 with ⟨k₁, rfl⟩
    rcases hev2 with ⟨k₂, rfl⟩
    omega
  · intro k hk hne
    have hk_lt := Finset.mem_range.mp hk
    refine ⟨2 * k, Finset.mem_range.mpr (by omega), ?_, by dsimp only; omega⟩
    have hev : Even (2 * k) := ⟨k, by ring⟩
    have hdiv : 2 * k / 2 = k := by omega
    have hpow : (x ^ 2 / 2) ^ k * x ^ (n - 2 * k) = x ^ n / 2 ^ k := by
      rw [div_pow, ← pow_mul, div_mul_eq_mul_div, ← pow_add]
      congr 2; omega
    have heq : g (2 * k) * f (n - 2 * k) =
        1 / (((n - 2 * k)! : ℝ) * 2 ^ k * (k ! : ℝ)) * x ^ n := by
      simp only [f, g, hev, hdiv, ↓reduceIte]
      have h1 : (x ^ 2 / 2) ^ k / (k ! : ℝ) * (x ^ (n - 2 * k) / ((n - 2 * k)! : ℝ)) =
          ((x ^ 2 / 2) ^ k * x ^ (n - 2 * k)) / (((n - 2 * k)! : ℝ) * (k ! : ℝ)) := by ring
      rw [h1, hpow]
      ring
    rwa [heq]
  · intro m hm hne
    have hev : Even m := by
      by_contra hnot; exact hne (by simp [g, hnot])
    rcases hev with ⟨k, rfl⟩
    have hle : k + k ≤ n := by have := Finset.mem_range.mp hm; omega
    have hdiv : (k + k) / 2 = k := by omega
    have hpow : (x ^ 2 / 2) ^ k * x ^ (n - (k + k)) = x ^ n / 2 ^ k := by
      rw [div_pow, ← pow_mul, div_mul_eq_mul_div, ← pow_add]
      congr 2; omega
    have hev' : Even (k + k) := ⟨k, rfl⟩
    have h2k' : 2 * k = k + k := by omega
    simp only [f, g, hev', hdiv, ↓reduceIte, h2k']
    have h1 : (x ^ 2 / 2) ^ k / (k ! : ℝ) * (x ^ (n - (k + k)) / ((n - (k + k))! : ℝ)) =
        ((x ^ 2 / 2) ^ k * x ^ (n - (k + k))) / (((n - (k + k))! : ℝ) * (k ! : ℝ)) := by ring
    rw [h1, hpow]
    ring
