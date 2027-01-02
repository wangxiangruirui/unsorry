import Mathlib

theorem putnam_1993_a3 (c : ℕ → ℕ → ℕ)
(hc : ∀ n ≥ 1, ∀ m ≥ 1, c n m = {f : Finset (Fin n) → Fin m | ∀ A B : Finset (Fin n), f (A ∩ B) = min (f A) (f B)}.encard)
: ∀ n ≥ 1, ∀ m ≥ 1, c n m = ∑' j : Set.Icc 1 m, (j : ℤ) ^ n := by
  intro n hn m hm
  let S : Set (Finset (Fin n) → Fin m) :=
    {f | ∀ A B : Finset (Fin n), f (A ∩ B) = min (f A) (f B)}
  let T := Σ k : Fin m, (Fin n → {x : Fin m // x ≤ k})
  let e : S ≃ T :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨f Finset.univ, fun i => ⟨f (Finset.univ.erase i), by
          have h := hf (Finset.univ.erase i) Finset.univ
          rw [Finset.inter_univ] at h
          rw [h]
          exact min_le_right _ _⟩⟩
      invFun := fun ⟨k, v⟩ =>
        ⟨fun A => (insert k ((Finset.univ \ A).image (fun i => (v i).1))).inf'
            (Finset.insert_nonempty _ _) id, by
          intro A B
          have hsdiff : Finset.univ \ (A ∩ B) = (Finset.univ \ A) ∪ (Finset.univ \ B) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter,
              Finset.mem_union]; tauto
          have hset : insert k ((Finset.univ \ (A ∩ B)).image (fun i => (v i).1)) =
              insert k ((Finset.univ \ A).image (fun i => (v i).1)) ∪
              insert k ((Finset.univ \ B).image (fun i => (v i).1)) := by
            rw [hsdiff, Finset.image_union]
            ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
          simp_rw [hset]
          exact Finset.inf'_union (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) id⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        funext A
        have hcomp : ∀ s : Finset (Fin n),
            (insert (f Finset.univ) (s.image (fun i => f (Finset.univ.erase i)))).inf'
              (Finset.insert_nonempty _ _) id = f (Finset.univ \ s) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s _ ih =>
            have hset : insert (f Finset.univ) ((insert i s).image (fun j => f (Finset.univ.erase j))) =
                insert (f (Finset.univ.erase i))
                  (insert (f Finset.univ) (s.image (fun j => f (Finset.univ.erase j)))) := by
              rw [Finset.image_insert, Finset.insert_comm]
            have hne : (insert (f Finset.univ) (s.image (fun j => f (Finset.univ.erase j)))).Nonempty :=
              Finset.insert_nonempty _ _
            have hinf : (insert (f Finset.univ) ((insert i s).image (fun j => f (Finset.univ.erase j)))).inf'
                (Finset.insert_nonempty _ _) id =
                min (f (Finset.univ.erase i))
                  ((insert (f Finset.univ) (s.image (fun j => f (Finset.univ.erase j)))).inf' hne id) := by
              simp_rw [hset]
              exact Finset.inf'_insert hne id
            rw [hinf, ih]
            have hsdiff : Finset.univ \ insert i s = Finset.univ.erase i ∩ (Finset.univ \ s) := by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_inter, Finset.mem_erase]
              tauto
            rw [hsdiff, hf]
        have hA : Finset.univ \ (Finset.univ \ A) = A := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        simpa [hA] using hcomp (Finset.univ \ A)
      right_inv := fun ⟨k, v⟩ => by
        have hsigma_eq : ∀ (k₁ k₂ : Fin m)
            (v₁ : Fin n → {x : Fin m // x ≤ k₁}) (v₂ : Fin n → {x : Fin m // x ≤ k₂}),
            k₁ = k₂ → (∀ i, (v₁ i).1 = (v₂ i).1) → (⟨k₁, v₁⟩ : T) = ⟨k₂, v₂⟩ := by
          rintro k' _ v₁ v₂ rfl hv
          congr 1; funext i; exact Subtype.ext (hv i)
        apply hsigma_eq
        · simp
        · intro i
          dsimp only
          have hdiff : Finset.univ \ (Finset.univ.erase i) = ({i} : Finset (Fin n)) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
              Finset.mem_singleton]
            tauto
          simp only [hdiff, Finset.image_singleton, id_eq]
          rw [Finset.inf'_insert (Finset.singleton_nonempty _) (fun x => x), Finset.inf'_singleton]
          exact min_eq_right (v i).2 }
  have hcard_le : ∀ k : Fin m, Fintype.card {x : Fin m // x ≤ k} = k.val + 1 := by
    intro k
    let e_le : {x : Fin m // x ≤ k} ≃ Fin (k.val + 1) :=
      { toFun := fun ⟨x, hx⟩ => ⟨x.val, by have : x.val ≤ k.val := hx; omega⟩
        invFun := fun ⟨j, hj⟩ => ⟨⟨j, by have := k.isLt; omega⟩, by change j ≤ k.val; omega⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (Fin.ext rfl)
        right_inv := fun ⟨j, _⟩ => Fin.ext rfl }
    rw [Fintype.card_congr e_le, Fintype.card_fin]
  have hcard_T : Fintype.card T = ∑ k : Fin m, (k.val + 1) ^ n := by
    dsimp only [T]
    rw [Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.card_fun, Fintype.card_fin, hcard_le k]
  have hcard_S : S.encard = (Fintype.card T : ENat) := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Fintype.card_congr e]
  have hc_nat : c n m = ∑ k : Fin m, (k.val + 1) ^ n := by
    have h1 := hc n hn m hm
    change (c n m : ENat) = S.encard at h1
    rw [hcard_S, hcard_T] at h1
    exact_mod_cast h1
  rw [hc_nat]
  push_cast
  rw [tsum_fintype]
  let e_icc : Fin m ≃ Set.Icc (1 : ℕ) m :=
    { toFun := fun k => ⟨k.val + 1, ⟨by omega, by have := k.isLt; omega⟩⟩
      invFun := fun j => ⟨j.1 - 1, by have h1 : 1 ≤ j.1 := j.2.1; have h2 : j.1 ≤ m := j.2.2; omega⟩
      left_inv := fun k => Fin.ext (by simp)
      right_inv := fun j => Subtype.ext (by have := j.2.1; dsimp only; omega) }
  exact Fintype.sum_equiv e_icc (fun k => ((k.val : ℤ) + 1) ^ n) (fun j => (j : ℤ) ^ n) fun k => by
    dsimp only [e_icc]
    rfl
