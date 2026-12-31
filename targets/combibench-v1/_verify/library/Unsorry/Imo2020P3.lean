import Mathlib

structure Pebble (n : ℕ) where
  weight : ℕ
  color : Fin n
deriving DecidableEq

private def esrc {V E : Type*} (u v : E → V) (p : E × Bool) : V :=
  if p.2 then v p.1 else u p.1

private def edst {V E : Type*} (u v : E → V) (p : E × Bool) : V :=
  if p.2 then u p.1 else v p.1

private def mdeg {V E : Type*} [DecidableEq V] (u v : E → V) (S : Finset E) (x : V) : ℕ :=
  (S.filter fun e => u e = x).card + (S.filter fun e => v e = x).card

private def moutdeg {V E : Type*} [DecidableEq V] (u v : E → V) (dir : E → Bool)
    (S : Finset E) (x : V) : ℕ :=
  (S.filter fun e => esrc u v (e, dir e) = x).card

private def mindeg {V E : Type*} [DecidableEq V] (u v : E → V) (dir : E → Bool)
    (S : Finset E) (x : V) : ℕ :=
  (S.filter fun e => edst u v (e, dir e) = x).card

private lemma moutdeg_add_mindeg {V E : Type*} [DecidableEq V] (u v : E → V)
    (dir : E → Bool) (S : Finset E) (x : V) :
    moutdeg u v dir S x + mindeg u v dir S x = mdeg u v S x := by
  simp only [moutdeg, mindeg, mdeg, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only [esrc, edst]
  cases dir e <;> simp [add_comm]

private lemma mdeg_union_disjoint {V E : Type*} [DecidableEq V] [DecidableEq E]
    (u v : E → V) {S₁ S₂ : Finset E} (hdisj : Disjoint S₁ S₂) (x : V) :
    mdeg u v (S₁ ∪ S₂) x = mdeg u v S₁ x + mdeg u v S₂ x := by
  dsimp only [mdeg]
  rw [Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  omega

private lemma moutdeg_union_disjoint {V E : Type*} [DecidableEq V] [DecidableEq E]
    (u v : E → V) (dir : E → Bool) {S₁ S₂ : Finset E} (hdisj : Disjoint S₁ S₂) (x : V) :
    moutdeg u v dir (S₁ ∪ S₂) x = moutdeg u v dir S₁ x + moutdeg u v dir S₂ x := by
  dsimp only [moutdeg]
  rw [Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private lemma mindeg_union_disjoint {V E : Type*} [DecidableEq V] [DecidableEq E]
    (u v : E → V) (dir : E → Bool) {S₁ S₂ : Finset E} (hdisj : Disjoint S₁ S₂) (x : V) :
    mindeg u v dir (S₁ ∪ S₂) x = mindeg u v dir S₁ x + mindeg u v dir S₂ x := by
  dsimp only [mindeg]
  rw [Finset.filter_union,
    Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private def ValidTrail {V E : Type*} (u v : E → V) (S : Finset E) (L : List (E × Bool)) : Prop :=
  L ≠ [] ∧
  (∀ p ∈ L, p.1 ∈ S) ∧
  (L.map Prod.fst).Nodup ∧
  (L.map (esrc u v)).Nodup ∧
  (∀ i : ℕ, (hi : i + 1 < L.length) →
    edst u v (L[i]'(Nat.lt_of_succ_lt hi)) = esrc u v (L[i + 1]'hi))

private lemma list_count_map_eq_card_filter {V E : Type*} [DecidableEq V] [DecidableEq E]
    (f : E × Bool → V) (L : List (E × Bool)) (hnd : (L.map Prod.fst).Nodup)
    (dir : E → Bool) (hdir : ∀ p ∈ L, dir p.1 = p.2) (x : V) :
    (L.map f).count x = ((L.map Prod.fst).toFinset.filter fun e => f (e, dir e) = x).card := by
  induction L with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases hnd with ⟨hp_not, hnd_t⟩
    have hp_not_fin : p.1 ∉ (t.map Prod.fst).toFinset := by
      rw [List.mem_toFinset, List.mem_map]
      exact hp_not
    have hdir_p : dir p.1 = p.2 := hdir p (List.mem_cons_self)
    have hdir_t : ∀ q ∈ t, dir q.1 = q.2 := fun q hq => hdir q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, List.count_cons, ih hnd_t hdir_t]
    rw [List.map_cons, List.toFinset_cons, Finset.filter_insert]
    have hfp : f (p.1, dir p.1) = f p := by rw [hdir_p]
    by_cases hfx : f p = x
    · rw [if_pos (hfp.trans hfx), Finset.card_insert_of_notMem
        (fun h => hp_not_fin (Finset.mem_filter.mp h).1)]
      simp [hfx]
    · rw [if_neg (fun h => hfx (hfp.symm.trans h))]
      simp [hfx]

private lemma map_edst_perm_map_esrc {V E : Type*} (u v : E → V)
    (C : List (E × Bool)) (hne : C ≠ [])
    (hchain : ∀ i : ℕ, (hi : i + 1 < C.length) →
      edst u v (C[i]'(Nat.lt_of_succ_lt hi)) = esrc u v (C[i + 1]'hi))
    (hclose : edst u v (C.getLast hne) = esrc u v (C[0]'(List.length_pos_of_ne_nil hne))) :
    (C.map (edst u v)).Perm (C.map (esrc u v)) := by
  have hpos : 0 < C.length := List.length_pos_of_ne_nil hne
  have heq : C.map (edst u v) = (C.map (esrc u v)).tail ++ [esrc u v (C[0]'hpos)] := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      have hi : i < C.length := by simpa using h1
      rw [List.getElem_map]
      by_cases hlast : i + 1 < C.length
      · have hlen_tail : ((C.map (esrc u v)).tail).length = C.length - 1 := by simp
        rw [List.getElem_append_left (by omega)]
        rw [List.getElem_tail, List.getElem_map]
        exact hchain i hlast
      · have hi_eq : i = C.length - 1 := by omega
        have hlen_tail : ((C.map (esrc u v)).tail).length = C.length - 1 := by simp
        rw [List.getElem_append_right (by omega)]
        have hidx0 : i - ((C.map (esrc u v)).tail).length = 0 := by omega
        simp only [hidx0, List.getElem_singleton]
        have hgl : C[i]'hi = C.getLast hne := by
          rw [List.getLast_eq_getElem]
          congr 1
        rw [hgl, hclose]
  have hcons : C.map (esrc u v) = esrc u v (C[0]'hpos) :: (C.map (esrc u v)).tail := by
    clear heq hchain hclose
    cases C with
    | nil => exact absurd rfl hne
    | cons a t => simp
  rw [heq]
  conv_rhs => rw [hcons]
  exact List.perm_append_singleton _ _

private lemma exists_balanced_orientation {V E : Type*} [DecidableEq V] [DecidableEq E]
    (u v : E → V) :
    ∀ (m : ℕ) (S : Finset E), S.card = m →
      (∀ x : V, Even (mdeg u v S x)) →
      ∃ dir : E → Bool, ∀ x : V, moutdeg u v dir S x = mindeg u v dir S x := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hcard heven
    rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
    · refine ⟨fun _ => false, fun x => ?_⟩
      simp [moutdeg, mindeg]
    · have hlen_le : ∀ L : List (E × Bool), ValidTrail u v S L → L.length ≤ S.card := by
        intro L hL
        have hsub : (L.map Prod.fst).toFinset ⊆ S := by
          intro e he
          rw [List.mem_toFinset, List.mem_map] at he
          rcases he with ⟨p, hp, rfl⟩
          exact hL.2.1 p hp
        calc L.length = (L.map Prod.fst).length := (List.length_map _).symm
          _ = (L.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hL.2.2.1).symm
          _ ≤ S.card := Finset.card_le_card hsub
      let lens : Finset ℕ := (Finset.Icc 1 S.card).filter fun k =>
        ∃ L : List (E × Bool), ValidTrail u v S L ∧ L.length = k
      have h1_mem : 1 ∈ lens := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, Finset.card_pos.mpr ⟨e₀, he₀⟩⟩,
          ⟨[(e₀, false)], ?_, rfl⟩⟩
        refine ⟨List.cons_ne_nil _ _, ?_, by simp, by simp, ?_⟩
        · intro p hp
          simp only [List.mem_singleton] at hp
          subst hp; exact he₀
        · intro i hi
          simp only [List.length_singleton] at hi
          omega
      let kmax := lens.max' ⟨1, h1_mem⟩
      have hkmax_mem : kmax ∈ lens := Finset.max'_mem lens ⟨1, h1_mem⟩
      obtain ⟨L, hL, hLlen⟩ := (Finset.mem_filter.mp hkmax_mem).2
      have hLne : L ≠ [] := hL.1
      let w : V := edst u v (L.getLast hLne)
      have hw_mem : w ∈ L.map (esrc u v) := by
        by_contra hw_not
        let T : Finset E := (L.map Prod.fst).toFinset
        have hT_sub : T ⊆ S := by
          intro e he
          rw [List.mem_toFinset, List.mem_map] at he
          rcases he with ⟨p, hp, rfl⟩
          exact hL.2.1 p hp
        let dirT : E → Bool := fun e =>
          if h : ∃ b : Bool, (e, b) ∈ L then h.choose else false
        have hdirT : ∀ p ∈ L, dirT p.1 = p.2 := by
          intro p hp
          have hex : ∃ b : Bool, (p.1, b) ∈ L := ⟨p.2, hp⟩
          dsimp only [dirT]
          rw [dif_pos hex]
          have hmem_c : (p.1, hex.choose) ∈ L := hex.choose_spec
          have hnd := hL.2.2.1
          rw [List.nodup_iff_injective_getElem] at hnd
          obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hmem_c
          obtain ⟨j, hj, hLj⟩ := List.getElem_of_mem hp
          have hij : i = j := by
            have h1 : (L.map Prod.fst)[i]'(by simpa using hi) = (L.map Prod.fst)[j]'(by simpa using hj) := by
              simp [hLi, hLj]
            exact congr_arg Fin.val (@hnd ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ h1)
          subst hij
          have heq_p : (p.1, hex.choose) = p := hLi.symm.trans hLj
          exact congr_arg Prod.snd heq_p
        have hout0 : moutdeg u v dirT T w = 0 := by
          rw [moutdeg, ← list_count_map_eq_card_filter (esrc u v) L hL.2.2.1 dirT hdirT w]
          exact List.count_eq_zero.mpr hw_not
        have hin1 : mindeg u v dirT T w = 1 := by
          rw [mindeg, ← list_count_map_eq_card_filter (edst u v) L hL.2.2.1 dirT hdirT w]
          have hpos : 0 < L.length := List.length_pos_of_ne_nil hLne
          have hsplit : L = L.dropLast ++ [L.getLast hLne] := (List.dropLast_append_getLast hLne).symm
          have hnot_init : w ∉ (L.dropLast).map (edst u v) := by
            rw [List.mem_map]
            rintro ⟨p, hp, hpw⟩
            obtain ⟨i, hi, hLi⟩ := List.getElem_of_mem hp
            have hi_lt : i + 1 < L.length := by
              have hlen : L.dropLast.length = L.length - 1 := List.length_dropLast
              omega
            have hget : L[i]'(Nat.lt_of_succ_lt hi_lt) = p := by
              rw [← List.getElem_dropLast hi, hLi]
            have hch := hL.2.2.2.2 i hi_lt
            rw [hget, hpw] at hch
            apply hw_not
            rw [hch]
            exact List.mem_map.mpr ⟨L[i + 1]'hi_lt, List.getElem_mem hi_lt, rfl⟩
          conv_lhs => rw [hsplit]
          rw [List.map_append, List.count_append, List.count_eq_zero.mpr hnot_init, zero_add]
          simp [w]
        have hdegT : mdeg u v T w = 1 := by
          rw [← moutdeg_add_mindeg u v dirT T w, hout0, hin1]
        have hdeg_split : mdeg u v S w = mdeg u v T w + mdeg u v (S \ T) w := by
          have hU : T ∪ (S \ T) = S := Finset.union_sdiff_of_subset hT_sub
          conv_lhs => rw [← hU]
          exact mdeg_union_disjoint u v Finset.disjoint_sdiff w
        have hdeg_rem_pos : 0 < mdeg u v (S \ T) w := by
          rcases heven w with ⟨r, hr⟩
          omega
        have hex_edge : ∃ e' ∈ S \ T, u e' = w ∨ v e' = w := by
          dsimp only [mdeg] at hdeg_rem_pos
          by_cases h1 : 0 < ((S \ T).filter fun e => u e = w).card
          · obtain ⟨e', he'⟩ := Finset.card_pos.mp h1
            exact ⟨e', (Finset.mem_filter.mp he').1, Or.inl (Finset.mem_filter.mp he').2⟩
          · have h2 : 0 < ((S \ T).filter fun e => v e = w).card := by omega
            obtain ⟨e', he'⟩ := Finset.card_pos.mp h2
            exact ⟨e', (Finset.mem_filter.mp he').1, Or.inr (Finset.mem_filter.mp he').2⟩
        obtain ⟨e', he'_mem, he'_inc⟩ := hex_edge
        let b' : Bool := if u e' = w then false else true
        have hb'_src : esrc u v (e', b') = w := by
          dsimp only [esrc, b']
          by_cases hu : u e' = w
          · simp [hu]
          · simp only [hu, ↓reduceIte]
            exact he'_inc.resolve_left hu
        let L' : List (E × Bool) := L ++ [(e', b')]
        have hL'_valid : ValidTrail u v S L' := by
          refine ⟨by simp [L'], ?_, ?_, ?_, ?_⟩
          · intro p hp
            rw [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact hL.2.1 p hp
            · exact (Finset.mem_sdiff.mp he'_mem).1
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hL.2.2.1, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
            rw [List.mem_singleton] at hb
            subst hb; subst heq
            exact (Finset.mem_sdiff.mp he'_mem).2 (List.mem_toFinset.mpr ha)
          · rw [List.map_append, List.map_singleton, hb'_src, List.nodup_append]
            refine ⟨hL.2.2.2.1, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
            rw [List.mem_singleton] at hb
            subst hb; subst heq
            exact hw_not ha
          · intro i hi
            have hlen' : L'.length = L.length + 1 := by simp [L']
            by_cases hiL : i + 1 < L.length
            · simp only [L', List.getElem_append_left (Nat.lt_of_succ_lt hiL),
                List.getElem_append_left hiL]
              exact hL.2.2.2.2 i hiL
            · have hi_eq : i = L.length - 1 := by omega
              have hi_lt : i < L.length := by omega
              simp only [L', List.getElem_append_left hi_lt]
              have hge : L.length ≤ i + 1 := by omega
              rw [List.getElem_append_right hge]
              have hidx0 : i + 1 - L.length = 0 := by omega
              simp only [hidx0, List.getElem_singleton, hb'_src]
              have hgl : L[i]'hi_lt = L.getLast hLne := by
                rw [List.getLast_eq_getElem]
                congr 1
              rw [hgl]
        have hlen'_le : L'.length ≤ S.card := hlen_le L' hL'_valid
        have hmem_lens : L'.length ∈ lens :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by simp [L'], hlen'_le⟩, ⟨L', hL'_valid, rfl⟩⟩
        have hle_max : L'.length ≤ kmax := Finset.le_max' lens _ hmem_lens
        have hlen'_eq : L'.length = L.length + 1 := by simp [L']
        omega
      rw [List.mem_map] at hw_mem
      obtain ⟨p_j, hpj_mem, hpj_src⟩ := hw_mem
      obtain ⟨j, hj_lt, hLj⟩ := List.getElem_of_mem hpj_mem
      let C : List (E × Bool) := L.drop j
      have hC_ne : C ≠ [] := by
        intro h
        have hlen : C.length = 0 := by rw [h]; rfl
        rw [List.length_drop] at hlen
        omega
      have hC_nd : (C.map Prod.fst).Nodup := by
        have hsub : C.Sublist L := List.drop_sublist j L
        exact hL.2.2.1.sublist (hsub.map Prod.fst)
      have hC_chain : ∀ i : ℕ, (hi : i + 1 < C.length) →
          edst u v (C[i]'(Nat.lt_of_succ_lt hi)) = esrc u v (C[i + 1]'hi) := by
        intro i hi
        have hiL : j + i + 1 < L.length := by
          rw [List.length_drop] at hi; omega
        simp only [C, List.getElem_drop]
        have hidx : j + (i + 1) = j + i + 1 := by omega
        have h1 := hL.2.2.2.2 (j + i) hiL
        convert h1 using 2
      have hC_close : edst u v (C.getLast hC_ne) = esrc u v (C[0]'(List.length_pos_of_ne_nil hC_ne)) := by
        have hlast : C.getLast hC_ne = L.getLast hLne := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
          simp only [C, List.getElem_drop, List.length_drop]
          congr 1
          omega
        have hfirst : C[0]'(List.length_pos_of_ne_nil hC_ne) = p_j := by
          simp only [C, List.getElem_drop, Nat.add_zero, hLj]
        rw [hlast, hfirst, hpj_src]
      have hperm := map_edst_perm_map_esrc u v C hC_ne hC_chain hC_close
      let C_edges : Finset E := (C.map Prod.fst).toFinset
      have hC_sub : C_edges ⊆ S := by
        intro e he
        rw [List.mem_toFinset, List.mem_map] at he
        rcases he with ⟨p, hp, rfl⟩
        exact hL.2.1 p (List.mem_of_mem_drop hp)
      have hC_edges_ne : C_edges.Nonempty := by
        rcases List.exists_mem_of_ne_nil C hC_ne with ⟨p, hp⟩
        exact ⟨p.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
      let dirC : E → Bool := fun e =>
        if h : ∃ b : Bool, (e, b) ∈ C then h.choose else false
      have hdirC : ∀ p ∈ C, dirC p.1 = p.2 := by
        intro p hp
        have hex : ∃ b : Bool, (p.1, b) ∈ C := ⟨p.2, hp⟩
        dsimp only [dirC]
        rw [dif_pos hex]
        have hmem_c : (p.1, hex.choose) ∈ C := hex.choose_spec
        have hnd := hC_nd
        rw [List.nodup_iff_injective_getElem] at hnd
        obtain ⟨i, hi, hCi⟩ := List.getElem_of_mem hmem_c
        obtain ⟨j', hj', hCj⟩ := List.getElem_of_mem hp
        have hij : i = j' := by
          have h1 : (C.map Prod.fst)[i]'(by simpa using hi) = (C.map Prod.fst)[j']'(by simpa using hj') := by
            simp [hCi, hCj]
          exact congr_arg Fin.val (@hnd ⟨i, by simpa using hi⟩ ⟨j', by simpa using hj'⟩ h1)
        subst hij
        exact congr_arg Prod.snd (hCi.symm.trans hCj)
      have hC_bal : ∀ x : V, moutdeg u v dirC C_edges x = mindeg u v dirC C_edges x := by
        intro x
        rw [moutdeg, mindeg,
          ← list_count_map_eq_card_filter (esrc u v) C hC_nd dirC hdirC x,
          ← list_count_map_eq_card_filter (edst u v) C hC_nd dirC hdirC x]
        exact (hperm.count_eq x).symm
      let S' : Finset E := S \ C_edges
      have hS'_lt : S'.card < m := by
        have hU : C_edges ∪ S' = S := Finset.union_sdiff_of_subset hC_sub
        have hcard_u := Finset.card_union_of_disjoint (s := C_edges) (t := S') Finset.disjoint_sdiff
        rw [hU] at hcard_u
        have hpos : 0 < C_edges.card := Finset.card_pos.mpr hC_edges_ne
        omega
      have hS'_even : ∀ x : V, Even (mdeg u v S' x) := by
        intro x
        have hU : C_edges ∪ S' = S := Finset.union_sdiff_of_subset hC_sub
        have hsplit : mdeg u v S x = mdeg u v C_edges x + mdeg u v S' x := by
          rw [← hU, mdeg_union_disjoint u v Finset.disjoint_sdiff]
        have hC_deg : mdeg u v C_edges x = 2 * moutdeg u v dirC C_edges x := by
          rw [← moutdeg_add_mindeg u v dirC C_edges x, hC_bal x, two_mul]
        rcases heven x with ⟨r, hr⟩
        exact ⟨r - moutdeg u v dirC C_edges x, by omega⟩
      obtain ⟨dir', hdir'_bal⟩ := ih S'.card hS'_lt S' rfl hS'_even
      let dir : E → Bool := fun e => if e ∈ C_edges then dirC e else dir' e
      refine ⟨dir, fun x => ?_⟩
      have hU : C_edges ∪ S' = S := Finset.union_sdiff_of_subset hC_sub
      rw [← hU, moutdeg_union_disjoint u v dir Finset.disjoint_sdiff,
        mindeg_union_disjoint u v dir Finset.disjoint_sdiff]
      have houtC : moutdeg u v dir C_edges x = moutdeg u v dirC C_edges x := by
        dsimp only [moutdeg]
        congr 1; ext e
        simp only [Finset.mem_filter, dir]
        by_cases he : e ∈ C_edges <;> simp [he]
      have hinC : mindeg u v dir C_edges x = mindeg u v dirC C_edges x := by
        dsimp only [mindeg]
        congr 1; ext e
        simp only [Finset.mem_filter, dir]
        by_cases he : e ∈ C_edges <;> simp [he]
      have houtS' : moutdeg u v dir S' x = moutdeg u v dir' S' x := by
        dsimp only [moutdeg]
        congr 1; ext e
        simp only [Finset.mem_filter, dir]
        by_cases he : e ∈ C_edges
        · have hnot : e ∉ S' := fun h => (Finset.mem_sdiff.mp h).2 he
          simp [he, hnot]
        · simp [he]
      have hinS' : mindeg u v dir S' x = mindeg u v dir' S' x := by
        dsimp only [mindeg]
        congr 1; ext e
        simp only [Finset.mem_filter, dir]
        by_cases he : e ∈ C_edges
        · have hnot : e ∉ S' := fun h => (Finset.mem_sdiff.mp h).2 he
          simp [he, hnot]
        · simp [he]
      rw [houtC, hinC, houtS', hinS', hC_bal x, hdir'_bal x]

theorem imo_2020_p3 (n : ℕ) (PebbleSet : Finset (Pebble n)) (hP : PebbleSet.card = 4 * n)
    (h_weight : ∀ p ∈ PebbleSet, p.weight ∈ Finset.Icc 1 (4 * n))
    (h_ne_weight : ∀ p ∈ PebbleSet, ∀ q ∈ PebbleSet, p ≠ q → p.weight ≠ q.weight)
    (h_color : ∀ i, (PebbleSet.filter (fun p => p.color = i)).card = 4) :
    ∃ (P1 P2 : Finset (Pebble n)), P1 ∪ P2 = PebbleSet ∧ P1 ∩ P2 = ∅ ∧
    ∑ p ∈ P1, p.weight = ∑ p ∈ P2, p.weight ∧ (∀ i, (P1.filter (fun p => p.color = i)).card = 2) ∧
    (∀ i, (P2.filter (fun p => p.color = i)).card = 2) := by
  classical
  have him_eq : PebbleSet.image Pebble.weight = Finset.Icc 1 (4 * n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
      exact h_weight p hp
    · rw [Finset.card_image_of_injOn, hP, Nat.card_Icc]
      · omega
      · intro p hp q hq heq
        by_contra hne
        exact h_ne_weight p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hne heq
  have hex_w : ∀ k : Fin (4 * n), ∃ p ∈ PebbleSet, p.weight = k.1 + 1 := by
    intro k
    have hk_mem : k.1 + 1 ∈ PebbleSet.image Pebble.weight := by
      rw [him_eq, Finset.mem_Icc]
      omega
    exact Finset.mem_image.mp hk_mem
  let peb : Fin (4 * n) → Pebble n := fun k => (hex_w k).choose
  have hpeb_mem : ∀ k : Fin (4 * n), peb k ∈ PebbleSet := fun k => (hex_w k).choose_spec.1
  have hpeb_wt : ∀ k : Fin (4 * n), (peb k).weight = k.1 + 1 := fun k => (hex_w k).choose_spec.2
  have hpeb_inj : Function.Injective peb := by
    intro k₁ k₂ h
    have hwt : k₁.1 + 1 = k₂.1 + 1 := by
      rw [← hpeb_wt k₁, ← hpeb_wt k₂, h]
    exact Fin.ext (by omega)
  have hpeb_surj : ∀ p ∈ PebbleSet, ∃ k : Fin (4 * n), peb k = p := by
    intro p hp
    have hwt := Finset.mem_Icc.mp (h_weight p hp)
    let k : Fin (4 * n) := ⟨p.weight - 1, by omega⟩
    refine ⟨k, ?_⟩
    by_contra hne
    have h1 : (peb k).weight = p.weight := by
      rw [hpeb_wt k]
      dsimp only [k]
      omega
    exact h_ne_weight (peb k) (hpeb_mem k) p hp hne h1
  let pA : Fin (2 * n) → Pebble n := fun e => peb ⟨e.1, by omega⟩
  let pB : Fin (2 * n) → Pebble n := fun e => peb ⟨4 * n - 1 - e.1, by omega⟩
  have hpA_inj : Function.Injective pA := fun e₁ e₂ h =>
    Fin.ext (by have := congr_arg Fin.val (hpeb_inj h); dsimp at this; omega)
  have hpB_inj : Function.Injective pB := fun e₁ e₂ h =>
    Fin.ext (by have := congr_arg Fin.val (hpeb_inj h); dsimp at this; omega)
  have hpAB_disj : ∀ e₁ e₂ : Fin (2 * n), pA e₁ ≠ pB e₂ := by
    intro e₁ e₂ h
    have := congr_arg Fin.val (hpeb_inj h)
    dsimp only at this
    omega
  have hpAB_cover : ∀ p ∈ PebbleSet, (∃ e : Fin (2 * n), pA e = p) ∨ (∃ e : Fin (2 * n), pB e = p) := by
    intro p hp
    obtain ⟨k, rfl⟩ := hpeb_surj p hp
    by_cases hk : k.1 < 2 * n
    · exact Or.inl ⟨⟨k.1, hk⟩, rfl⟩
    · refine Or.inr ⟨⟨4 * n - 1 - k.1, by omega⟩, ?_⟩
      dsimp only [pB]
      congr 1
      exact Fin.ext (by dsimp; omega)
  let u : Fin (2 * n) → Fin n := fun e => (pA e).color
  let v : Fin (2 * n) → Fin n := fun e => (pB e).color
  have hdeg_set : ∀ (T : Finset (Fin (2 * n))) (i : Fin n),
      ((T.image pA ∪ T.image pB).filter fun p => p.color = i).card = mdeg u v T i := by
    intro T i
    have hdisj_AB : Disjoint (T.image pA) (T.image pB) := by
      rw [Finset.disjoint_left]
      intro p hA hB
      rcases Finset.mem_image.mp hA with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨e₂, _, heq⟩
      exact hpAB_disj e₁ e₂ heq.symm
    rw [Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj_AB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hA : ((T.image pA).filter fun p => p.color = i).card = (T.filter fun e => u e = i).card := by
      symm
      refine Finset.card_bij (fun e _ => pA e) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heT, hec⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heT, rfl⟩, hec⟩
      · intro e₁ _ e₂ _ h; exact hpA_inj h
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpim, hpc⟩
        rcases Finset.mem_image.mp hpim with ⟨e, heT, rfl⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨heT, hpc⟩, rfl⟩
    have hB : ((T.image pB).filter fun p => p.color = i).card = (T.filter fun e => v e = i).card := by
      symm
      refine Finset.card_bij (fun e _ => pB e) ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heT, hec⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, heT, rfl⟩, hec⟩
      · intro e₁ _ e₂ _ h; exact hpB_inj h
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpim, hpc⟩
        rcases Finset.mem_image.mp hpim with ⟨e, heT, rfl⟩
        exact ⟨e, Finset.mem_filter.mpr ⟨heT, hpc⟩, rfl⟩
    rw [hA, hB, mdeg]
  have huniv_eq : (Finset.univ : Finset (Fin (2 * n))).image pA ∪
      (Finset.univ : Finset (Fin (2 * n))).image pB = PebbleSet := by
    ext p
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨e, rfl⟩ | ⟨e, rfl⟩)
      · exact hpeb_mem _
      · exact hpeb_mem _
    · exact hpAB_cover p
  have hdeg_univ : ∀ i : Fin n, mdeg u v Finset.univ i = 4 := by
    intro i
    rw [← hdeg_set Finset.univ i, huniv_eq, h_color i]
  obtain ⟨dir₁, hdir₁⟩ := exists_balanced_orientation u v (2 * n) Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin])
    (fun i => by rw [hdeg_univ i]; exact ⟨2, rfl⟩)
  have hout1_eq : ∀ i : Fin n, moutdeg u v dir₁ Finset.univ i = 2 := by
    intro i
    have hsum := moutdeg_add_mindeg u v dir₁ Finset.univ i
    have hbal := hdir₁ i
    have h4 := hdeg_univ i
    omega
  have hin1_eq : ∀ i : Fin n, mindeg u v dir₁ Finset.univ i = 2 := by
    intro i
    rw [← hdir₁ i, hout1_eq i]
  let u₂ : Fin (2 * n) → Fin n ⊕ Fin n := fun e => Sum.inl (esrc u v (e, dir₁ e))
  let v₂ : Fin (2 * n) → Fin n ⊕ Fin n := fun e => Sum.inr (edst u v (e, dir₁ e))
  have hdeg2_inl : ∀ i : Fin n, mdeg u₂ v₂ Finset.univ (Sum.inl i) = 2 := by
    intro i
    have hv0 : (Finset.univ.filter fun e : Fin (2 * n) => v₂ e = Sum.inl i) = ∅ := by
      ext e; simp [v₂]
    have hu_eq : (Finset.univ.filter fun e : Fin (2 * n) => u₂ e = Sum.inl i) =
        Finset.univ.filter fun e : Fin (2 * n) => esrc u v (e, dir₁ e) = i := by
      ext e; simp [u₂]
    rw [mdeg, hu_eq, hv0, Finset.card_empty, add_zero]
    exact hout1_eq i
  have hdeg2_inr : ∀ i : Fin n, mdeg u₂ v₂ Finset.univ (Sum.inr i) = 2 := by
    intro i
    have hu0 : (Finset.univ.filter fun e : Fin (2 * n) => u₂ e = Sum.inr i) = ∅ := by
      ext e; simp [u₂]
    have hv_eq : (Finset.univ.filter fun e : Fin (2 * n) => v₂ e = Sum.inr i) =
        Finset.univ.filter fun e : Fin (2 * n) => edst u v (e, dir₁ e) = i := by
      ext e; simp [v₂]
    rw [mdeg, hu0, hv_eq, Finset.card_empty, zero_add]
    exact hin1_eq i
  obtain ⟨dir₂, hdir₂⟩ := exists_balanced_orientation u₂ v₂ (2 * n) Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin])
    (fun z => by
      cases z with
      | inl i => rw [hdeg2_inl i]; exact ⟨1, rfl⟩
      | inr i => rw [hdeg2_inr i]; exact ⟨1, rfl⟩)
  have hout2_inl : ∀ i : Fin n, moutdeg u₂ v₂ dir₂ Finset.univ (Sum.inl i) = 1 := by
    intro i
    have hsum := moutdeg_add_mindeg u₂ v₂ dir₂ Finset.univ (Sum.inl i)
    have hbal := hdir₂ (Sum.inl i)
    have h2 := hdeg2_inl i
    omega
  have hin2_inl : ∀ i : Fin n, mindeg u₂ v₂ dir₂ Finset.univ (Sum.inl i) = 1 := by
    intro i; rw [← hdir₂ (Sum.inl i), hout2_inl i]
  have hout2_inr : ∀ i : Fin n, moutdeg u₂ v₂ dir₂ Finset.univ (Sum.inr i) = 1 := by
    intro i
    have hsum := moutdeg_add_mindeg u₂ v₂ dir₂ Finset.univ (Sum.inr i)
    have hbal := hdir₂ (Sum.inr i)
    have h2 := hdeg2_inr i
    omega
  have hin2_inr : ∀ i : Fin n, mindeg u₂ v₂ dir₂ Finset.univ (Sum.inr i) = 1 := by
    intro i; rw [← hdir₂ (Sum.inr i), hout2_inr i]
  let R : Finset (Fin (2 * n)) := Finset.univ.filter fun e => dir₂ e = false
  let B : Finset (Fin (2 * n)) := Finset.univ.filter fun e => dir₂ e = true
  have hR_src : ∀ i : Fin n, (R.filter fun e => esrc u v (e, dir₁ e) = i).card = 1 := by
    intro i
    have hfilt : R.filter (fun e => esrc u v (e, dir₁ e) = i) =
        Finset.univ.filter fun e : Fin (2 * n) => esrc u₂ v₂ (e, dir₂ e) = Sum.inl i := by
      ext e
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, esrc, u₂, v₂]
      cases dir₂ e <;> simp
    rw [hfilt]
    exact hout2_inl i
  have hR_dst : ∀ i : Fin n, (R.filter fun e => edst u v (e, dir₁ e) = i).card = 1 := by
    intro i
    have hfilt : R.filter (fun e => edst u v (e, dir₁ e) = i) =
        Finset.univ.filter fun e : Fin (2 * n) => edst u₂ v₂ (e, dir₂ e) = Sum.inr i := by
      ext e
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, edst, u₂, v₂]
      cases dir₂ e <;> simp
    rw [hfilt]
    exact hin2_inr i
  have hB_src : ∀ i : Fin n, (B.filter fun e => esrc u v (e, dir₁ e) = i).card = 1 := by
    intro i
    have hfilt : B.filter (fun e => esrc u v (e, dir₁ e) = i) =
        Finset.univ.filter fun e : Fin (2 * n) => edst u₂ v₂ (e, dir₂ e) = Sum.inl i := by
      ext e
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, edst, u₂, v₂]
      cases dir₂ e <;> simp
    rw [hfilt]
    exact hin2_inl i
  have hB_dst : ∀ i : Fin n, (B.filter fun e => edst u v (e, dir₁ e) = i).card = 1 := by
    intro i
    have hfilt : B.filter (fun e => edst u v (e, dir₁ e) = i) =
        Finset.univ.filter fun e : Fin (2 * n) => esrc u₂ v₂ (e, dir₂ e) = Sum.inr i := by
      ext e
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, esrc, u₂, v₂]
      cases dir₂ e <;> simp
    rw [hfilt]
    exact hout2_inr i
  have hR_deg : ∀ i : Fin n, mdeg u v R i = 2 := by
    intro i
    rw [← moutdeg_add_mindeg u v dir₁ R i, moutdeg, mindeg, hR_src i, hR_dst i]
  have hB_deg : ∀ i : Fin n, mdeg u v B i = 2 := by
    intro i
    rw [← moutdeg_add_mindeg u v dir₁ B i, moutdeg, mindeg, hB_src i, hB_dst i]
  have hR_card : R.card = n := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := R) (t := (Finset.univ : Finset (Fin n)))
      (f := fun e => esrc u v (e, dir₁ e)) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    calc ∑ i : Fin n, (R.filter fun e => esrc u v (e, dir₁ e) = i).card
        = ∑ _i : Fin n, 1 := Finset.sum_congr rfl fun i _ => hR_src i
      _ = n := by simp
  have hB_card : B.card = n := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := B) (t := (Finset.univ : Finset (Fin n)))
      (f := fun e => esrc u v (e, dir₁ e)) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    calc ∑ i : Fin n, (B.filter fun e => esrc u v (e, dir₁ e) = i).card
        = ∑ _i : Fin n, 1 := Finset.sum_congr rfl fun i _ => hB_src i
      _ = n := by simp
  let P1 : Finset (Pebble n) := R.image pA ∪ R.image pB
  let P2 : Finset (Pebble n) := B.image pA ∪ B.image pB
  have hsum_T : ∀ T : Finset (Fin (2 * n)),
      ∑ p ∈ T.image pA ∪ T.image pB, p.weight = T.card * (4 * n + 1) := by
    intro T
    have hdisj : Disjoint (T.image pA) (T.image pB) := by
      rw [Finset.disjoint_left]
      intro p hA hB
      rcases Finset.mem_image.mp hA with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨e₂, _, heq⟩
      exact hpAB_disj e₁ e₂ heq.symm
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun e₁ _ e₂ _ h => hpA_inj h),
      Finset.sum_image (fun e₁ _ e₂ _ h => hpB_inj h),
      ← Finset.sum_add_distrib]
    have hpair : ∀ e ∈ T, (pA e).weight + (pB e).weight = 4 * n + 1 := by
      intro e _
      dsimp only [pA, pB]
      rw [hpeb_wt, hpeb_wt]
      dsimp only
      omega
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul]
  refine ⟨P1, P2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← huniv_eq]
    ext p
    simp only [P1, P2, R, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨e, _, rfl⟩ | ⟨e, _, rfl⟩) | (⟨e, _, rfl⟩ | ⟨e, _, rfl⟩))
      · exact Or.inl ⟨e, rfl⟩
      · exact Or.inr ⟨e, rfl⟩
      · exact Or.inl ⟨e, rfl⟩
      · exact Or.inr ⟨e, rfl⟩
    · rintro (⟨e, rfl⟩ | ⟨e, rfl⟩)
      · cases h : dir₂ e
        · exact Or.inl (Or.inl ⟨e, h, rfl⟩)
        · exact Or.inr (Or.inl ⟨e, h, rfl⟩)
      · cases h : dir₂ e
        · exact Or.inl (Or.inr ⟨e, h, rfl⟩)
        · exact Or.inr (Or.inr ⟨e, h, rfl⟩)
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨h1, h2⟩
    simp only [P1, P2, R, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨e₁, hf₁, rfl⟩ | ⟨e₁, hf₁, rfl⟩ <;>
      rcases h2 with ⟨e₂, ht₂, heq⟩ | ⟨e₂, ht₂, heq⟩
    · have := hpA_inj heq; subst this; rw [hf₁] at ht₂; exact Bool.false_ne_true ht₂
    · exact hpAB_disj e₁ e₂ heq.symm
    · exact hpAB_disj e₂ e₁ heq
    · have := hpB_inj heq; subst this; rw [hf₁] at ht₂; exact Bool.false_ne_true ht₂
  · rw [hsum_T R, hsum_T B, hR_card, hB_card]
  · intro i; rw [hdeg_set R i, hR_deg i]
  · intro i; rw [hdeg_set B i, hB_deg i]
