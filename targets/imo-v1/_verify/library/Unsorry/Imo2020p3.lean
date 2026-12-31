import Mathlib

open scoped Finset

private def Trail {V E : Type*} (u v : E → V) : V → V → List (E × Bool) → Prop
  | a, w, [] => a = w
  | a, w, p :: rest =>
      (if p.2 then v p.1 else u p.1) = a ∧
      Trail u v (if p.2 then u p.1 else v p.1) w rest

private lemma trail_append_singleton {V E : Type*} (u v : E → V) :
    ∀ {a w : V} {L : List (E × Bool)} (p : E × Bool),
      Trail u v a w L →
      (if p.2 then v p.1 else u p.1) = w →
      Trail u v a (if p.2 then u p.1 else v p.1) (L ++ [p])
  | _, _, [], p, h, hp => by
    dsimp only [Trail] at h ⊢
    exact ⟨hp.trans h.symm, rfl⟩
  | _, _, q :: rest, p, ⟨hq, hrest⟩, hp => by
    dsimp only [Trail, List.cons_append]
    exact ⟨hq, trail_append_singleton u v p hrest hp⟩

private lemma trail_count_eq {V E : Type*} [DecidableEq V] (u v : E → V) (x : V) :
    ∀ {a w : V} {L : List (E × Bool)}, Trail u v a w L →
      L.countP (fun p => decide ((if p.2 then u p.1 else v p.1) = x)) +
          (if a = x then 1 else 0) =
        L.countP (fun p => decide ((if p.2 then v p.1 else u p.1) = x)) +
          (if w = x then 1 else 0)
  | _, _, [], h => by
    dsimp only [Trail] at h
    subst h
    simp
  | a, w, p :: rest, ⟨hp, hrest⟩ => by
    have ih := trail_count_eq u v x hrest
    simp only [List.countP_cons, decide_eq_true_eq]
    subst hp
    by_cases h1 : (if p.2 then u p.1 else v p.1) = x <;>
    by_cases h2 : (if p.2 then v p.1 else u p.1) = x <;>
    simp only [h1, h2, ↓reduceIte] at ih ⊢ <;> omega

private def listDir {E : Type*} [DecidableEq E] : List (E × Bool) → E → Bool
  | [] => fun _ => false
  | p :: rest => fun e => if e = p.1 then p.2 else listDir rest e

private lemma countP_eq_card_filter_toFinset {E : Type*} [DecidableEq E]
    (P : E × Bool → Bool) :
    ∀ (L : List (E × Bool)), (L.map Prod.fst).Nodup →
      L.countP P = #{e ∈ (L.map Prod.fst).toFinset | P (e, listDir L e) = true}
  | [], _ => by simp
  | p :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd_rest⟩
    have ih := countP_eq_card_filter_toFinset P rest hnd_rest
    have hnotmem_fin : p.1 ∉ (rest.map Prod.fst).toFinset := by
      rwa [List.mem_toFinset]
    rw [List.map_cons, List.toFinset_cons, Finset.filter_insert]
    have hcongr :
        {e ∈ (rest.map Prod.fst).toFinset | P (e, listDir (p :: rest) e) = true} =
          {e ∈ (rest.map Prod.fst).toFinset | P (e, listDir rest e) = true} := by
      refine Finset.filter_congr fun e he => ?_
      have hne : e ≠ p.1 := fun h => hnotmem_fin (h ▸ he)
      simp [listDir, hne]
    rw [hcongr]
    simp only [List.countP_cons, listDir, ↓reduceIte]
    by_cases hP : P p = true
    · rw [if_pos hP, if_pos hP, Finset.card_insert_of_notMem]
      · omega
      · intro hmem
        exact hnotmem_fin (Finset.mem_filter.mp hmem).1
    · rw [if_neg hP, if_neg hP]
      omega

private lemma card_deg_dir_eq {V E : Type*} [DecidableEq V] [DecidableEq E]
    (u v : E → V) (f : E → Bool) (T : Finset E) (x : V) :
    #{e ∈ T | (if f e then v e else u e) = x} +
      #{e ∈ T | (if f e then u e else v e) = x} =
    #{e ∈ T | u e = x} + #{e ∈ T | v e = x} := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e s hes ih =>
    simp only [Finset.filter_insert]
    have hne1 : e ∉ {a ∈ s | (if f a then v a else u a) = x} :=
      fun h => hes (Finset.mem_filter.mp h).1
    have hne2 : e ∉ {a ∈ s | (if f a then u a else v a) = x} :=
      fun h => hes (Finset.mem_filter.mp h).1
    have hne3 : e ∉ {a ∈ s | u a = x} :=
      fun h => hes (Finset.mem_filter.mp h).1
    have hne4 : e ∉ {a ∈ s | v a = x} :=
      fun h => hes (Finset.mem_filter.mp h).1
    cases hfe : f e <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases hu : u e = x <;> by_cases hv : v e = x <;>
        simp only [hu, hv, ↓reduceIte, Finset.card_insert_of_notMem hne1,
          Finset.card_insert_of_notMem hne2, Finset.card_insert_of_notMem hne3,
          Finset.card_insert_of_notMem hne4] <;> omega
    · by_cases hu : u e = x <;> by_cases hv : v e = x <;>
        simp only [hu, hv, ↓reduceIte, Finset.card_insert_of_notMem hne1,
          Finset.card_insert_of_notMem hne2, Finset.card_insert_of_notMem hne3,
          Finset.card_insert_of_notMem hne4] <;> omega

private lemma card_filter_subset_add_sdiff {E : Type*} [DecidableEq E]
    {T S : Finset E} (hTS : T ⊆ S) (P : E → Prop) [DecidablePred P] :
    #{e ∈ S | P e} = #{e ∈ T | P e} + #{e ∈ S \ T | P e} := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro ⟨heS, hP⟩
      by_cases heT : e ∈ T
      · exact Or.inl ⟨heT, hP⟩
      · exact Or.inr ⟨⟨heS, heT⟩, hP⟩
    · rintro (⟨heT, hP⟩ | ⟨⟨heS, _⟩, hP⟩)
      · exact ⟨hTS heT, hP⟩
      · exact ⟨heS, hP⟩
  · rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he2).1).2
      (Finset.mem_filter.mp he1).1

private lemma euler_orient {V E : Type*} [DecidableEq V] [DecidableEq E]
    (u v : E → V) (S : Finset E)
    (heven : ∀ x : V, Even (#{e ∈ S | u e = x} + #{e ∈ S | v e = x})) :
    ∃ f : E → Bool, ∀ x : V,
      #{e ∈ S | (if f e then v e else u e) = x} =
      #{e ∈ S | (if f e then u e else v e) = x} := by
  induction hcard : #S using Nat.strong_induction_on generalizing S with
  | h k ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
    · exact ⟨fun _ => false, fun _ => by simp⟩
    let Valid (m : ℕ) : Prop :=
      ∃ (a w : V) (L : List (E × Bool)),
        L.length = m ∧ (∀ p ∈ L, p.1 ∈ S) ∧ (L.map Prod.fst).Nodup ∧ Trail u v a w L
    have hV1 : Valid 1 :=
      ⟨u e₀, v e₀, [(e₀, false)], rfl,
        fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact he₀,
        by simp, ⟨rfl, rfl⟩⟩
    have hVbdd : ∀ m, Valid m → m ≤ #S := by
      rintro m ⟨_, _, L, rfl, hmem, hnd, _⟩
      have hsub : (L.map Prod.fst).toFinset ⊆ S := by
        intro e he
        rw [List.mem_toFinset, List.mem_map] at he
        rcases he with ⟨p, hp, rfl⟩
        exact hmem p hp
      calc
        L.length = (L.map Prod.fst).length := (List.length_map _).symm
        _ = #(L.map Prod.fst).toFinset := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ #S := Finset.card_le_card hsub
    have hex_max : ∃ r, 1 ≤ r ∧ Valid r ∧ ¬ Valid (r + 1) := by
      classical
      have hnot : ∃ r, ¬ Valid (r + 1) := ⟨#S, fun h => by have := hVbdd _ h; omega⟩
      let r := Nat.find hnot
      have hr_not : ¬ Valid (r + 1) := Nat.find_spec hnot
      have hr_pos : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0] at hr_not
        exact hr_not hV1
      have hr_valid : Valid r := by
        have hlt : r - 1 < r := by omega
        have h := Nat.find_min hnot hlt
        rw [show r - 1 + 1 = r by omega] at h
        exact not_not.mp h
      exact ⟨r, hr_pos, hr_valid, hr_not⟩
    rcases hex_max with ⟨r, hr_pos, ⟨a, w, L, hlen, hmem, hnd, htrail⟩, hr_not⟩
    let T : Finset E := (L.map Prod.fst).toFinset
    let fL : E → Bool := listDir L
    have hT_sub : T ⊆ S := by
      intro e he
      rw [List.mem_toFinset, List.mem_map] at he
      rcases he with ⟨p, hp, rfl⟩
      exact hmem p hp
    have hT_card : #T = r := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
    have hT_src : ∀ x : V,
        L.countP (fun p => decide ((if p.2 then v p.1 else u p.1) = x)) =
          #{e ∈ T | (if fL e then v e else u e) = x} := by
      intro x
      have h := countP_eq_card_filter_toFinset
        (fun p : E × Bool => decide ((if p.2 then v p.1 else u p.1) = x)) L hnd
      simpa only [decide_eq_true_eq] using h
    have hT_dst : ∀ x : V,
        L.countP (fun p => decide ((if p.2 then u p.1 else v p.1) = x)) =
          #{e ∈ T | (if fL e then u e else v e) = x} := by
      intro x
      have h := countP_eq_card_filter_toFinset
        (fun p : E × Bool => decide ((if p.2 then u p.1 else v p.1) = x)) L hnd
      simpa only [decide_eq_true_eq] using h
    have haw : a = w := by
      by_contra hne
      have hcnt := trail_count_eq u v w htrail
      rw [hT_src w, hT_dst w, if_neg hne, if_pos rfl] at hcnt
      have hT_deg : #{e ∈ T | u e = w} + #{e ∈ T | v e = w} =
          2 * #{e ∈ T | (if fL e then v e else u e) = w} + 1 := by
        have hd := card_deg_dir_eq u v fL T w
        omega
      have hsplit_u := card_filter_subset_add_sdiff hT_sub (fun e => u e = w)
      have hsplit_v := card_filter_subset_add_sdiff hT_sub (fun e => v e = w)
      rcases heven w with ⟨m, hm⟩
      have hpos_rem : 0 < #{e ∈ S \ T | u e = w} + #{e ∈ S \ T | v e = w} := by
        omega
      have hex_edge : ∃ e ∈ S \ T, u e = w ∨ v e = w := by
        by_cases hu : 0 < #{e ∈ S \ T | u e = w}
        · obtain ⟨e, he⟩ := Finset.card_pos.mp hu
          rcases Finset.mem_filter.mp he with ⟨heST, heu⟩
          exact ⟨e, heST, Or.inl heu⟩
        · have hv : 0 < #{e ∈ S \ T | v e = w} := by omega
          obtain ⟨e, he⟩ := Finset.card_pos.mp hv
          rcases Finset.mem_filter.mp he with ⟨heST, hev⟩
          exact ⟨e, heST, Or.inr hev⟩
      rcases hex_edge with ⟨e, heST, huv⟩
      rcases Finset.mem_sdiff.mp heST with ⟨heS, heNotT⟩
      have heNotL : e ∉ L.map Prod.fst := by
        rwa [List.mem_toFinset] at heNotT
      let b : Bool := if u e = w then false else true
      have hsrc_eb : (if b then v e else u e) = w := by
        by_cases hu : u e = w
        · simp [b, hu]
        · simp [b, hu, huv.resolve_left hu]
      have htrail' := trail_append_singleton u v (e, b) htrail hsrc_eb
      have hVsucc : Valid (r + 1) := by
        refine ⟨a, if b then u e else v e, L ++ [(e, b)], ?_, ?_, ?_, htrail'⟩
        · simp [hlen]
        · intro p hp
          rw [List.mem_append, List.mem_singleton] at hp
          rcases hp with hpL | rfl
          · exact hmem p hpL
          · exact heS
        · rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hnd, List.nodup_singleton e, ?_⟩
          intro x hx y hy
          rw [List.mem_singleton] at hy
          subst hy
          intro hxy
          exact heNotL (hxy ▸ hx)
      exact hr_not hVsucc
    have hT_bal : ∀ x : V,
        #{e ∈ T | (if fL e then v e else u e) = x} =
        #{e ∈ T | (if fL e then u e else v e) = x} := by
      intro x
      have hcnt := trail_count_eq u v x htrail
      rw [hT_src x, hT_dst x, haw] at hcnt
      omega
    have heven_rem : ∀ x : V, Even (#{e ∈ S \ T | u e = x} + #{e ∈ S \ T | v e = x}) := by
      intro x
      have hsplit_u := card_filter_subset_add_sdiff hT_sub (fun e => u e = x)
      have hsplit_v := card_filter_subset_add_sdiff hT_sub (fun e => v e = x)
      have hTd := card_deg_dir_eq u v fL T x
      have hTb := hT_bal x
      rcases heven x with ⟨m, hm⟩
      refine ⟨m - #{e ∈ T | (if fL e then v e else u e) = x}, ?_⟩
      omega
    have hcard_lt : #(S \ T) < k := by
      rw [Finset.card_sdiff_of_subset hT_sub, hcard, hT_card]
      have : r ≤ k := by rw [← hT_card, ← hcard]; exact Finset.card_le_card hT_sub
      omega
    obtain ⟨fR, hfR⟩ := ih #(S \ T) hcard_lt (S \ T) heven_rem rfl
    refine ⟨fun e => if e ∈ T then fL e else fR e, fun x => ?_⟩
    let f : E → Bool := fun e => if e ∈ T then fL e else fR e
    rw [card_filter_subset_add_sdiff hT_sub (fun e => (if f e then v e else u e) = x),
        card_filter_subset_add_sdiff hT_sub (fun e => (if f e then u e else v e) = x)]
    have hT1 : #{e ∈ T | (if f e then v e else u e) = x} =
        #{e ∈ T | (if fL e then v e else u e) = x} := by
      congr 1; exact Finset.filter_congr fun e he => by simp [f, he]
    have hT2 : #{e ∈ T | (if f e then u e else v e) = x} =
        #{e ∈ T | (if fL e then u e else v e) = x} := by
      congr 1; exact Finset.filter_congr fun e he => by simp [f, he]
    have hR1 : #{e ∈ S \ T | (if f e then v e else u e) = x} =
        #{e ∈ S \ T | (if fR e then v e else u e) = x} := by
      congr 1
      refine Finset.filter_congr fun e he => ?_
      have heNotT : e ∉ T := (Finset.mem_sdiff.mp he).2
      simp [f, heNotT]
    have hR2 : #{e ∈ S \ T | (if f e then u e else v e) = x} =
        #{e ∈ S \ T | (if fR e then u e else v e) = x} := by
      congr 1
      refine Finset.filter_congr fun e he => ?_
      have heNotT : e ∉ T := (Finset.mem_sdiff.mp he).2
      simp [f, heNotT]
    rw [hT1, hT2, hR1, hR2, hT_bal x, hfR x]

theorem imo2020p3 {n : ℕ} {c : Fin (4 * n) → Fin n} (h : ∀ i, #{j | c j = i} = 4) :
    ∃ S : Finset (Fin (4 * n)), ∑ i ∈ S, ((i : ℕ) + 1) = ∑ i ∈ Sᶜ, ((i : ℕ) + 1) ∧
      ∀ i, #{j ∈ S | c j = i} = 2 := by
  let lo : Fin (2 * n) → Fin (4 * n) := fun k => ⟨k.1, by omega⟩
  let hi : Fin (2 * n) → Fin (4 * n) := fun k => ⟨4 * n - 1 - k.1, by omega⟩
  have hlo_inj : Function.Injective lo := by
    intro a b hab
    have hval : a.1 = b.1 := congrArg (Fin.val : Fin (4 * n) → ℕ) hab
    exact Fin.ext hval
  have hhi_inj : Function.Injective hi := by
    intro a b hab
    have hval : 4 * n - 1 - a.1 = 4 * n - 1 - b.1 := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hdisj_img : Disjoint (Finset.univ.image lo) (Finset.univ.image hi) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hba⟩
    have hval : 4 * n - 1 - b.1 = a.1 := congrArg Fin.val hba
    omega
  have huniv_eq : (Finset.univ : Finset (Fin (4 * n))) =
      Finset.univ.image lo ∪ Finset.univ.image hi := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_iff, true_and]
    by_cases hx : x.1 < 2 * n
    · exact Or.inl ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
    · refine Or.inr ⟨⟨4 * n - 1 - x.1, by omega⟩, Fin.ext ?_⟩
      dsimp only [hi]
      omega
  let u : Fin (2 * n) → Fin n := fun k => c (lo k)
  let v : Fin (2 * n) → Fin n := fun k => c (hi k)
  have hdeg4 : ∀ x : Fin n,
      #{k ∈ (Finset.univ : Finset (Fin (2 * n))) | u k = x} +
        #{k ∈ (Finset.univ : Finset (Fin (2 * n))) | v k = x} = 4 := by
    intro x
    have hlo_card : #{k ∈ (Finset.univ : Finset (Fin (2 * n))) | u k = x} =
        #{j ∈ Finset.univ.image lo | c j = x} := by
      have himg : ({j ∈ Finset.univ.image lo | c j = x} : Finset (Fin (4 * n))) =
          ({k ∈ (Finset.univ : Finset (Fin (2 * n))) | u k = x}).image lo := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨k, rfl⟩, hcj⟩
          exact ⟨k, hcj, rfl⟩
        · rintro ⟨k, huk, rfl⟩
          exact ⟨⟨k, rfl⟩, huk⟩
      rw [himg, Finset.card_image_of_injective _ hlo_inj]
    have hhi_card : #{k ∈ (Finset.univ : Finset (Fin (2 * n))) | v k = x} =
        #{j ∈ Finset.univ.image hi | c j = x} := by
      have himg : ({j ∈ Finset.univ.image hi | c j = x} : Finset (Fin (4 * n))) =
          ({k ∈ (Finset.univ : Finset (Fin (2 * n))) | v k = x}).image hi := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨k, rfl⟩, hcj⟩
          exact ⟨k, hcj, rfl⟩
        · rintro ⟨k, hvk, rfl⟩
          exact ⟨⟨k, rfl⟩, hvk⟩
      rw [himg, Finset.card_image_of_injective _ hhi_inj]
    rw [hlo_card, hhi_card, ← Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj_img), ← Finset.filter_union, ← huniv_eq]
    exact h x
  obtain ⟨f₁, hf₁⟩ := euler_orient u v Finset.univ (fun x => ⟨2, by have := hdeg4 x; omega⟩)
  let u₁ : Fin (2 * n) → Fin n := fun k => if f₁ k then v k else u k
  let v₁ : Fin (2 * n) → Fin n := fun k => if f₁ k then u k else v k
  have hu₁_eq2 : ∀ x : Fin n, #{k ∈ (Finset.univ : Finset (Fin (2 * n))) | u₁ k = x} = 2 := by
    intro x
    have hsum := card_deg_dir_eq u v f₁ Finset.univ x
    have hbal := hf₁ x
    have h4 := hdeg4 x
    dsimp only [u₁]
    omega
  have hv₁_eq2 : ∀ x : Fin n, #{k ∈ (Finset.univ : Finset (Fin (2 * n))) | v₁ k = x} = 2 := by
    intro x
    have hsum := card_deg_dir_eq u v f₁ Finset.univ x
    have hbal := hf₁ x
    have h4 := hdeg4 x
    dsimp only [v₁]
    omega
  let u' : Fin (2 * n) → Fin n ⊕ Fin n := fun k => Sum.inl (u₁ k)
  let v' : Fin (2 * n) → Fin n ⊕ Fin n := fun k => Sum.inr (v₁ k)
  have heven' : ∀ z : Fin n ⊕ Fin n,
      Even (#{k ∈ (Finset.univ : Finset (Fin (2 * n))) | u' k = z} +
            #{k ∈ (Finset.univ : Finset (Fin (2 * n))) | v' k = z}) := by
    rintro (x | y)
    · have h0 : #{k ∈ (Finset.univ : Finset (Fin (2 * n))) | v' k = Sum.inl x} = 0 := by
        simp [v']
      have h2 : #{k ∈ (Finset.univ : Finset (Fin (2 * n))) | u' k = Sum.inl x} = 2 := by
        simpa [u'] using hu₁_eq2 x
      rw [h0, h2]
      exact ⟨1, rfl⟩
    · have h0 : #{k ∈ (Finset.univ : Finset (Fin (2 * n))) | u' k = Sum.inr y} = 0 := by
        simp [u']
      have h2 : #{k ∈ (Finset.univ : Finset (Fin (2 * n))) | v' k = Sum.inr y} = 2 := by
        simpa [v'] using hv₁_eq2 y
      rw [h0, h2]
      exact ⟨1, rfl⟩
  obtain ⟨f₂, hf₂⟩ := euler_orient u' v' Finset.univ heven'
  let R : Finset (Fin (2 * n)) := {k ∈ Finset.univ | f₂ k = false}
  let B : Finset (Fin (2 * n)) := {k ∈ Finset.univ | f₂ k = true}
  have hRu₁ : ∀ x : Fin n, #{k ∈ R | u₁ k = x} = 1 := by
    intro x
    have hbal := hf₂ (Sum.inl x)
    have hL : #{k ∈ (Finset.univ : Finset (Fin (2 * n))) |
        (if f₂ k then v' k else u' k) = Sum.inl x} = #{k ∈ R | u₁ k = x} := by
      congr 1
      ext k
      cases hf2k : f₂ k <;> simp [R, u', v', hf2k]
    have hR : #{k ∈ (Finset.univ : Finset (Fin (2 * n))) |
        (if f₂ k then u' k else v' k) = Sum.inl x} = #{k ∈ B | u₁ k = x} := by
      congr 1
      ext k
      cases hf2k : f₂ k <;> simp [B, u', v', hf2k]
    have htot : #{k ∈ R | u₁ k = x} + #{k ∈ B | u₁ k = x} = 2 := by
      rw [← Finset.card_union_of_disjoint]
      · convert hu₁_eq2 x using 2
        ext k
        cases hf2k : f₂ k <;> simp [R, B, hf2k]
      · rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk1).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk2).1).2
        rw [h1] at h2
        exact Bool.noConfusion h2
    rw [hL, hR] at hbal
    omega
  have hRv₁ : ∀ x : Fin n, #{k ∈ R | v₁ k = x} = 1 := by
    intro x
    have hbal := hf₂ (Sum.inr x)
    have hL : #{k ∈ (Finset.univ : Finset (Fin (2 * n))) |
        (if f₂ k then v' k else u' k) = Sum.inr x} = #{k ∈ B | v₁ k = x} := by
      congr 1
      ext k
      cases hf2k : f₂ k <;> simp [B, u', v', hf2k]
    have hR : #{k ∈ (Finset.univ : Finset (Fin (2 * n))) |
        (if f₂ k then u' k else v' k) = Sum.inr x} = #{k ∈ R | v₁ k = x} := by
      congr 1
      ext k
      cases hf2k : f₂ k <;> simp [R, u', v', hf2k]
    have htot : #{k ∈ R | v₁ k = x} + #{k ∈ B | v₁ k = x} = 2 := by
      rw [← Finset.card_union_of_disjoint]
      · convert hv₁_eq2 x using 2
        ext k
        cases hf2k : f₂ k <;> simp [R, B, hf2k]
      · rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk1).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk2).1).2
        rw [h1] at h2
        exact Bool.noConfusion h2
    rw [hL, hR] at hbal
    omega
  let S : Finset (Fin (4 * n)) := R.image lo ∪ R.image hi
  have hSc : Sᶜ = B.image lo ∪ B.image hi := by
    ext j
    simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_image, S, R, B,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hj : (∃ k, lo k = j) ∨ (∃ k, hi k = j) := by
      have hmem : j ∈ Finset.univ.image lo ∪ Finset.univ.image hi := by
        rw [← huniv_eq]; exact Finset.mem_univ j
      simpa only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] using hmem
    constructor
    · intro hnotS
      rcases hj with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left
        refine ⟨k, ?_, rfl⟩
        cases hf2k : f₂ k
        · exfalso; exact hnotS (Or.inl ⟨k, hf2k, rfl⟩)
        · rfl
      · right
        refine ⟨k, ?_, rfl⟩
        cases hf2k : f₂ k
        · exfalso; exact hnotS (Or.inr ⟨k, hf2k, rfl⟩)
        · rfl
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) (⟨k', hk', hkk⟩ | ⟨k', hk', hkk⟩)
      · have := hlo_inj hkk; subst this; rw [hk] at hk'; exact Bool.noConfusion hk'
      · exact Finset.disjoint_left.mp hdisj_img
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨k', Finset.mem_univ _, hkk⟩)
      · exact Finset.disjoint_left.mp hdisj_img
          (Finset.mem_image.mpr ⟨k', Finset.mem_univ _, hkk⟩)
          (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      · have := hhi_inj hkk; subst this; rw [hk] at hk'; exact Bool.noConfusion hk'
  have hcolS : ∀ x : Fin n, #{j ∈ S | c j = x} = 2 := by
    intro x
    have hdisjR : Disjoint (R.image lo) (R.image hi) :=
      hdisj_img.mono (Finset.image_subset_image (Finset.subset_univ _))
        (Finset.image_subset_image (Finset.subset_univ _))
    dsimp only [S]
    rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisjR)]
    have h1 : #{j ∈ R.image lo | c j = x} = #{k ∈ R | u k = x} := by
      have himg : ({j ∈ R.image lo | c j = x} : Finset (Fin (4 * n))) =
          ({k ∈ R | u k = x}).image lo := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨k, hkR, rfl⟩, hcj⟩
          exact ⟨k, ⟨hkR, hcj⟩, rfl⟩
        · rintro ⟨k, ⟨hkR, huk⟩, rfl⟩
          exact ⟨⟨k, hkR, rfl⟩, huk⟩
      rw [himg, Finset.card_image_of_injective _ hlo_inj]
    have h2 : #{j ∈ R.image hi | c j = x} = #{k ∈ R | v k = x} := by
      have himg : ({j ∈ R.image hi | c j = x} : Finset (Fin (4 * n))) =
          ({k ∈ R | v k = x}).image hi := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨k, hkR, rfl⟩, hcj⟩
          exact ⟨k, ⟨hkR, hcj⟩, rfl⟩
        · rintro ⟨k, ⟨hkR, hvk⟩, rfl⟩
          exact ⟨⟨k, hkR, rfl⟩, hvk⟩
      rw [himg, Finset.card_image_of_injective _ hhi_inj]
    rw [h1, h2, ← card_deg_dir_eq u v f₁ R x]
    have hu1 := hRu₁ x
    have hv1 := hRv₁ x
    dsimp only [u₁, v₁] at hu1 hv1
    omega
  have hR_card : #R = n := by
    have hsum_R : ∑ x : Fin n, #{k ∈ R | u₁ k = x} = #R := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun ⟨_, hk, _⟩ => hk, fun hk => ⟨u₁ k, hk, rfl⟩⟩
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        exact hxy ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
    rw [← hsum_R]
    simp [hRu₁]
  have hB_card : #B = n := by
    have hRB_disj : Disjoint R B := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := (Finset.mem_filter.mp hk1).2
      have h2 := (Finset.mem_filter.mp hk2).2
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hRB_union : R ∪ B = Finset.univ := by
      ext k
      cases hf2k : f₂ k <;> simp [R, B, hf2k]
    have htot := Finset.card_union_of_disjoint hRB_disj
    rw [hRB_union, Finset.card_univ, Fintype.card_fin, hR_card] at htot
    omega
  have hsum_pair : ∀ A : Finset (Fin (2 * n)),
      ∑ i ∈ A.image lo ∪ A.image hi, ((i : ℕ) + 1) = #A * (4 * n + 1) := by
    intro A
    have hdisjA : Disjoint (A.image lo) (A.image hi) :=
      hdisj_img.mono (Finset.image_subset_image (Finset.subset_univ _))
        (Finset.image_subset_image (Finset.subset_univ _))
    rw [Finset.sum_union hdisjA,
      Finset.sum_image (fun a _ b _ h => hlo_inj h),
      Finset.sum_image (fun a _ b _ h => hhi_inj h),
      ← Finset.sum_add_distrib]
    have hconst : ∑ k ∈ A, (((lo k : ℕ) + 1) + ((hi k : ℕ) + 1)) =
        ∑ _k ∈ A, (4 * n + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [lo, hi]
      omega
    rw [hconst, Finset.sum_const, smul_eq_mul]
  refine ⟨S, ?_, hcolS⟩
  rw [hSc, hsum_pair R, hsum_pair B, hR_card, hB_card]
