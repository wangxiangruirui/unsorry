import Mathlib

structure Domino (n k : ℕ) where
  carrier : Finset (Fin n × Fin (2 * k))
  card : carrier.card = 2
  position : ∀ i ∈ carrier, ∀ j ∈ carrier, i ≠ j →
    (i.1.val = j.1.val ∧ (i.2.val + 1 = j.2.val ∨ j.2.val + 1 = i.2.val)) ∨
    (i.2.val = j.2.val ∧ (i.1.val + 1 = j.1.val ∨ j.1.val + 1 = i.1.val))
noncomputable instance {n k} : Fintype (Domino n k) :=
  Fintype.ofInjective Domino.carrier <| by
    rintro ⟨carrier, _⟩ ⟨carrier', _⟩ (rfl : carrier = carrier')
    rfl
structure PerfectCover (n k : ℕ) where
  d_set : Finset (Domino n k)
  d_card : d_set.card = n * k
  covers : ∀ i : Fin n × Fin (2 * k), ∃ d ∈ d_set, i ∈ d.carrier
noncomputable instance {n k} : Fintype (PerfectCover n k) :=
  Fintype.ofInjective PerfectCover.d_set <| by
    rintro ⟨d, _⟩ ⟨d', _⟩ (rfl : d = d')
    rfl

private lemma Domino.ext {n k : ℕ} {d₁ d₂ : Domino n k} (h : d₁.carrier = d₂.carrier) :
    d₁ = d₂ := by
  cases d₁; cases d₂; simp only [Domino.mk.injEq]; exact h

private lemma PerfectCover.ext {n k : ℕ} {P₁ P₂ : PerfectCover n k} (h : P₁.d_set = P₂.d_set) :
    P₁ = P₂ := by
  cases P₁; cases P₂; simp only [PerfectCover.mk.injEq]; exact h

private lemma domino_carrier_eq_pair {n k : ℕ} (d : Domino n k) {x y : Fin n × Fin (2 * k)}
    (hx : x ∈ d.carrier) (hy : y ∈ d.carrier) (hxy : x ≠ y) :
    d.carrier = {x, y} := by
  have hsub : ({x, y} : Finset _) ⊆ d.carrier := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard : ({x, y} : Finset _).card = d.carrier.card := by
    rw [Finset.card_pair hxy, d.card]
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm

private lemma domino_exists_other {n k : ℕ} (d : Domino n k) {x : Fin n × Fin (2 * k)}
    (hx : x ∈ d.carrier) : ∃ y ∈ d.carrier, y ≠ x := by
  have hpos : 0 < (d.carrier.erase x).card := by
    rw [Finset.card_erase_of_mem hx, d.card]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy⟩

private lemma perfectCover_disjoint {n k : ℕ} (P : PerfectCover n k)
    {d₁ d₂ : Domino n k} (h₁ : d₁ ∈ P.d_set) (h₂ : d₂ ∈ P.d_set) (hne : d₁ ≠ d₂) :
    Disjoint d₁.carrier d₂.carrier := by
  classical
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have huniv : P.d_set.biUnion Domino.carrier = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact P.covers i
  have hcard_univ : (P.d_set.biUnion Domino.carrier).card = 2 * (n * k) := by
    rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  let S := (P.d_set.erase d₁).erase d₂
  have hmem₂ : d₂ ∈ P.d_set.erase d₁ := Finset.mem_erase.mpr ⟨hne.symm, h₂⟩
  have hScard : S.card + 2 = P.d_set.card := by
    have h1 := Finset.card_erase_add_one hmem₂
    have h2 := Finset.card_erase_add_one h₁
    dsimp only [S]
    omega
  have hsplit : P.d_set.biUnion Domino.carrier =
      (d₁.carrier ∪ d₂.carrier) ∪ S.biUnion Domino.carrier := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_union, S, Finset.mem_erase]
    constructor
    · rintro ⟨d, hd, hy⟩
      by_cases hd1 : d = d₁
      · exact Or.inl (Or.inl (hd1 ▸ hy))
      · by_cases hd2 : d = d₂
        · exact Or.inl (Or.inr (hd2 ▸ hy))
        · exact Or.inr ⟨d, ⟨hd2, hd1, hd⟩, hy⟩
    · rintro ((hy | hy) | ⟨d, ⟨_, _, hd⟩, hy⟩)
      · exact ⟨d₁, h₁, hy⟩
      · exact ⟨d₂, h₂, hy⟩
      · exact ⟨d, hd, hy⟩
  have hinter : 1 ≤ (d₁.carrier ∩ d₂.carrier).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx₁, hx₂⟩⟩
  have hu12 : (d₁.carrier ∪ d₂.carrier).card ≤ 3 := by
    have := Finset.card_union_add_card_inter d₁.carrier d₂.carrier
    rw [d₁.card, d₂.card] at this
    omega
  have huS : (S.biUnion Domino.carrier).card ≤ 2 * S.card := by
    calc (S.biUnion Domino.carrier).card
        ≤ ∑ d ∈ S, d.carrier.card := Finset.card_biUnion_le
      _ = ∑ _d ∈ S, 2 := Finset.sum_congr rfl (fun d _ => d.card)
      _ = 2 * S.card := by simp [mul_comm]
  have hle : (P.d_set.biUnion Domino.carrier).card ≤ 3 + 2 * S.card := by
    rw [hsplit]
    calc ((d₁.carrier ∪ d₂.carrier) ∪ S.biUnion Domino.carrier).card
        ≤ (d₁.carrier ∪ d₂.carrier).card + (S.biUnion Domino.carrier).card := Finset.card_union_le _ _
      _ ≤ 3 + 2 * S.card := Nat.add_le_add hu12 huS
  have hPcard := P.d_card
  omega

private lemma even_card_of_involutive_no_fix {α : Type*} [DecidableEq α]
    (f : α → α) (hinv : Function.Involutive f) :
    ∀ (m : ℕ) (S : Finset α), S.card ≤ m →
      (∀ x ∈ S, f x ∈ S) → (∀ x ∈ S, f x ≠ x) → S.card % 2 = 0 := by
  intro m
  induction m with
  | zero =>
    intro S hle _ _
    omega
  | succ m ih =>
    intro S hle hclosed hnofix
    by_cases hemp : S = ∅
    · simp [hemp]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hfx : f x ∈ S := hclosed x hx
      have hne : f x ≠ x := hnofix x hx
      let S' := (S.erase x).erase (f x)
      have hfx' : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
      have hcard : S'.card + 2 = S.card := by
        have h1 := Finset.card_erase_add_one hfx'
        have h2 := Finset.card_erase_add_one hx
        dsimp only [S']
        omega
      have hclosed' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        simp only [S', Finset.mem_erase] at hy ⊢
        rcases hy with ⟨hyfx, hyx, hyS⟩
        refine ⟨?_, ?_, hclosed y hyS⟩
        · intro h; exact hyx (by simpa [hinv y, hinv x] using congrArg f h)
        · intro h; exact hyfx (by simpa [hinv y] using congrArg f h)
      have hnofix' : ∀ y ∈ S', f y ≠ y := by
        intro y hy
        exact hnofix y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have hih := ih S' (by omega) hclosed' hnofix'
      omega

private lemma card_mod_two_eq_fixed {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hinv : Function.Involutive f) :
    Fintype.card α % 2 = Fintype.card {x : α // f x = x} % 2 := by
  let Fix := Finset.univ.filter (fun x : α => f x = x)
  let NonFix := Finset.univ.filter (fun x : α => f x ≠ x)
  have hsum : Fix.card + NonFix.card = Fintype.card α := by
    have hunion : Fix ∪ NonFix = Finset.univ := by
      ext x
      simp only [Fix, NonFix, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => em (f x = x)⟩
    have hdisj : Disjoint Fix NonFix := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hfix_card : Fix.card = Fintype.card {x : α // f x = x} := by
    rw [Fintype.card_subtype]
  have hnf_even : NonFix.card % 2 = 0 := by
    refine even_card_of_involutive_no_fix f hinv NonFix.card NonFix (le_refl _) ?_ ?_
    · intro x hx
      simp only [NonFix, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro h
      exact hx (by simpa [hinv x] using h.symm)
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  omega

-- Part 1: Diagonal swap on (2 * b) × (2 * b) board (b > 0) shows card is even
private def swapDomino {b : ℕ} (d : Domino (2 * b) b) : Domino (2 * b) b where
  carrier := d.carrier.map (Equiv.prodComm (Fin (2 * b)) (Fin (2 * b))).toEmbedding
  card := by rw [Finset.card_map, d.card]
  position := by
    intro i hi j hj hij
    rw [Finset.mem_map] at hi hj
    rcases hi with ⟨i', hi', rfl⟩
    rcases hj with ⟨j', hj', rfl⟩
    have hne : i' ≠ j' := fun h => hij (congrArg _ h)
    have hpos := d.position i' hi' j' hj' hne
    simpa [Equiv.prodComm_apply, Prod.swap, Or.comm] using hpos

private lemma swapDomino_involutive {b : ℕ} : Function.Involutive (@swapDomino b) := by
  intro d
  apply Domino.ext
  ext x
  simp only [swapDomino, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.prodComm_apply]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hx
    exact ⟨x.swap, ⟨x, hx, rfl⟩, by simp⟩

private def swapCover {b : ℕ} (P : PerfectCover (2 * b) b) : PerfectCover (2 * b) b where
  d_set := P.d_set.map ⟨swapDomino, swapDomino_involutive.injective⟩
  d_card := by rw [Finset.card_map, P.d_card]
  covers := by
    intro i
    obtain ⟨d, hd, hi⟩ := P.covers i.swap
    refine ⟨swapDomino d, Finset.mem_map.mpr ⟨d, hd, rfl⟩, ?_⟩
    rw [swapDomino, Finset.mem_map]
    exact ⟨i.swap, hi, by simp⟩

private lemma swapCover_involutive {b : ℕ} : Function.Involutive (@swapCover b) := by
  intro P
  apply PerfectCover.ext
  ext d
  simp only [swapCover, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨d₁, ⟨d₂, hd₂, rfl⟩, rfl⟩
    simpa [swapDomino_involutive d₂] using hd₂
  · intro hd
    exact ⟨swapDomino d, ⟨d, hd, rfl⟩, swapDomino_involutive d⟩

private lemma not_odd_perfectCover_even {b : ℕ} (hb : 0 < b) :
    ¬ Odd (Fintype.card (PerfectCover (2 * b) b)) := by
  classical
  have hmod := card_mod_two_eq_fixed (@swapCover b) swapCover_involutive
  have hnofix : ∀ P : PerfectCover (2 * b) b, swapCover P ≠ P := by
    intro P hfix
    let o : Fin (2 * b) × Fin (2 * b) := (⟨0, by omega⟩, ⟨0, by omega⟩)
    obtain ⟨d, hd, ho⟩ := P.covers o
    obtain ⟨j, hj, hjo⟩ := domino_exists_other d ho
    have hpos := d.position o ho j hj hjo.symm
    have hj_ne_swap : j.swap ≠ j := by
      intro h
      have h1 : j.2 = j.1 := congrArg Prod.fst h
      have hval : j.2.val = j.1.val := congrArg Fin.val h1
      rcases hpos with ⟨h1', h2' | h2'⟩ | ⟨h1', h2' | h2'⟩ <;>
        simp only [o] at h1' h2' <;> omega
    have hjswap_ne_o : j.swap ≠ o := by
      intro h
      have : j = o.swap := by simpa using congrArg Prod.swap h
      exact hjo (by simpa [o] using this)
    have hd'_mem : swapDomino d ∈ P.d_set := by
      rw [← hfix]
      exact Finset.mem_map.mpr ⟨d, hd, rfl⟩
    have ho' : o ∈ (swapDomino d).carrier := by
      rw [swapDomino, Finset.mem_map]
      exact ⟨o, ho, by simp [o]⟩
    have hjswap' : j.swap ∈ (swapDomino d).carrier := by
      rw [swapDomino, Finset.mem_map]
      exact ⟨j, hj, by simp⟩
    have hd'_ne : swapDomino d ≠ d := by
      intro heq
      have hmem : j.swap ∈ d.carrier := heq ▸ hjswap'
      rw [domino_carrier_eq_pair d ho hj hjo.symm, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hjswap_ne_o h1
      · exact hj_ne_swap h2
    have hdisj := perfectCover_disjoint P hd'_mem hd hd'_ne
    exact Finset.disjoint_left.mp hdisj ho' ho
  have hzero : Fintype.card {P : PerfectCover (2 * b) b // swapCover P = P} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨P, hP⟩ => hnofix P hP⟩
  rw [hzero] at hmod
  rintro ⟨m, hm⟩
  omega

-- Part 2: Vertical reflection on (2 * a + 1) × (2 * k) board
private def revCell (a k : ℕ) : Fin (2 * a + 1) × Fin (2 * k) ≃ Fin (2 * a + 1) × Fin (2 * k) :=
  Equiv.prodCongr Fin.revPerm (Equiv.refl _)

private lemma revCell_involutive (a k : ℕ) : Function.Involutive (revCell a k) := by
  rintro ⟨r, c⟩
  simp [revCell, Fin.rev_rev]

private lemma fin_rev_val {a : ℕ} (r : Fin (2 * a + 1)) : (Fin.rev r).val = 2 * a - r.val := by
  simp [Fin.val_rev]

private lemma revCell_fst {a k : ℕ} (x : Fin (2 * a + 1) × Fin (2 * k)) :
    (revCell a k x).1.val = 2 * a - x.1.val := by
  simp [revCell]

private lemma revCell_snd {a k : ℕ} (x : Fin (2 * a + 1) × Fin (2 * k)) :
    (revCell a k x).2.val = x.2.val := rfl

private def revDomino {a k : ℕ} (d : Domino (2 * a + 1) k) : Domino (2 * a + 1) k where
  carrier := d.carrier.map (revCell a k).toEmbedding
  card := by rw [Finset.card_map, d.card]
  position := by
    intro i hi j hj hij
    rw [Finset.mem_map] at hi hj
    rcases hi with ⟨i', hi', rfl⟩
    rcases hj with ⟨j', hj', rfl⟩
    have hne : i' ≠ j' := fun h => hij (congrArg _ h)
    have hpos := d.position i' hi' j' hj' hne
    simp only [Equiv.toEmbedding_apply, revCell_fst, revCell_snd]
    have hi1 := i'.1.isLt
    have hj1 := j'.1.isLt
    rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by omega, h2⟩
    · right; exact ⟨h1, by omega⟩

private lemma revDomino_involutive {a k : ℕ} : Function.Involutive (@revDomino a k) := by
  intro d
  apply Domino.ext
  ext x
  simp only [revDomino, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa [revCell_involutive a k z] using hz
  · intro hx
    exact ⟨revCell a k x, ⟨x, hx, rfl⟩, revCell_involutive a k x⟩

private def revCover {a k : ℕ} (P : PerfectCover (2 * a + 1) k) : PerfectCover (2 * a + 1) k where
  d_set := P.d_set.map ⟨revDomino, revDomino_involutive.injective⟩
  d_card := by rw [Finset.card_map, P.d_card]
  covers := by
    intro i
    obtain ⟨d, hd, hi⟩ := P.covers (revCell a k i)
    refine ⟨revDomino d, Finset.mem_map.mpr ⟨d, hd, rfl⟩, ?_⟩
    rw [revDomino, Finset.mem_map]
    exact ⟨revCell a k i, hi, revCell_involutive a k i⟩

private lemma revCover_involutive {a k : ℕ} : Function.Involutive (@revCover a k) := by
  intro P
  apply PerfectCover.ext
  ext d
  simp only [revCover, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨d₁, ⟨d₂, hd₂, rfl⟩, rfl⟩
    simpa [revDomino_involutive d₂] using hd₂
  · intro hd
    exact ⟨revDomino d, ⟨d, hd, rfl⟩, revDomino_involutive d⟩

private def liftTopCell (a k : ℕ) : Fin a × Fin (2 * k) ↪ Fin (2 * a + 1) × Fin (2 * k) where
  toFun x := (⟨x.1.val, by omega⟩, x.2)
  inj' := by
    rintro ⟨⟨r₁, hr₁⟩, c₁⟩ ⟨⟨r₂, hr₂⟩, c₂⟩ h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    ext
    · exact h.1
    · exact congrArg Fin.val h.2

private def liftTopDomino {a k : ℕ} (d : Domino a k) : Domino (2 * a + 1) k where
  carrier := d.carrier.map (liftTopCell a k)
  card := by rw [Finset.card_map, d.card]
  position := by
    intro i hi j hj hij
    rw [Finset.mem_map] at hi hj
    rcases hi with ⟨i', hi', rfl⟩
    rcases hj with ⟨j', hj', rfl⟩
    have hne : i' ≠ j' := fun h => hij (congrArg _ h)
    exact d.position i' hi' j' hj' hne

private lemma liftTopDomino_inj {a k : ℕ} : Function.Injective (@liftTopDomino a k) := by
  intro d₁ d₂ h
  apply Domino.ext
  have hcar : d₁.carrier.map (liftTopCell a k) = d₂.carrier.map (liftTopCell a k) :=
    congrArg Domino.carrier h
  exact Finset.map_injective (liftTopCell a k) hcar

private def liftBotDomino {a k : ℕ} (d : Domino a k) : Domino (2 * a + 1) k :=
  revDomino (liftTopDomino d)

private lemma liftBotDomino_inj {a k : ℕ} : Function.Injective (@liftBotDomino a k) :=
  revDomino_involutive.injective.comp liftTopDomino_inj

private def midDomino (a k : ℕ) (j : Fin k) : Domino (2 * a + 1) k where
  carrier := {(⟨a, by omega⟩, ⟨2 * j.val, by omega⟩), (⟨a, by omega⟩, ⟨2 * j.val + 1, by omega⟩)}
  card := by
    apply Finset.card_pair
    intro h
    have := congrArg (fun p : Fin (2 * a + 1) × Fin (2 * k) => p.2.val) h
    dsimp only at this
    omega
  position := by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · left; exact ⟨rfl, Or.inl rfl⟩
    · left; exact ⟨rfl, Or.inr rfl⟩
    · exact absurd rfl hxy

private lemma midDomino_inj (a k : ℕ) : Function.Injective (midDomino a k) := by
  intro j₁ j₂ h
  have hmem : (⟨a, by omega⟩, ⟨2 * j₁.val, by omega⟩) ∈ (midDomino a k j₂).carrier := by
    rw [← h]
    simp [midDomino]
  simp only [midDomino, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq] at hmem
  ext
  omega

private lemma revDomino_midDomino (a k : ℕ) (j : Fin k) :
    revDomino (midDomino a k j) = midDomino a k j := by
  apply Domino.ext
  ext x
  simp only [revDomino, midDomino, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Equiv.toEmbedding_apply]
  have hrev_pt : ∀ c : Fin (2 * k), revCell a k (⟨a, by omega⟩, c) = (⟨a, by omega⟩, c) := by
    intro c; ext
    · rw [revCell_fst]; dsimp only; omega
    · rfl
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩
    · left; exact hrev_pt _
    · right; exact hrev_pt _
  · rintro (rfl | rfl)
    · exact ⟨(⟨a, by omega⟩, ⟨2 * j.val, by omega⟩), Or.inl rfl, hrev_pt _⟩
    · exact ⟨(⟨a, by omega⟩, ⟨2 * j.val + 1, by omega⟩), Or.inr rfl, hrev_pt _⟩

private lemma liftTopDomino_row_lt {a k : ℕ} (d : Domino a k) {x : Fin (2 * a + 1) × Fin (2 * k)}
    (hx : x ∈ (liftTopDomino d).carrier) : x.1.val < a := by
  rw [liftTopDomino, Finset.mem_map] at hx
  rcases hx with ⟨y, _, rfl⟩
  exact y.1.isLt

private lemma liftBotDomino_row_gt {a k : ℕ} (d : Domino a k) {x : Fin (2 * a + 1) × Fin (2 * k)}
    (hx : x ∈ (liftBotDomino d).carrier) : a < x.1.val := by
  rw [liftBotDomino, revDomino, Finset.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  have hlt := liftTopDomino_row_lt d hy
  simp only [Equiv.toEmbedding_apply, revCell_fst]
  omega

private lemma midDomino_row_eq {a k : ℕ} (j : Fin k) {x : Fin (2 * a + 1) × Fin (2 * k)}
    (hx : x ∈ (midDomino a k j).carrier) : x.1.val = a := by
  simp only [midDomino, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> rfl

private lemma domino_nonempty {n k : ℕ} (d : Domino n k) : d.carrier.Nonempty := by
  have := d.card
  exact Finset.card_pos.mp (by omega)

private lemma fixed_mid_row_horizontal {a k : ℕ} (P : PerfectCover (2 * a + 1) k)
    (hfix : revCover P = P) {d : Domino (2 * a + 1) k} (hd : d ∈ P.d_set)
    {x y : Fin (2 * a + 1) × Fin (2 * k)} (hx : x ∈ d.carrier) (hy : y ∈ d.carrier)
    (hxa : x.1.val = a) : y.1.val = a := by
  by_contra hya
  have hxy : x ≠ y := fun h => hya (h ▸ hxa)
  have hxrev : revCell a k x = x := by
    ext
    · rw [revCell_fst]; omega
    · rfl
  have hyrev_ne_y : revCell a k y ≠ y := by
    intro h
    have hv : (revCell a k y).1.val = y.1.val := congrArg (fun p => p.1.val) h
    rw [revCell_fst] at hv
    have := y.1.isLt
    omega
  have hyrev_ne_x : revCell a k y ≠ x := by
    intro h
    have hv : (revCell a k y).1.val = x.1.val := congrArg (fun p => p.1.val) h
    rw [revCell_fst] at hv
    have := y.1.isLt
    omega
  have hd'_mem : revDomino d ∈ P.d_set := by
    rw [← hfix]
    exact Finset.mem_map.mpr ⟨d, hd, rfl⟩
  have hx' : x ∈ (revDomino d).carrier := by
    rw [revDomino, Finset.mem_map]
    exact ⟨x, hx, hxrev⟩
  have hy' : revCell a k y ∈ (revDomino d).carrier := by
    rw [revDomino, Finset.mem_map]
    exact ⟨y, hy, rfl⟩
  have hd'_ne : revDomino d ≠ d := by
    intro heq
    have hmem : revCell a k y ∈ d.carrier := heq ▸ hy'
    rw [domino_carrier_eq_pair d hx hy hxy, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact hyrev_ne_x h1
    · exact hyrev_ne_y h2
  have hdisj := perfectCover_disjoint P hd'_mem hd hd'_ne
  exact Finset.disjoint_left.mp hdisj hx' hx

private lemma fixed_midDomino_mem {a k : ℕ} (P : PerfectCover (2 * a + 1) k)
    (hfix : revCover P = P) :
    ∀ (j : ℕ) (hj : j < k), midDomino a k ⟨j, hj⟩ ∈ P.d_set := by
  intro j
  induction j with
  | zero =>
    intro hj
    let x : Fin (2 * a + 1) × Fin (2 * k) := (⟨a, by omega⟩, ⟨0, by omega⟩)
    obtain ⟨d, hd, hx⟩ := P.covers x
    obtain ⟨y, hy, hyx⟩ := domino_exists_other d hx
    have hya : y.1.val = a := fixed_mid_row_horizontal P hfix hd hx hy rfl
    have hpos := d.position x hx y hy hyx.symm
    have hy2 : y.2.val = 1 := by
      rcases hpos with ⟨_, h2 | h2⟩ | ⟨_, h2 | h2⟩ <;> simp only [x] at * <;> omega
    have hy_eq : y = (⟨a, by omega⟩, ⟨1, by omega⟩) := by
      ext
      · exact hya
      · exact hy2
    have hd_eq : d = midDomino a k ⟨0, hj⟩ := by
      apply Domino.ext
      rw [domino_carrier_eq_pair d hx hy hyx.symm, hy_eq]
      rfl
    exact hd_eq ▸ hd
  | succ j ih =>
    intro hj
    have hj' : j < k := Nat.lt_of_succ_lt hj
    have hprev : midDomino a k ⟨j, hj'⟩ ∈ P.d_set := ih hj'
    let x : Fin (2 * a + 1) × Fin (2 * k) := (⟨a, by omega⟩, ⟨2 * (j + 1), by omega⟩)
    obtain ⟨d, hd, hx⟩ := P.covers x
    obtain ⟨y, hy, hyx⟩ := domino_exists_other d hx
    have hya : y.1.val = a := fixed_mid_row_horizontal P hfix hd hx hy rfl
    have hpos := d.position x hx y hy hyx.symm
    have hy2_cases : y.2.val + 1 = 2 * (j + 1) ∨ 2 * (j + 1) + 1 = y.2.val := by
      rcases hpos with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp only [x] at * <;> omega
    rcases hy2_cases with hleft | hright
    · exfalso
      have hy_prev : y ∈ (midDomino a k ⟨j, hj'⟩).carrier := by
        simp only [midDomino, Finset.mem_insert, Finset.mem_singleton]
        right
        ext
        · exact hya
        · dsimp only; omega
      have hx_not_prev : x ∉ (midDomino a k ⟨j, hj'⟩).carrier := by
        simp only [midDomino, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq, x]
        omega
      have hne : d ≠ midDomino a k ⟨j, hj'⟩ := fun h => hx_not_prev (h ▸ hx)
      exact Finset.disjoint_left.mp (perfectCover_disjoint P hd hprev hne) hy hy_prev
    · have hy_eq : y = (⟨a, by omega⟩, ⟨2 * (j + 1) + 1, by omega⟩) := by
        ext
        · exact hya
        · dsimp only; omega
      have hd_eq : d = midDomino a k ⟨j + 1, hj⟩ := by
        apply Domino.ext
        rw [domino_carrier_eq_pair d hx hy hyx.symm, hy_eq]
        rfl
      exact hd_eq ▸ hd

private lemma fixed_domino_trichotomy {a k : ℕ} (P : PerfectCover (2 * a + 1) k)
    (hfix : revCover P = P) {d : Domino (2 * a + 1) k} (hd : d ∈ P.d_set) :
    (∀ x ∈ d.carrier, x.1.val < a) ∨
    (∀ x ∈ d.carrier, a < x.1.val) ∨
    (∃ j : Fin k, d = midDomino a k j) := by
  obtain ⟨x₀, hx₀⟩ := domino_nonempty d
  by_cases hxa : x₀.1.val = a
  · right; right
    let j : Fin k := ⟨x₀.2.val / 2, by have := x₀.2.isLt; omega⟩
    have hj_mem : midDomino a k j ∈ P.d_set := fixed_midDomino_mem P hfix j.val j.isLt
    have hx₀_in_mid : x₀ ∈ (midDomino a k j).carrier := by
      simp only [midDomino, Finset.mem_insert, Finset.mem_singleton]
      by_cases heven : x₀.2.val % 2 = 0
      · left; ext; exact hxa; dsimp only [j]; omega
      · right; ext; exact hxa; dsimp only [j]; omega
    by_contra hnot
    push_neg at hnot
    exact Finset.disjoint_left.mp (perfectCover_disjoint P hd hj_mem (hnot j)) hx₀ hx₀_in_mid
  · have hno_a : ∀ y ∈ d.carrier, y.1.val ≠ a := by
      intro y hy hya
      exact hxa (fixed_mid_row_horizontal P hfix hd hy hx₀ hya)
    rcases lt_or_gt_of_ne hxa with hlt | hgt
    · left
      intro y hy
      by_cases hyx : y = x₀
      · exact hyx ▸ hlt
      · have hpos := d.position x₀ hx₀ y hy (Ne.symm hyx)
        have hya := hno_a y hy
        rcases hpos with ⟨h1, _⟩ | ⟨_, h2 | h2⟩ <;> omega
    · right; left
      intro y hy
      by_cases hyx : y = x₀
      · exact hyx ▸ hgt
      · have hpos := d.position x₀ hx₀ y hy (Ne.symm hyx)
        have hya := hno_a y hy
        rcases hpos with ⟨h1, _⟩ | ⟨_, h2 | h2⟩ <;> omega

private def unliftTopDomino {a k : ℕ} (d : Domino (2 * a + 1) k)
    (hlt : ∀ x ∈ d.carrier, x.1.val < a) : Domino a k where
  carrier := d.carrier.attach.map
    ⟨fun x => (⟨x.1.1.val, hlt x.1 x.2⟩, x.1.2), by
      rintro ⟨⟨⟨r₁, _⟩, c₁⟩, h₁⟩ ⟨⟨⟨r₂, _⟩, c₂⟩, h₂⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      ext
      · exact h.1
      · exact congrArg Fin.val h.2⟩
  card := by rw [Finset.card_map, Finset.card_attach, d.card]
  position := by
    intro i hi j hj hij
    rw [Finset.mem_map] at hi hj
    rcases hi with ⟨⟨i', hi'⟩, _, rfl⟩
    rcases hj with ⟨⟨j', hj'⟩, _, rfl⟩
    have hne : i' ≠ j' := fun h => hij (by subst h; rfl)
    exact d.position i' hi' j' hj' hne

private lemma liftTopDomino_unlift {a k : ℕ} (d : Domino (2 * a + 1) k)
    (hlt : ∀ x ∈ d.carrier, x.1.val < a) :
    liftTopDomino (unliftTopDomino d hlt) = d := by
  apply Domino.ext
  ext x
  simp only [liftTopDomino, unliftTopDomino, Finset.mem_map, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, liftTopCell]
  constructor
  · rintro ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    exact hy
  · intro hx
    exact ⟨(⟨x.1.val, hlt x hx⟩, x.2), ⟨⟨x, hx⟩, rfl⟩, by ext <;> rfl⟩

private lemma unliftTopDomino_lift {a k : ℕ} (d : Domino a k) :
    unliftTopDomino (liftTopDomino d) (fun _ hx => liftTopDomino_row_lt d hx) = d := by
  apply liftTopDomino_inj
  exact liftTopDomino_unlift (liftTopDomino d) _

private noncomputable def fixedCoverEquiv (a k : ℕ) :
    PerfectCover a k ≃ {P : PerfectCover (2 * a + 1) k // revCover P = P} := by
  classical
  let eTop : Domino a k ↪ Domino (2 * a + 1) k := ⟨liftTopDomino, liftTopDomino_inj⟩
  let eBot : Domino a k ↪ Domino (2 * a + 1) k := ⟨liftBotDomino, liftBotDomino_inj⟩
  let eMid : Fin k ↪ Domino (2 * a + 1) k := ⟨midDomino a k, midDomino_inj a k⟩
  let toFun : PerfectCover a k → {P : PerfectCover (2 * a + 1) k // revCover P = P} := fun Q =>
    let S_top := Q.d_set.map eTop
    let S_bot := Q.d_set.map eBot
    let S_mid := Finset.univ.map eMid
    have hdisj_tb : Disjoint S_top S_bot := by
      rw [Finset.disjoint_left]
      intro d ht hb
      rcases Finset.mem_map.mp ht with ⟨d₁, _, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨d₂, _, heq⟩
      dsimp only [eTop, eBot, Function.Embedding.coeFn_mk] at heq
      obtain ⟨x, hx⟩ := domino_nonempty (liftTopDomino d₁)
      have hlt := liftTopDomino_row_lt d₁ hx
      have hgt := liftBotDomino_row_gt d₂ (heq.symm ▸ hx)
      omega
    have hdisj_tm : Disjoint S_top S_mid := by
      rw [Finset.disjoint_left]
      intro d ht hm
      rcases Finset.mem_map.mp ht with ⟨d₁, _, rfl⟩
      rcases Finset.mem_map.mp hm with ⟨j, _, heq⟩
      dsimp only [eTop, eMid, Function.Embedding.coeFn_mk] at heq
      obtain ⟨x, hx⟩ := domino_nonempty (liftTopDomino d₁)
      have hlt := liftTopDomino_row_lt d₁ hx
      have heq_a := midDomino_row_eq j (heq.symm ▸ hx)
      omega
    have hdisj_bm : Disjoint S_bot S_mid := by
      rw [Finset.disjoint_left]
      intro d hb hm
      rcases Finset.mem_map.mp hb with ⟨d₁, _, rfl⟩
      rcases Finset.mem_map.mp hm with ⟨j, _, heq⟩
      dsimp only [eBot, eMid, Function.Embedding.coeFn_mk] at heq
      obtain ⟨x, hx⟩ := domino_nonempty (liftBotDomino d₁)
      have hgt := liftBotDomino_row_gt d₁ hx
      have heq_a := midDomino_row_eq j (heq.symm ▸ hx)
      omega
    let P : PerfectCover (2 * a + 1) k :=
      { d_set := S_top ∪ S_bot ∪ S_mid
        d_card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_tm, hdisj_bm⟩),
              Finset.card_union_of_disjoint hdisj_tb,
              Finset.card_map, Finset.card_map, Finset.card_map,
              Q.d_card, Finset.card_univ, Fintype.card_fin]
          ring
        covers := by
          intro x
          by_cases hlt : x.1.val < a
          · obtain ⟨d, hd, hx⟩ := Q.covers (⟨x.1.val, hlt⟩, x.2)
            refine ⟨liftTopDomino d, Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_map.mpr ⟨d, hd, rfl⟩)), ?_⟩
            rw [liftTopDomino, Finset.mem_map]
            exact ⟨(⟨x.1.val, hlt⟩, x.2), hx, by ext <;> rfl⟩
          · by_cases heq : x.1.val = a
            · let j : Fin k := ⟨x.2.val / 2, by have := x.2.isLt; omega⟩
              refine ⟨midDomino a k j, Finset.mem_union_right _
                (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩), ?_⟩
              simp only [midDomino, Finset.mem_insert, Finset.mem_singleton]
              by_cases hev : x.2.val % 2 = 0
              · left; ext; exact heq; dsimp only [j]; omega
              · right; ext; exact heq; dsimp only [j]; omega
            · have hgt : a < x.1.val := by omega
              have hrev_lt : (Fin.rev x.1).val < a := by rw [fin_rev_val]; omega
              obtain ⟨d, hd, hx⟩ := Q.covers (⟨(Fin.rev x.1).val, hrev_lt⟩, x.2)
              refine ⟨liftBotDomino d, Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_map.mpr ⟨d, hd, rfl⟩)), ?_⟩
              rw [liftBotDomino, revDomino, Finset.mem_map]
              refine ⟨revCell a k x, ?_, revCell_involutive a k x⟩
              rw [liftTopDomino, Finset.mem_map]
              exact ⟨(⟨(Fin.rev x.1).val, hrev_lt⟩, x.2), hx, by
                ext
                · simp [liftTopCell, revCell]
                · simp [liftTopCell, revCell]⟩ }
    have hfix : revCover P = P := by
      apply PerfectCover.ext
      ext d
      simp only [P, revCover, S_top, S_bot, S_mid, Finset.mem_map, Finset.mem_union,
        Function.Embedding.coeFn_mk, eTop, eBot, eMid, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨d', (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨j, rfl⟩, rfl⟩
        · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
        · exact Or.inl (Or.inl ⟨q, hq, (revDomino_involutive (liftTopDomino q)).symm⟩)
        · exact Or.inr ⟨j, (revDomino_midDomino a k j).symm⟩
      · rintro ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨j, rfl⟩)
        · exact ⟨liftBotDomino q, Or.inl (Or.inr ⟨q, hq, rfl⟩), revDomino_involutive (liftTopDomino q)⟩
        · exact ⟨liftTopDomino q, Or.inl (Or.inl ⟨q, hq, rfl⟩), rfl⟩
        · exact ⟨midDomino a k j, Or.inr ⟨j, rfl⟩, revDomino_midDomino a k j⟩
    ⟨P, hfix⟩
  let invFun : {P : PerfectCover (2 * a + 1) k // revCover P = P} → PerfectCover a k := fun ⟨P, hfix⟩ =>
    let topDoms := P.d_set.filter (fun d => ∀ x ∈ d.carrier, x.1.val < a)
    let botDoms := P.d_set.filter (fun d => ∀ x ∈ d.carrier, a < x.1.val)
    let midDoms := Finset.univ.map eMid
    have hbot_eq : botDoms = topDoms.map ⟨revDomino, revDomino_involutive.injective⟩ := by
      ext d
      simp only [botDoms, topDoms, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hd, hgt⟩
        refine ⟨revDomino d, ⟨?_, ?_⟩, revDomino_involutive d⟩
        · rw [← hfix]; exact Finset.mem_map.mpr ⟨d, hd, rfl⟩
        · intro x hx
          rw [revDomino, Finset.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have := hgt y hy
          have := y.1.isLt
          simp only [Equiv.toEmbedding_apply, revCell_fst]
          omega
      · rintro ⟨d', ⟨hd', hlt'⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← hfix]; exact Finset.mem_map.mpr ⟨d', hd', rfl⟩
        · intro x hx
          rw [revDomino, Finset.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have := hlt' y hy
          simp only [Equiv.toEmbedding_apply, revCell_fst]
          omega
    have hdecomp : P.d_set = topDoms ∪ botDoms ∪ midDoms := by
      ext d
      simp only [topDoms, botDoms, midDoms, Finset.mem_union, Finset.mem_filter,
        Finset.mem_map, Finset.mem_univ, true_and, eMid, Function.Embedding.coeFn_mk]
      constructor
      · intro hd
        rcases fixed_domino_trichotomy P hfix hd with hlt | hgt | ⟨j, rfl⟩
        · exact Or.inl (Or.inl ⟨hd, hlt⟩)
        · exact Or.inl (Or.inr ⟨hd, hgt⟩)
        · exact Or.inr ⟨j, rfl⟩
      · rintro ((⟨hd, _⟩ | ⟨hd, _⟩) | ⟨j, rfl⟩)
        · exact hd
        · exact hd
        · exact fixed_midDomino_mem P hfix j.val j.isLt
    have hdisj_tb : Disjoint topDoms botDoms := by
      rw [Finset.disjoint_left]
      intro d ht hb
      obtain ⟨x, hx⟩ := domino_nonempty d
      have h1 := (Finset.mem_filter.mp ht).2 x hx
      have h2 := (Finset.mem_filter.mp hb).2 x hx
      omega
    have hdisj_tm : Disjoint topDoms midDoms := by
      rw [Finset.disjoint_left]
      intro d ht hm
      obtain ⟨x, hx⟩ := domino_nonempty d
      have h1 := (Finset.mem_filter.mp ht).2 x hx
      rcases Finset.mem_map.mp hm with ⟨j, _, rfl⟩
      have h2 := midDomino_row_eq j hx
      omega
    have hdisj_bm : Disjoint botDoms midDoms := by
      rw [Finset.disjoint_left]
      intro d hb hm
      obtain ⟨x, hx⟩ := domino_nonempty d
      have h1 := (Finset.mem_filter.mp hb).2 x hx
      rcases Finset.mem_map.mp hm with ⟨j, _, rfl⟩
      have h2 := midDomino_row_eq j hx
      omega
    have htop_card : topDoms.card = a * k := by
      have hsum : topDoms.card + botDoms.card + midDoms.card = P.d_set.card := by
        rw [hdecomp,
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_tm, hdisj_bm⟩),
            Finset.card_union_of_disjoint hdisj_tb]
      have hbc : botDoms.card = topDoms.card := by rw [hbot_eq, Finset.card_map]
      have hmc : midDoms.card = k := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hPc := P.d_card
      have hring : (2 * a + 1) * k = 2 * (a * k) + k := by ring
      omega
    let unliftEmb : {d // d ∈ topDoms} ↪ Domino a k :=
      ⟨fun d => unliftTopDomino d.1 (Finset.mem_filter.mp d.2).2, by
        rintro ⟨d₁, h₁⟩ ⟨d₂, h₂⟩ heq
        ext
        have := congrArg liftTopDomino heq
        simpa only [liftTopDomino_unlift] using this⟩
    { d_set := topDoms.attach.map unliftEmb
      d_card := by rw [Finset.card_map, Finset.card_attach, htop_card]
      covers := by
        intro x
        obtain ⟨d, hd, hx⟩ := P.covers (liftTopCell a k x)
        have hd_top : d ∈ topDoms := by
          rw [Finset.mem_filter]
          refine ⟨hd, ?_⟩
          rcases fixed_domino_trichotomy P hfix hd with hlt | hgt | ⟨j, rfl⟩
          · exact hlt
          · exfalso
            have h1 : a < x.1.val := hgt _ hx
            have h2 := x.1.isLt
            omega
          · exfalso
            have h1 : x.1.val = a := midDomino_row_eq j hx
            have h2 := x.1.isLt
            omega
        refine ⟨unliftTopDomino d (Finset.mem_filter.mp hd_top).2,
          Finset.mem_map.mpr ⟨⟨d, hd_top⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        rw [unliftTopDomino, Finset.mem_map]
        exact ⟨⟨liftTopCell a k x, hx⟩, Finset.mem_attach _ _, by ext <;> rfl⟩ }
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro Q
    apply PerfectCover.ext
    ext d
    simp only [toFun, invFun, Finset.mem_map, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨d', hd'⟩, rfl⟩
      rcases Finset.mem_filter.mp hd' with ⟨hd'mem, hlt⟩
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and,
        eTop, eBot, eMid, Function.Embedding.coeFn_mk] at hd'mem
      rcases hd'mem with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨j, rfl⟩
      · simpa only [unliftTopDomino_lift] using hq
      · exfalso
        obtain ⟨x, hx⟩ := domino_nonempty (liftBotDomino q)
        have h1 := hlt x hx
        have h2 := liftBotDomino_row_gt q hx
        omega
      · exfalso
        obtain ⟨x, hx⟩ := domino_nonempty (midDomino a k j)
        have h1 := hlt x hx
        have h2 := midDomino_row_eq j hx
        omega
    · intro hd
      have hmem : liftTopDomino d ∈ ((Q.d_set.map eTop ∪ Q.d_set.map eBot ∪ Finset.univ.map eMid).filter
          (fun d => ∀ x ∈ d.carrier, x.1.val < a)) := by
        refine Finset.mem_filter.mpr ⟨?_, fun _ hx => liftTopDomino_row_lt d hx⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d, hd, rfl⟩))
      exact ⟨⟨liftTopDomino d, hmem⟩, unliftTopDomino_lift d⟩
  · rintro ⟨P, hfix⟩
    apply Subtype.ext
    apply PerfectCover.ext
    ext d
    simp only [toFun, invFun, Finset.mem_union, Finset.mem_map, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk, eTop, eBot, eMid, Finset.mem_univ]
    constructor
    · rintro ((⟨q, ⟨⟨d', hd'⟩, rfl⟩, rfl⟩ | ⟨q, ⟨⟨d', hd'⟩, rfl⟩, rfl⟩) | ⟨j, rfl⟩)
      · have h1 := (Finset.mem_filter.mp hd').1
        simpa only [liftTopDomino_unlift] using h1
      · have h1 := (Finset.mem_filter.mp hd').1
        rw [liftBotDomino, liftTopDomino_unlift]
        dsimp only
        rw [← hfix]
        exact Finset.mem_map.mpr ⟨d', h1, rfl⟩
      · exact fixed_midDomino_mem P hfix j.val j.isLt
    · intro hd
      rcases fixed_domino_trichotomy P hfix hd with hlt | hgt | ⟨j, rfl⟩
      · left; left
        have hd' : d ∈ P.d_set.filter (fun d => ∀ x ∈ d.carrier, x.1.val < a) :=
          Finset.mem_filter.mpr ⟨hd, hlt⟩
        exact ⟨unliftTopDomino d hlt, ⟨⟨d, hd'⟩, rfl⟩, liftTopDomino_unlift d hlt⟩
      · left; right
        have hd'_mem : revDomino d ∈ P.d_set := by
          rw [← hfix]
          exact Finset.mem_map.mpr ⟨d, hd, rfl⟩
        have hd'_lt : ∀ x ∈ (revDomino d).carrier, x.1.val < a := by
          intro x hx
          rw [revDomino, Finset.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have := hgt y hy
          have := y.1.isLt
          simp only [Equiv.toEmbedding_apply, revCell_fst]
          omega
        have hd'_filt : revDomino d ∈ P.d_set.filter (fun d => ∀ x ∈ d.carrier, x.1.val < a) :=
          Finset.mem_filter.mpr ⟨hd'_mem, hd'_lt⟩
        refine ⟨unliftTopDomino (revDomino d) hd'_lt, ⟨⟨revDomino d, hd'_filt⟩, rfl⟩, ?_⟩
        rw [liftBotDomino, liftTopDomino_unlift, revDomino_involutive]
      · right
        exact ⟨j, rfl⟩

private lemma card_perfectCover_odd_mod_two (a k : ℕ) :
    Fintype.card (PerfectCover (2 * a + 1) k) % 2 = Fintype.card (PerfectCover a k) % 2 := by
  classical
  rw [card_mod_two_eq_fixed (@revCover a k) revCover_involutive]
  rw [Fintype.card_congr (fixedCoverEquiv a k)]

private lemma card_perfectCover_zero (k : ℕ) : Fintype.card (PerfectCover 0 k) = 1 := by
  haveI : Unique (PerfectCover 0 k) :=
    { default := ⟨∅, by simp, fun i => i.1.elim0⟩
      uniq := fun P => by
        apply PerfectCover.ext
        have h0 : P.d_set.card = 0 := by simpa using P.d_card
        exact Finset.card_eq_zero.mp h0 }
  exact Fintype.card_unique

private lemma odd_perfectCover_two_pow_sub_one (m : ℕ) :
    ∀ k : ℕ, Odd (Fintype.card (PerfectCover (2 ^ m - 1) k)) := by
  induction m with
  | zero =>
    intro k
    rw [pow_zero, Nat.sub_self, card_perfectCover_zero]
    exact ⟨0, rfl⟩
  | succ m ih =>
    intro k
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    have hsub : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      rw [pow_succ']
      omega
    rw [hsub, Nat.odd_iff, card_perfectCover_odd_mod_two]
    exact Nat.odd_iff.mp (ih k)

theorem egmo_2022_p5 : {n | n > 0 ∧ ∀ k > 0, Odd (Fintype.card (PerfectCover n k))} =
    (({x | ∃ m > 0, 2 ^ m - 1 = x}) : Set ℕ ) := by
  ext n
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hnpos, hodd⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.even_or_odd n with ⟨b, hb⟩ | ⟨a, ha⟩
      · exfalso
        have h2b : n = 2 * b := by omega
        have hbpos : 0 < b := by omega
        have := hodd b hbpos
        rw [h2b] at this
        exact not_odd_perfectCover_even hbpos this
      · by_cases ha0 : a = 0
        · exact ⟨1, by omega, by omega⟩
        · have hapos : 0 < a := by omega
          have hodd_a : ∀ k > 0, Odd (Fintype.card (PerfectCover a k)) := by
            intro k hk
            have := hodd k hk
            rw [ha, Nat.odd_iff, card_perfectCover_odd_mod_two] at this
            exact Nat.odd_iff.mpr this
          obtain ⟨m, hmpos, hm⟩ := ih a (by omega) hapos hodd_a
          refine ⟨m + 1, by omega, ?_⟩
          have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
          rw [pow_succ']
          omega
  · rintro ⟨m, hmpos, rfl⟩
    refine ⟨?_, fun k _ => odd_perfectCover_two_pow_sub_one m k⟩
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hmpos
    omega
