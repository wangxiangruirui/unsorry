import Mathlib

abbrev Cards := Finset.Icc 1 100
abbrev Boxes := Fin 3
abbrev Trick := ℕ → Boxes
def trick_works (f : Cards → Boxes) (t : Trick) : Prop :=
  ∀ c₁ c₂ : Cards,
  (f c₁ = 0 → f c₂ = 1 → t (c₁.1 + c₂.1) = 2) ∧
  (f c₁ = 0 → f c₂ = 2 → t (c₁.1 + c₂.1) = 1) ∧
  (f c₁ = 1 → f c₂ = 2 → t (c₁.1 + c₂.1) = 0)

private lemma boxes_cases (x : Boxes) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private def cardOf (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 100) : Cards :=
  ⟨k, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩

private def modAlloc : Cards → Boxes :=
  fun c => ⟨(c.1 - 1) % 3, Nat.mod_lt _ (by decide)⟩

private def endAlloc : Cards → Boxes :=
  fun c => if c.1 = 1 then 0 else if c.1 = 100 then 2 else 1

private lemma trick_works_symm {f : Cards → Boxes} {t : Trick} (ht : trick_works f t)
    {c₁ c₂ : Cards} {x y z : Boxes} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h1 : f c₁ = x) (h2 : f c₂ = y) : t (c₁.1 + c₂.1) = z := by
  have h12 := ht c₁ c₂
  have h21 := ht c₂ c₁
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [add_comm]

private lemma trick_works_comp {f : Cards → Boxes} {t : Trick} (ht : trick_works f t)
    (π : Equiv.Perm Boxes) : trick_works (π ∘ f) (π ∘ t) := by
  intro c₁ c₂
  refine ⟨?_, ?_, ?_⟩ <;> intro h1 h2
  · have h1' : f c₁ = π.symm 0 := by simpa using congr_arg π.symm h1
    have h2' : f c₂ = π.symm 1 := by simpa using congr_arg π.symm h2
    have ht' : t (c₁.1 + c₂.1) = π.symm 2 := trick_works_symm ht
      (fun h => by have := π.symm.injective h; exact absurd this (by decide))
      (fun h => by have := π.symm.injective h; exact absurd this (by decide))
      (fun h => by have := π.symm.injective h; exact absurd this (by decide))
      h1' h2'
    simpa [Function.comp] using congr_arg π ht'
  · have h1' : f c₁ = π.symm 0 := by simpa using congr_arg π.symm h1
    have h2' : f c₂ = π.symm 2 := by simpa using congr_arg π.symm h2
    have ht' : t (c₁.1 + c₂.1) = π.symm 1 := trick_works_symm ht
      (fun h => by have := π.symm.injective h; exact absurd this (by decide))
      (fun h => by have := π.symm.injective h; exact absurd this (by decide))
      (fun h => by have := π.symm.injective h; exact absurd this (by decide))
      h1' h2'
    simpa [Function.comp] using congr_arg π ht'
  · have h1' : f c₁ = π.symm 1 := by simpa using congr_arg π.symm h1
    have h2' : f c₂ = π.symm 2 := by simpa using congr_arg π.symm h2
    have ht' : t (c₁.1 + c₂.1) = π.symm 0 := trick_works_symm ht
      (fun h => by have := π.symm.injective h; exact absurd this (by decide))
      (fun h => by have := π.symm.injective h; exact absurd this (by decide))
      (fun h => by have := π.symm.injective h; exact absurd this (by decide))
      h1' h2'
    simpa [Function.comp] using congr_arg π ht'

private lemma modAlloc_good : Function.Surjective modAlloc ∧ ∃ t : Trick, trick_works modAlloc t := by
  constructor
  · intro b
    fin_cases b
    · exact ⟨cardOf 1 (by omega) (by omega), by decide⟩
    · exact ⟨cardOf 2 (by omega) (by omega), by decide⟩
    · exact ⟨cardOf 3 (by omega) (by omega), by decide⟩
  · refine ⟨fun s => if s % 3 = 0 then 2 else if s % 3 = 1 then 1 else 0, ?_⟩
    intro c₁ c₂
    have hc1 := Finset.mem_Icc.mp c₁.2
    have hc2 := Finset.mem_Icc.mp c₂.2
    refine ⟨?_, ?_, ?_⟩ <;> intro h1 h2
    · have hm1 : (c₁.1 - 1) % 3 = 0 := congr_arg Fin.val h1
      have hm2 : (c₂.1 - 1) % 3 = 1 := congr_arg Fin.val h2
      have hs : (c₁.1 + c₂.1) % 3 = 0 := by omega
      simp [hs]
    · have hm1 : (c₁.1 - 1) % 3 = 0 := congr_arg Fin.val h1
      have hm2 : (c₂.1 - 1) % 3 = 2 := congr_arg Fin.val h2
      have hs : (c₁.1 + c₂.1) % 3 = 1 := by omega
      simp [hs]
    · have hm1 : (c₁.1 - 1) % 3 = 1 := congr_arg Fin.val h1
      have hm2 : (c₂.1 - 1) % 3 = 2 := congr_arg Fin.val h2
      have hs : (c₁.1 + c₂.1) % 3 = 2 := by omega
      simp [hs]

private lemma endAlloc_good : Function.Surjective endAlloc ∧ ∃ t : Trick, trick_works endAlloc t := by
  constructor
  · intro b
    fin_cases b
    · exact ⟨cardOf 1 (by omega) (by omega), by decide⟩
    · exact ⟨cardOf 2 (by omega) (by omega), by decide⟩
    · exact ⟨cardOf 100 (by omega) (by omega), by decide⟩
  · refine ⟨fun s => if s ≤ 100 then 2 else if s = 101 then 1 else 0, ?_⟩
    intro c₁ c₂
    have hc1 := Finset.mem_Icc.mp c₁.2
    have hc2 := Finset.mem_Icc.mp c₂.2
    refine ⟨?_, ?_, ?_⟩ <;> intro h1 h2
    · have h1' : c₁.1 = 1 := by
        dsimp only [endAlloc] at h1; split_ifs at h1 <;> simp_all
      have h2' : c₂.1 ≠ 1 ∧ c₂.1 ≠ 100 := by
        dsimp only [endAlloc] at h2; split_ifs at h2 <;> simp_all
      have hs : c₁.1 + c₂.1 ≤ 100 := by omega
      simp [hs]
    · have h1' : c₁.1 = 1 := by
        dsimp only [endAlloc] at h1; split_ifs at h1 <;> simp_all
      have h2' : c₂.1 = 100 := by
        dsimp only [endAlloc] at h2; split_ifs at h2 <;> simp_all
      have hs : c₁.1 + c₂.1 = 101 := by omega
      simp [hs]
    · have h1' : c₁.1 ≠ 1 ∧ c₁.1 ≠ 100 := by
        dsimp only [endAlloc] at h1; split_ifs at h1 <;> simp_all
      have h2' : c₂.1 = 100 := by
        dsimp only [endAlloc] at h2; split_ifs at h2 <;> simp_all
      have hs1 : ¬ c₁.1 + c₂.1 ≤ 100 := by omega
      have hs2 : c₁.1 + c₂.1 ≠ 101 := by omega
      simp [hs1, hs2]

private lemma classify_normalized (f : Cards → Boxes) (hsurj : Function.Surjective f)
    (t : Trick) (ht : trick_works f t)
    (hf1 : f (cardOf 1 (by omega) (by omega)) = 0)
    (hfirst1 : ∀ k (h1 : 1 ≤ k) (h2 : k ≤ 100),
      (∀ j (hj1 : 1 ≤ j) (hj2 : j < k), f (cardOf j hj1 (by omega)) = 0) →
      f (cardOf k h1 h2) ≠ 0 → f (cardOf k h1 h2) = 1) :
    f = modAlloc ∨ f = endAlloc := by
  let g : ℕ → Boxes := fun k => if h : 1 ≤ k ∧ k ≤ 100 then f ⟨k, Finset.mem_Icc.mpr h⟩ else 0
  have hg_eq : ∀ c : Cards, g c.1 = f c := by
    intro c
    have hc := Finset.mem_Icc.mp c.2
    simp only [g, dif_pos hc]
  have hg_card : ∀ k (h1 : 1 ≤ k) (h2 : k ≤ 100), g k = f (cardOf k h1 h2) := by
    intro k h1 h2
    simp only [g, cardOf, dif_pos (And.intro h1 h2)]
  have hsum_trick : ∀ x y (hx1 : 1 ≤ x) (hx2 : x ≤ 100) (hy1 : 1 ≤ y) (hy2 : y ≤ 100)
      (a b c : Boxes), a ≠ b → a ≠ c → b ≠ c → g x = a → g y = b → t (x + y) = c := by
    intro x y hx1 hx2 hy1 hy2 a b c hab hac hbc hgx hgy
    rw [hg_card x hx1 hx2] at hgx
    rw [hg_card y hy1 hy2] at hgy
    exact trick_works_symm ht hab hac hbc hgx hgy
  have hg1 : g 1 = 0 := by rw [hg_card 1 (by omega) (by omega)]; exact hf1
  let nonZero : Finset ℕ := (Finset.Icc 1 100).filter fun k => g k ≠ 0
  have hnz_ne : nonZero.Nonempty := by
    obtain ⟨c, hc⟩ := hsurj 1
    refine ⟨c.1, Finset.mem_filter.mpr ⟨c.2, ?_⟩⟩
    rw [hg_eq c, hc]; decide
  let a : ℕ := nonZero.min' hnz_ne
  have ha_mem : a ∈ nonZero := Finset.min'_mem nonZero hnz_ne
  have ha_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem).1
  have ha_ne0 : g a ≠ 0 := (Finset.mem_filter.mp ha_mem).2
  have ha_gt1 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a = 1 := by omega
    rw [ha1] at ha_ne0
    exact ha_ne0 hg1
  have hlt_a_zero : ∀ j, 1 ≤ j → j < a → g j = 0 := by
    intro j hj1 hja
    by_contra hne
    have hj_mem : j ∈ nonZero := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, hne⟩
    have := Finset.min'_le nonZero j hj_mem
    omega
  have hga : g a = 1 := by
    rw [hg_card a ha_icc.1 ha_icc.2]
    refine hfirst1 a ha_icc.1 ha_icc.2 (fun j hj1 hj2 => ?_) ?_
    · rw [← hg_card j hj1 (by omega)]
      exact hlt_a_zero j hj1 hj2
    · rwa [← hg_card a ha_icc.1 ha_icc.2]
  let twos : Finset ℕ := (Finset.Icc 1 100).filter fun k => g k = 2
  have htwos_ne : twos.Nonempty := by
    obtain ⟨c, hc⟩ := hsurj 2
    exact ⟨c.1, Finset.mem_filter.mpr ⟨c.2, by rw [hg_eq c, hc]⟩⟩
  let b : ℕ := twos.min' htwos_ne
  have hb_mem : b ∈ twos := Finset.min'_mem twos htwos_ne
  have hb_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1
  have hgb : g b = 2 := (Finset.mem_filter.mp hb_mem).2
  have hlt_b_ne2 : ∀ j, 1 ≤ j → j < b → g j ≠ 2 := by
    intro j hj1 hjb h2
    have hj_mem : j ∈ twos := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, h2⟩
    have := Finset.min'_le twos j hj_mem
    omega
  have ha_lt_b : a < b := by
    by_contra hge
    have hle : b ≤ a := by omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · have := hlt_a_zero b hb_icc.1 hlt
      rw [hgb] at this; exact absurd this (by decide)
    · rw [← heq, hgb] at hga; exact absurd hga (by decide)
  have ha_eq2 : a = 2 := by
    by_contra ha_ne2
    have ha3 : 3 ≤ a := by omega
    have hg2 : g 2 = 0 := hlt_a_zero 2 (by omega) (by omega)
    have hga1 : g (a - 1) = 0 := hlt_a_zero (a - 1) (by omega) (by omega)
    have hgb1_ne2 : g (b - 1) ≠ 2 := hlt_b_ne2 (b - 1) (by omega) (by omega)
    have hgb1_cases : g (b - 1) = 0 ∨ g (b - 1) = 1 ∨ g (b - 1) = 2 := by
      generalize g (b - 1) = x; fin_cases x <;> simp
    rcases hgb1_cases with h | h | h
    · have h1 := hsum_trick (a - 1) b (by omega) (by omega) hb_icc.1 hb_icc.2 0 2 1
        (by decide) (by decide) (by decide) hga1 hgb
      have h2 := hsum_trick a (b - 1) ha_icc.1 ha_icc.2 (by omega) (by omega) 1 0 2
        (by decide) (by decide) (by decide) hga h
      have heq : (a - 1) + b = a + (b - 1) := by omega
      rw [heq, h2] at h1
      exact absurd h1 (by decide)
    · have h1 := hsum_trick 1 b (by omega) (by omega) hb_icc.1 hb_icc.2 0 2 1
        (by decide) (by decide) (by decide) hg1 hgb
      have h2 := hsum_trick 2 (b - 1) (by omega) (by omega) (by omega) (by omega) 0 1 2
        (by decide) (by decide) (by decide) hg2 h
      have heq : 1 + b = 2 + (b - 1) := by omega
      rw [heq, h2] at h1
      exact absurd h1 (by decide)
    · exact hgb1_ne2 h
  have hg2 : g 2 = 1 := (congrArg g ha_eq2).symm.trans hga
  have hmid_all_one : 4 ≤ b → ∀ x, 2 ≤ x → x < b → g x = 1 := by
    intro hb4
    have hgb1_eq1 : g (b - 1) = 1 := by
      have hne2 := hlt_b_ne2 (b - 1) (by omega) (by omega)
      rcases boxes_cases (g (b - 1)) with h | h | h
      · have h1 := hsum_trick 1 b (by omega) (by omega) hb_icc.1 hb_icc.2 0 2 1
          (by decide) (by decide) (by decide) hg1 hgb
        have h2 := hsum_trick 2 (b - 1) (by omega) (by omega) (by omega) (by omega) 1 0 2
          (by decide) (by decide) (by decide) hg2 h
        have heq : 1 + b = 2 + (b - 1) := by omega
        rw [heq, h2] at h1
        exact absurd h1 (by decide)
      · exact h
      · exact absurd h hne2
    by_contra hnot
    push_neg at hnot
    let zerosMid : Finset ℕ := (Finset.Icc 2 (b - 1)).filter fun x => g x = 0
    have hzm_ne : zerosMid.Nonempty := by
      rcases hnot with ⟨x, hx2, hxb, hgx_ne1⟩
      have hne2 := hlt_b_ne2 x (by omega) hxb
      have hgx0 : g x = 0 := by
        rcases boxes_cases (g x) with h | h | h
        · exact h
        · exact absurd h hgx_ne1
        · exact absurd h hne2
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx2, by omega⟩, hgx0⟩⟩
    let x := zerosMid.max' hzm_ne
    have hx_mem : x ∈ zerosMid := Finset.max'_mem zerosMid hzm_ne
    have hx_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hx_mem).1
    have hgx0 : g x = 0 := (Finset.mem_filter.mp hx_mem).2
    have hx_lt : x < b - 1 := by
      by_contra hge
      have hxeq : x = b - 1 := by omega
      rw [hxeq, hgb1_eq1] at hgx0
      exact absurd hgx0 (by decide)
    have hgx1_eq1 : g (x + 1) = 1 := by
      have hne2 := hlt_b_ne2 (x + 1) (by omega) (by omega)
      have hne0 : g (x + 1) ≠ 0 := by
        intro h0
        have hmem : x + 1 ∈ zerosMid := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h0⟩
        have := Finset.le_max' zerosMid (x + 1) hmem
        omega
      rcases boxes_cases (g (x + 1)) with h | h | h
      · exact absurd h hne0
      · exact h
      · exact absurd h hne2
    let y := b + 1 - x
    have hgy0 : g y = 0 := by
      have hne2 := hlt_b_ne2 y (by omega) (by omega)
      rcases boxes_cases (g y) with h | h | h
      · exact h
      · have h1 := hsum_trick 1 b (by omega) (by omega) hb_icc.1 hb_icc.2 0 2 1
          (by decide) (by decide) (by decide) hg1 hgb
        have h2 := hsum_trick x y (by omega) (by omega) (by omega) (by omega) 0 1 2
          (by decide) (by decide) (by decide) hgx0 h
        have heq : 1 + b = x + y := by dsimp only [y]; omega
        rw [heq, h2] at h1
        exact absurd h1 (by decide)
      · exact absurd h hne2
    have h1 := hsum_trick 2 b (by omega) (by omega) hb_icc.1 hb_icc.2 1 2 0
      (by decide) (by decide) (by decide) hg2 hgb
    have h2 := hsum_trick (x + 1) y (by omega) (by omega) (by omega) (by omega) 1 0 2
      (by decide) (by decide) (by decide) hgx1_eq1 hgy0
    have heq : 2 + b = (x + 1) + y := by dsimp only [y]; omega
    rw [heq, h2] at h1
    exact absurd h1 (by decide)
  by_cases hb100 : b = 100
  · right
    funext c
    have hc := Finset.mem_Icc.mp c.2
    rw [← hg_eq c]
    dsimp only [endAlloc]
    by_cases hc1 : c.1 = 1
    · rw [if_pos hc1, hc1, hg1]
    · rw [if_neg hc1]
      by_cases hc100 : c.1 = 100
      · rw [if_pos hc100, hc100, ← hb100, hgb]
      · rw [if_neg hc100]
        exact hmid_all_one (by omega) c.1 (by omega) (by omega)
  · have hb_le99 : b ≤ 99 := by omega
    have hb_eq3 : b = 3 := by
      by_contra hne3
      have hb4 : 4 ≤ b := by omega
      have hg3 : g 3 = 1 := hmid_all_one hb4 3 (by omega) (by omega)
      rcases boxes_cases (g (b + 1)) with h | h | h
      · have h1 := hsum_trick 3 b (by omega) (by omega) hb_icc.1 hb_icc.2 1 2 0
          (by decide) (by decide) (by decide) hg3 hgb
        have h2 := hsum_trick 2 (b + 1) (by omega) (by omega) (by omega) (by omega) 1 0 2
          (by decide) (by decide) (by decide) hg2 h
        have heq : 3 + b = 2 + (b + 1) := by omega
        rw [heq, h2] at h1
        exact absurd h1 (by decide)
      · have h1 := hsum_trick 2 b (by omega) (by omega) hb_icc.1 hb_icc.2 1 2 0
          (by decide) (by decide) (by decide) hg2 hgb
        have h2 := hsum_trick 1 (b + 1) (by omega) (by omega) (by omega) (by omega) 0 1 2
          (by decide) (by decide) (by decide) hg1 h
        have heq : 2 + b = 1 + (b + 1) := by omega
        rw [heq, h2] at h1
        exact absurd h1 (by decide)
      · have h1 := hsum_trick 2 b (by omega) (by omega) hb_icc.1 hb_icc.2 1 2 0
          (by decide) (by decide) (by decide) hg2 hgb
        have h2 := hsum_trick 1 (b + 1) (by omega) (by omega) (by omega) (by omega) 0 2 1
          (by decide) (by decide) (by decide) hg1 h
        have heq : 2 + b = 1 + (b + 1) := by omega
        rw [heq, h2] at h1
        exact absurd h1 (by decide)
    have hg3 : g 3 = 2 := (congrArg g hb_eq3).symm.trans hgb
    have hg_mod : ∀ k, 1 ≤ k → k ≤ 100 → g k = ⟨(k - 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk1 hk100
        by_cases hk3 : k ≤ 3
        · interval_cases k
          · exact hg1
          · exact hg2
          · exact hg3
        · have hk4 : 4 ≤ k := by omega
          have hm := Nat.mod_lt (k - 1) (by decide : 0 < 3)
          have hprev : g (k - 1) = ⟨(k - 2) % 3, Nat.mod_lt _ (by decide)⟩ := ih (k - 1) (by omega) (by omega) (by omega)
          have hmod_cases : (k - 1) % 3 = 0 ∨ (k - 1) % 3 = 1 ∨ (k - 1) % 3 = 2 := by omega
          rcases hmod_cases with hmod | hmod | hmod
          · have hp2 : g (k - 1) = 2 := by
              rw [hprev]; apply Fin.ext; dsimp only; omega
            have h1 := hsum_trick 2 (k - 1) (by omega) (by omega) (by omega) (by omega) 1 2 0
              (by decide) (by decide) (by decide) hg2 hp2
            rcases boxes_cases (g k) with hk | hk | hk
            · apply Fin.ext; rw [hk]; dsimp only; omega
            · have h2 := hsum_trick 1 k (by omega) (by omega) hk1 hk100 0 1 2
                (by decide) (by decide) (by decide) hg1 hk
              have heq : 2 + (k - 1) = 1 + k := by omega
              rw [heq, h2] at h1; exact absurd h1 (by decide)
            · have h2 := hsum_trick 1 k (by omega) (by omega) hk1 hk100 0 2 1
                (by decide) (by decide) (by decide) hg1 hk
              have heq : 2 + (k - 1) = 1 + k := by omega
              rw [heq, h2] at h1; exact absurd h1 (by decide)
          · have hp0 : g (k - 1) = 0 := by
              rw [hprev]; apply Fin.ext; dsimp only; omega
            have h1 := hsum_trick 3 (k - 1) (by omega) (by omega) (by omega) (by omega) 2 0 1
              (by decide) (by decide) (by decide) hg3 hp0
            rcases boxes_cases (g k) with hk | hk | hk
            · have h2 := hsum_trick 2 k (by omega) (by omega) hk1 hk100 1 0 2
                (by decide) (by decide) (by decide) hg2 hk
              have heq : 3 + (k - 1) = 2 + k := by omega
              rw [heq, h2] at h1; exact absurd h1 (by decide)
            · apply Fin.ext; rw [hk]; dsimp only; omega
            · have h2 := hsum_trick 2 k (by omega) (by omega) hk1 hk100 1 2 0
                (by decide) (by decide) (by decide) hg2 hk
              have heq : 3 + (k - 1) = 2 + k := by omega
              rw [heq, h2] at h1; exact absurd h1 (by decide)
          · have hk6 : 6 ≤ k := by omega
            have hg4 : g 4 = 0 := by
              have h4 := ih 4 (by omega) (by omega) (by omega)
              exact h4
            have hp1 : g (k - 1) = 1 := by
              rw [hprev]; apply Fin.ext; dsimp only; omega
            have h1 := hsum_trick 4 (k - 1) (by omega) (by omega) (by omega) (by omega) 0 1 2
              (by decide) (by decide) (by decide) hg4 hp1
            rcases boxes_cases (g k) with hk | hk | hk
            · have h2 := hsum_trick 3 k (by omega) (by omega) hk1 hk100 2 0 1
                (by decide) (by decide) (by decide) hg3 hk
              have heq : 4 + (k - 1) = 3 + k := by omega
              rw [heq, h2] at h1; exact absurd h1 (by decide)
            · have h2 := hsum_trick 3 k (by omega) (by omega) hk1 hk100 2 1 0
                (by decide) (by decide) (by decide) hg3 hk
              have heq : 4 + (k - 1) = 3 + k := by omega
              rw [heq, h2] at h1; exact absurd h1 (by decide)
            · apply Fin.ext; rw [hk]; dsimp only; omega
    left
    funext c
    have hc := Finset.mem_Icc.mp c.2
    rw [← hg_eq c]
    exact hg_mod c.1 hc.1 hc.2

private lemma exists_perm_of_distinct (x y : Boxes) (hxy : x ≠ y) :
    ∃ π : Equiv.Perm Boxes, π x = 0 ∧ π y = 1 := by
  fin_cases x <;> fin_cases y
  · exact absurd rfl hxy
  · exact ⟨Equiv.refl _, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
  · exact absurd rfl hxy
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), by decide, by decide⟩
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
  · exact absurd rfl hxy

theorem imo_2000_p4 (good_allocations : Finset (Cards → Boxes))
    (h : ∀ f, f ∈ good_allocations ↔ Function.Surjective f ∧ ∃ (t : Trick), trick_works f t) :
    good_allocations.card = ((12) : ℕ ) := by
  classical
  let S_mod : Finset (Cards → Boxes) :=
    (Finset.univ : Finset (Equiv.Perm Boxes)).image
      (fun (π : Equiv.Perm Boxes) => (π : Boxes → Boxes) ∘ modAlloc)
  let S_end : Finset (Cards → Boxes) :=
    (Finset.univ : Finset (Equiv.Perm Boxes)).image
      (fun (π : Equiv.Perm Boxes) => (π : Boxes → Boxes) ∘ endAlloc)
  have heq_set : good_allocations = S_mod ∪ S_end := by
    ext f
    rw [h f, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨hsurj, t, ht⟩
      let x₀ : Boxes := f (cardOf 1 (by omega) (by omega))
      let diff : Finset ℕ := (Finset.Icc 1 100).filter fun k =>
        ∃ h1 : 1 ≤ k, ∃ h2 : k ≤ 100, f (cardOf k h1 h2) ≠ x₀
      have hdiff_ne : diff.Nonempty := by
        have hx1 : ∃ y : Boxes, y ≠ x₀ := by
          by_cases hx : x₀ = 0
          · exact ⟨1, by rw [hx]; decide⟩
          · exact ⟨0, Ne.symm hx⟩
        obtain ⟨y, hy⟩ := hx1
        obtain ⟨c, hc⟩ := hsurj y
        have hci := Finset.mem_Icc.mp c.2
        refine ⟨c.1, Finset.mem_filter.mpr ⟨c.2, hci.1, hci.2, ?_⟩⟩
        have hceq : cardOf c.1 hci.1 hci.2 = c := Subtype.ext rfl
        rw [hceq, hc]
        exact hy
      let a := diff.min' hdiff_ne
      have ha_mem : a ∈ diff := Finset.min'_mem diff hdiff_ne
      obtain ⟨ha1, ha2, hfa_ne⟩ := (Finset.mem_filter.mp ha_mem).2
      let y₀ : Boxes := f (cardOf a ha1 ha2)
      obtain ⟨π, hπx, hπy⟩ := exists_perm_of_distinct x₀ y₀ hfa_ne.symm
      have hsurj' : Function.Surjective (π ∘ f) := π.surjective.comp hsurj
      have ht' : trick_works (π ∘ f) (π ∘ t) := trick_works_comp ht π
      have h1' : (π ∘ f) (cardOf 1 (by omega) (by omega)) = 0 := hπx
      have hfirst1' : ∀ k (h1 : 1 ≤ k) (h2 : k ≤ 100),
          (∀ j (hj1 : 1 ≤ j) (hj2 : j < k), (π ∘ f) (cardOf j hj1 (by omega)) = 0) →
          (π ∘ f) (cardOf k h1 h2) ≠ 0 → (π ∘ f) (cardOf k h1 h2) = 1 := by
        intro k hk1 hk2 hlt hne
        have hka : k = a := by
          have hle1 : a ≤ k := by
            have hk_mem : k ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩,
              hk1, hk2, fun heq => hne (by dsimp only [Function.comp]; rw [heq, hπx])⟩
            exact Finset.min'_le diff k hk_mem
          have hle2 : k ≤ a := by
            by_contra hlt_ak
            have h0 := hlt a ha1 (by omega)
            dsimp only [Function.comp] at h0
            have : y₀ = x₀ := π.injective (h0.trans hπx.symm)
            exact hfa_ne this
          omega
        subst hka
        exact hπy
      rcases classify_normalized (π ∘ f) hsurj' (π ∘ t) ht' h1' hfirst1' with hmod | hend
      · left
        refine ⟨π.symm, Finset.mem_univ _, ?_⟩
        funext c
        have := congr_arg π.symm (congrFun hmod c)
        simpa [Function.comp] using this.symm
      · right
        refine ⟨π.symm, Finset.mem_univ _, ?_⟩
        funext c
        have := congr_arg π.symm (congrFun hend c)
        simpa [Function.comp] using this.symm
    · rintro (⟨π, _, rfl⟩ | ⟨π, _, rfl⟩)
      · obtain ⟨hs, t, ht⟩ := modAlloc_good
        exact ⟨π.surjective.comp hs, π ∘ t, trick_works_comp ht π⟩
      · obtain ⟨hs, t, ht⟩ := endAlloc_good
        exact ⟨π.surjective.comp hs, π ∘ t, trick_works_comp ht π⟩
  have hdisj : Disjoint S_mod S_end := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    rcases Finset.mem_image.mp h1 with ⟨π₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨π₂, _, heq⟩
    have hc2 := congrFun heq (cardOf 2 (by omega) (by omega))
    have hc3 := congrFun heq (cardOf 3 (by omega) (by omega))
    dsimp only [Function.comp, modAlloc, endAlloc, cardOf] at hc2 hc3
    have h23 : π₁ 1 = π₁ 2 := by
      have h2' : π₂ 1 = π₁ 1 := by simpa using hc2
      have h3' : π₂ 1 = π₁ 2 := by simpa using hc3
      exact h2'.symm.trans h3'
    exact absurd (π₁.injective h23) (by decide)
  have hcard_mod : S_mod.card = 6 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    · intro π₁ π₂ heq
      apply Equiv.ext
      intro b
      obtain ⟨c, hc⟩ := modAlloc_good.1 b
      have := congrFun heq c
      dsimp only [Function.comp] at this
      rwa [hc] at this
  have hcard_end : S_end.card = 6 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    · intro π₁ π₂ heq
      apply Equiv.ext
      intro b
      obtain ⟨c, hc⟩ := endAlloc_good.1 b
      have := congrFun heq c
      dsimp only [Function.comp] at this
      rwa [hc] at this
  rw [heq_set, Finset.card_union_of_disjoint hdisj, hcard_mod, hcard_end]
