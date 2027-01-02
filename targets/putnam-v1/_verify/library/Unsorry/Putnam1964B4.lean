import Mathlib

open Classical
open scoped InnerProductSpace
abbrev putnam_1964_b4_solution : ℕ → ℕ := fun n => n^2 - n + 2

private def SignSet {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (L : Fin m → E →ₗ[ℝ] ℝ) : Set (Fin m → SignType) :=
  {s | (∀ i, s i ≠ 0) ∧ ∃ x : E, ∀ i, signHom (L i x) = s i}

private lemma signHom_apply (r : ℝ) : signHom r = SignType.sign r := rfl

private lemma signHom_eq_of_near {a b : ℝ} (ha : a ≠ 0) (hab : |b| < |a|) :
    signHom (a + b) = signHom a := by
  rcases lt_or_gt_of_ne ha with h | h
  · have hneg : a + b < 0 := by
      rw [abs_of_neg h] at hab
      linarith [(abs_lt.mp hab).2]
    rw [signHom_apply, signHom_apply, sign_neg hneg, sign_neg h]
  · have hpos : 0 < a + b := by
      rw [abs_of_pos h] at hab
      linarith [(abs_lt.mp hab).1]
    rw [signHom_apply, signHom_apply, sign_pos hpos, sign_pos h]

private lemma signHom_pos_comb {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (huv : signHom u = signHom v) (hu : signHom u ≠ 0) :
    signHom (a * u + b * v) = signHom u := by
  simp only [signHom_apply] at hu huv ⊢
  rcases lt_trichotomy u 0 with hu' | rfl | hu'
  · rw [sign_neg hu'] at huv ⊢
    have hv' : v < 0 := by
      rcases lt_trichotomy v 0 with h | rfl | h
      · exact h
      · simp at huv
      · rw [sign_pos h] at huv; cases huv
    have hcomb : a * u + b * v < 0 := by nlinarith
    exact sign_neg hcomb
  · simp at hu
  · rw [sign_pos hu'] at huv ⊢
    have hv' : 0 < v := by
      rcases lt_trichotomy v 0 with h | rfl | h
      · rw [sign_neg h] at huv; cases huv
      · simp at huv
      · exact h
    have hcomb : 0 < a * u + b * v := by nlinarith
    exact sign_pos hcomb

private lemma exists_small_eps {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (L : Fin m → E →ₗ[ℝ] ℝ) (x w : E) (hx : ∀ i, L i x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, |ε * L i w| < |L i x| := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
    let ratios : Fin m → ℝ := fun i => |L i x| / (|L i w| + 1)
    have hpos : ∀ i, 0 < ratios i := fun i =>
      div_pos (abs_pos.mpr (hx i)) (by linarith [abs_nonneg (L i w)])
    let r := (Finset.univ.image ratios).min' (hne.image ratios)
    have hr_pos : 0 < r := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image ratios))
      change 0 < (Finset.univ.image ratios).min' (hne.image ratios)
      rw [← hi]
      exact hpos i
    refine ⟨r, hr_pos, fun i => ?_⟩
    have hr_le : r ≤ ratios i :=
      Finset.min'_le _ (ratios i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    rw [abs_mul, abs_of_pos hr_pos]
    have hden : 0 < |L i w| + 1 := by linarith [abs_nonneg (L i w)]
    have h1 : r * (|L i w| + 1) ≤ |L i x| := (le_div_iff₀ hden).mp hr_le
    nlinarith

private lemma signSet_card_succ {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (L : Fin (m + 1) → E →ₗ[ℝ] ℝ) (hlast : L (Fin.last m) ≠ 0) :
    (SignSet L).ncard =
      (SignSet (fun i : Fin m => L i.castSucc)).ncard +
      (SignSet (fun i : Fin m => (L i.castSucc).comp (LinearMap.ker (L (Fin.last m))).subtype)).ncard := by
  let L_init : Fin m → E →ₗ[ℝ] ℝ := fun i => L i.castSucc
  let f : E →ₗ[ℝ] ℝ := L (Fin.last m)
  let L_ker : Fin m → (LinearMap.ker f) →ₗ[ℝ] ℝ := fun i => (L i.castSucc).comp (LinearMap.ker f).subtype
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : E, f w₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hlast (LinearMap.ext h)
  obtain ⟨w, hw⟩ : ∃ w : E, 0 < f w := by
    rcases lt_or_gt_of_ne hw₀ with h | h
    · exact ⟨-w₀, by rw [map_neg]; linarith⟩
    · exact ⟨w₀, h⟩
  have hsub_ker : SignSet L_ker ⊆ SignSet L_init := by
    rintro s ⟨hs0, x, hx⟩
    exact ⟨hs0, x.val, hx⟩
  have hsnoc_pos_or_neg : ∀ s' ∈ SignSet L_init,
      Fin.snoc s' (1 : SignType) ∈ SignSet L ∨ Fin.snoc s' (-1 : SignType) ∈ SignSet L := by
    rintro s' ⟨hs0, x, hx⟩
    rcases lt_trichotomy (f x) 0 with hfx | hfx | hfx
    · right
      refine ⟨?_, x, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simpa using hs0 j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          change signHom (f x) = -1
          rw [signHom_apply, sign_neg hfx]
        · intro j; simpa [L_init] using hx j
    · left
      have hxne : ∀ i : Fin m, L_init i x ≠ 0 := by
        intro i h0
        have := hx i
        rw [h0, map_zero] at this
        exact hs0 i this.symm
      obtain ⟨ε, hε, hε_lt⟩ := exists_small_eps L_init x w hxne
      refine ⟨?_, x + ε • w, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simpa using hs0 j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          change signHom (f (x + ε • w)) = 1
          rw [map_add, map_smul, smul_eq_mul, hfx, zero_add, signHom_apply,
            sign_pos (mul_pos hε hw)]
        · intro j
          simp only [Fin.snoc_castSucc]
          change signHom (L_init j (x + ε • w)) = s' j
          rw [map_add, map_smul, smul_eq_mul, signHom_eq_of_near (hxne j) (hε_lt j)]
          exact hx j
    · left
      refine ⟨?_, x, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simpa using hs0 j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          change signHom (f x) = 1
          rw [signHom_apply, sign_pos hfx]
        · intro j; simpa [L_init] using hx j
  have hboth_iff : ∀ s' ∈ SignSet L_init,
      (Fin.snoc s' (1 : SignType) ∈ SignSet L ∧ Fin.snoc s' (-1 : SignType) ∈ SignSet L) ↔
        s' ∈ SignSet L_ker := by
    intro s' hs'
    constructor
    · rintro ⟨⟨_, x₁, hx₁⟩, ⟨_, x₂, hx₂⟩⟩
      have hfx₁ : 0 < f x₁ := by
        have h := hx₁ (Fin.last m)
        simp only [Fin.snoc_last] at h
        change signHom (f x₁) = 1 at h
        rw [signHom_apply] at h
        rcases lt_trichotomy (f x₁) 0 with h' | h' | h'
        · rw [sign_neg h'] at h; cases h
        · rw [h', sign_zero] at h; cases h
        · exact h'
      have hfx₂ : f x₂ < 0 := by
        have h := hx₂ (Fin.last m)
        simp only [Fin.snoc_last] at h
        change signHom (f x₂) = -1 at h
        rw [signHom_apply] at h
        rcases lt_trichotomy (f x₂) 0 with h' | h' | h'
        · exact h'
        · rw [h', sign_zero] at h; cases h
        · rw [sign_pos h'] at h; cases h
      let x : E := (-f x₂) • x₁ + (f x₁) • x₂
      have hxker : x ∈ LinearMap.ker f := by
        rw [LinearMap.mem_ker]
        simp only [x, map_add, map_smul, smul_eq_mul]
        ring
      refine ⟨hs'.1, ⟨x, hxker⟩, ?_⟩
      intro i
      change signHom (L i.castSucc x) = s' i
      simp only [x, map_add, map_smul, smul_eq_mul]
      have hi1 : signHom (L i.castSucc x₁) = s' i := by simpa using hx₁ i.castSucc
      have hi2 : signHom (L i.castSucc x₂) = s' i := by simpa using hx₂ i.castSucc
      rw [signHom_pos_comb (neg_pos.mpr hfx₂) hfx₁ (hi1.trans hi2.symm) (by rw [hi1]; exact hs'.1 i)]
      exact hi1
    · rintro ⟨hs0, ⟨x, hxker⟩, hx⟩
      have hfx : f x = 0 := LinearMap.mem_ker.mp hxker
      have hxne : ∀ i : Fin m, L_init i x ≠ 0 := by
        intro i h0
        have := hx i
        change signHom (L_init i x) = s' i at this
        rw [h0, map_zero] at this
        exact hs0 i this.symm
      obtain ⟨ε, hε, hε_lt⟩ := exists_small_eps L_init x w hxne
      constructor
      · refine ⟨?_, x + ε • w, ?_⟩
        · intro i
          refine Fin.lastCases (by simp) (fun j => by simpa using hs0 j) i
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last]
            change signHom (f (x + ε • w)) = 1
            rw [map_add, map_smul, smul_eq_mul, hfx, zero_add, signHom_apply,
              sign_pos (mul_pos hε hw)]
          · intro j
            simp only [Fin.snoc_castSucc]
            change signHom (L_init j (x + ε • w)) = s' j
            rw [map_add, map_smul, smul_eq_mul, signHom_eq_of_near (hxne j) (hε_lt j)]
            exact hx j
      · refine ⟨?_, x - ε • w, ?_⟩
        · intro i
          refine Fin.lastCases (by simp) (fun j => by simpa using hs0 j) i
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last]
            change signHom (f (x - ε • w)) = -1
            rw [map_sub, map_smul, smul_eq_mul, hfx, zero_sub, signHom_apply,
              sign_neg (neg_lt_zero.mpr (mul_pos hε hw))]
          · intro j
            simp only [Fin.snoc_castSucc]
            change signHom (L_init j (x - ε • w)) = s' j
            rw [sub_eq_add_neg, map_add, map_neg, map_smul, smul_eq_mul,
              signHom_eq_of_near (hxne j) (by rw [abs_neg]; exact hε_lt j)]
            exact hx j
  -- Convert ncard to Finset.card via Set.toFinset
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  let SL := (SignSet L).toFinset
  let SI := (SignSet L_init).toFinset
  let SK := (SignSet L_ker).toFinset
  have hmaps : ∀ s ∈ SL, Fin.init s ∈ SI := by
    intro s hs
    rw [Set.mem_toFinset] at hs ⊢
    obtain ⟨hs0, x, hx⟩ := hs
    exact ⟨fun i => hs0 i.castSucc, x, fun i => hx i.castSucc⟩
  have hfiber_sum := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hfiber_sum]
  have hfiber_eq : ∀ s' ∈ SI,
      (SL.filter (fun s => Fin.init s = s')).card = if s' ∈ SK then 2 else 1 := by
    intro s' hs'
    have hs'_mem : s' ∈ SignSet L_init := Set.mem_toFinset.mp hs'
    have hsnoc_ne : Fin.snoc (α := fun _ => SignType) s' (1 : SignType) ≠
        Fin.snoc (α := fun _ => SignType) s' (-1 : SignType) := by
      intro heq
      have h := congr_fun heq (Fin.last m)
      simp at h
    have hsub_pair : SL.filter (fun s => Fin.init s = s') ⊆
        {Fin.snoc s' (1 : SignType), Fin.snoc s' (-1 : SignType)} := by
      intro s hs
      have hsL : s ∈ SignSet L := Set.mem_toFinset.mp (Finset.mem_filter.mp hs).1
      have hinit : Fin.init s = s' := (Finset.mem_filter.mp hs).2
      have hlast_ne : s (Fin.last m) ≠ 0 := hsL.1 (Fin.last m)
      have hcases : s (Fin.last m) = 1 ∨ s (Fin.last m) = -1 := by
        cases h : s (Fin.last m)
        · exact absurd h hlast_ne
        · exact Or.inr rfl
        · exact Or.inl rfl
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with h1 | h2
      · left; rw [← hinit, ← h1, Fin.snoc_init_self]
      · right; rw [← hinit, ← h2, Fin.snoc_init_self]
    by_cases hker : s' ∈ SK
    · rw [if_pos hker]
      have hboth := (hboth_iff s' hs'_mem).mpr (Set.mem_toFinset.mp hker)
      have heq_set : SL.filter (fun s => Fin.init s = s') =
          {Fin.snoc s' (1 : SignType), Fin.snoc s' (-1 : SignType)} := by
        apply Finset.Subset.antisymm hsub_pair
        intro s hs
        rw [Finset.mem_insert, Finset.mem_singleton] at hs
        rw [Finset.mem_filter, Set.mem_toFinset]
        rcases hs with rfl | rfl
        · exact ⟨hboth.1, by simp⟩
        · exact ⟨hboth.2, by simp⟩
      rw [heq_set, Finset.card_pair hsnoc_ne]
    · rw [if_neg hker]
      have hnotboth : ¬(Fin.snoc s' (1 : SignType) ∈ SignSet L ∧ Fin.snoc s' (-1 : SignType) ∈ SignSet L) :=
        fun h => hker (Set.mem_toFinset.mpr ((hboth_iff s' hs'_mem).mp h))
      rcases hsnoc_pos_or_neg s' hs'_mem with hpos | hneg
      · have hnotneg : Fin.snoc s' (-1 : SignType) ∉ SignSet L := fun h => hnotboth ⟨hpos, h⟩
        have heq_set : SL.filter (fun s => Fin.init s = s') = {Fin.snoc s' (1 : SignType)} := by
          ext s
          simp only [SL, Finset.mem_filter, Finset.mem_singleton, Set.mem_toFinset]
          constructor
          · intro hs
            have hmem := hsub_pair (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hs.1, hs.2⟩)
            rw [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · rfl
            · exact absurd hs.1 hnotneg
          · rintro rfl
            exact ⟨hpos, by simp⟩
        rw [heq_set, Finset.card_singleton]
      · have hnotpos : Fin.snoc s' (1 : SignType) ∉ SignSet L := fun h => hnotboth ⟨h, hneg⟩
        have heq_set : SL.filter (fun s => Fin.init s = s') = {Fin.snoc s' (-1 : SignType)} := by
          ext s
          simp only [SL, Finset.mem_filter, Finset.mem_singleton, Set.mem_toFinset]
          constructor
          · intro hs
            have hmem := hsub_pair (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hs.1, hs.2⟩)
            rw [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact absurd hs.1 hnotpos
            · rfl
          · rintro rfl
            exact ⟨hneg, by simp⟩
        rw [heq_set, Finset.card_singleton]
  rw [Finset.sum_congr rfl hfiber_eq]
  have hSK_sub : SK ⊆ SI := fun s hs => Set.mem_toFinset.mpr (hsub_ker (Set.mem_toFinset.mp hs))
  have hsum : ∑ s' ∈ SI, (if s' ∈ SK then (2 : ℕ) else 1) =
      ∑ s' ∈ SI, (1 + if s' ∈ SK then (1 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro s' _
    split_ifs <;> rfl
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSK_sub]

private lemma signSet_card_one_func {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Fin 1 → E →ₗ[ℝ] ℝ) (h0 : L 0 ≠ 0) : (SignSet L).ncard = 2 := by
  obtain ⟨w, hw⟩ : ∃ w : E, 0 < L 0 w := by
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : E, L 0 w₀ ≠ 0 := by
      by_contra h; push_neg at h; exact h0 (LinearMap.ext h)
    rcases lt_or_gt_of_ne hw₀ with h | h
    · exact ⟨-w₀, by rw [map_neg]; linarith⟩
    · exact ⟨w₀, h⟩
  let s1 : Fin 1 → SignType := fun _ => 1
  let s2 : Fin 1 → SignType := fun _ => -1
  have hne : s1 ≠ s2 := by
    intro h
    have := congr_fun h 0
    simp [s1, s2] at this
  have heq : SignSet L = {s1, s2} := by
    ext s
    simp only [SignSet, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs0, _⟩
      have hcases : s 0 = 1 ∨ s 0 = -1 := by
        cases h : s 0
        · exact absurd h (hs0 0)
        · exact Or.inr rfl
        · exact Or.inl rfl
      rcases hcases with h1 | h2
      · left; ext i; fin_cases i; exact h1
      · right; ext i; fin_cases i; exact h2
    · rintro (rfl | rfl)
      · refine ⟨fun _ => by simp [s1], w, fun i => ?_⟩
        fin_cases i
        change signHom (L 0 w) = 1
        rw [signHom_apply, sign_pos hw]
      · refine ⟨fun _ => by simp [s2], -w, fun i => ?_⟩
        fin_cases i
        change signHom (L 0 (-w)) = -1
        rw [map_neg, signHom_apply, sign_neg (neg_lt_zero.mpr hw)]
  rw [heq, Set.ncard_pair hne]

private lemma signSet_card_dim1 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hdim : Module.finrank ℝ E = 1) {m : ℕ} (hm : 0 < m)
    (L : Fin m → E →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0) : (SignSet L).ncard = 2 := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u, hu⟩ : ∃ u : E, u ≠ 0 := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (hdim ▸ Nat.zero_lt_one)
    exact exists_ne 0
  have hspan : ∀ x : E, ∃ t : ℝ, x = t • u := by
    have htop : Submodule.span ℝ {u} = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hu, hdim]
    intro x
    have hx : x ∈ Submodule.span ℝ {u} := htop ▸ Submodule.mem_top
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨t, ht.symm⟩
  have hLu : ∀ i, L i u ≠ 0 := by
    intro i h0
    apply hL i
    ext x
    obtain ⟨t, rfl⟩ := hspan x
    simp [h0]
  let s1 : Fin m → SignType := fun i => signHom (L i u)
  let s2 : Fin m → SignType := fun i => -signHom (L i u)
  have hne : s1 ≠ s2 := by
    intro h
    have h0 := congr_fun h ⟨0, hm⟩
    have hnz : signHom (L ⟨0, hm⟩ u) ≠ 0 := by
      rw [signHom_apply]
      rcases lt_or_gt_of_ne (hLu ⟨0, hm⟩) with h' | h'
      · rw [sign_neg h']; decide
      · rw [sign_pos h']; decide
    dsimp [s1, s2] at h0
    cases hval : signHom (L ⟨0, hm⟩ u) <;> simp [hval] at h0 hnz
  have heq : SignSet L = {s1, s2} := by
    ext s
    simp only [SignSet, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs0, x, hx⟩
      obtain ⟨t, rfl⟩ := hspan x
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · right
        ext i
        rw [← hx i, map_smul, smul_eq_mul, map_mul, signHom_apply, sign_neg ht]
        simp [s2]
      · exfalso
        have h0 := hx ⟨0, hm⟩
        simp only [zero_smul, map_zero] at h0
        exact hs0 ⟨0, hm⟩ h0.symm
      · left
        ext i
        rw [← hx i, map_smul, smul_eq_mul, map_mul, signHom_apply, sign_pos ht]
        simp [s1]
    · rintro (rfl | rfl)
      · refine ⟨fun i => ?_, u, fun _ => rfl⟩
        dsimp [s1]
        rw [signHom_apply]
        rcases lt_or_gt_of_ne (hLu i) with h' | h'
        · rw [sign_neg h']; decide
        · rw [sign_pos h']; decide
      · refine ⟨fun i => ?_, -u, fun i => ?_⟩
        · dsimp [s2]
          rw [signHom_apply]
          rcases lt_or_gt_of_ne (hLu i) with h' | h'
          · rw [sign_neg h']; decide
          · rw [sign_pos h']; decide
        · rw [map_neg, signHom_apply, Left.sign_neg]
          rfl
  rw [heq, Set.ncard_pair hne]

private lemma finrank_ker_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) + 1 = Module.finrank ℝ E := by
  have hsurj : LinearMap.range f = ⊤ := by
    obtain ⟨w, hw⟩ : ∃ w : E, f w ≠ 0 := by
      by_contra h; push_neg at h; exact hf (LinearMap.ext h)
    rw [Submodule.eq_top_iff']
    intro r
    exact ⟨(r / f w) • w, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, finrank_top, Module.finrank_self] at hrk
  omega

private lemma signSet_card_dim2 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hdim : Module.finrank ℝ E = 2) :
    ∀ (m : ℕ), 0 < m → ∀ (L : Fin m → E →ₗ[ℝ] ℝ),
      (∀ i, L i ≠ 0) →
      (∀ i j, i ≠ j → ∀ x : E, L i x = 0 → L j x = 0 → x = 0) →
      (SignSet L).ncard = 2 * m := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro L hL _
    simpa using signSet_card_one_func L (hL 0)
  | succ m hm ih =>
    intro L hL h2
    rw [signSet_card_succ L (hL (Fin.last m))]
    have hinit : (SignSet (fun i : Fin m => L i.castSucc)).ncard = 2 * m :=
      ih _ (fun i => hL i.castSucc) (fun i j hij => h2 i.castSucc j.castSucc (by simpa using hij))
    have hker_dim : Module.finrank ℝ (LinearMap.ker (L (Fin.last m))) = 1 := by
      have := finrank_ker_of_ne_zero (L (Fin.last m)) (hL (Fin.last m))
      omega
    have hker_nz : ∀ i : Fin m, (L i.castSucc).comp (LinearMap.ker (L (Fin.last m))).subtype ≠ 0 := by
      intro i hzero
      have hnt : Nontrivial (LinearMap.ker (L (Fin.last m))) :=
        Module.nontrivial_of_finrank_pos (hker_dim ▸ Nat.zero_lt_one)
      obtain ⟨x, hx⟩ := exists_ne (0 : LinearMap.ker (L (Fin.last m)))
      have hx1 : L i.castSucc x.val = 0 := by
        have := LinearMap.congr_fun hzero x
        simpa using this
      have hx2 : L (Fin.last m) x.val = 0 := LinearMap.mem_ker.mp x.property
      have hne : i.castSucc ≠ Fin.last m := Fin.castSucc_lt_last i |>.ne
      have hx0 : x.val = 0 := h2 i.castSucc (Fin.last m) hne x.val hx1 hx2
      exact hx (Subtype.ext hx0)
    have hker_card : (SignSet (fun i : Fin m =>
        (L i.castSucc).comp (LinearMap.ker (L (Fin.last m))).subtype)).ncard = 2 :=
      signSet_card_dim1 hker_dim hm _ hker_nz
    rw [hinit, hker_card]
    ring

private lemma signSet_card_dim3 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hdim : Module.finrank ℝ E = 3) :
    ∀ (n : ℕ), 0 < n → ∀ (L : Fin n → E →ₗ[ℝ] ℝ),
      (∀ i, L i ≠ 0) →
      (∀ i j, i ≠ j → LinearMap.ker (L i) ≠ LinearMap.ker (L j)) →
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x : E, L i x = 0 → L j x = 0 → L k x = 0 → x = 0) →
      (SignSet L).ncard = n ^ 2 - n + 2 := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro L hL _ _
    simpa using signSet_card_one_func L (hL 0)
  | succ n hn ih =>
    intro L hL h2 h3
    rw [signSet_card_succ L (hL (Fin.last n))]
    have hinit : (SignSet (fun i : Fin n => L i.castSucc)).ncard = n ^ 2 - n + 2 :=
      ih _ (fun i => hL i.castSucc)
        (fun i j hij => h2 i.castSucc j.castSucc (by simpa using hij))
        (fun i j k hij hjk hik => h3 i.castSucc j.castSucc k.castSucc
          (by simpa using hij) (by simpa using hjk) (by simpa using hik))
    have hker_dim : Module.finrank ℝ (LinearMap.ker (L (Fin.last n))) = 2 := by
      have := finrank_ker_of_ne_zero (L (Fin.last n)) (hL (Fin.last n))
      omega
    have hker_nz : ∀ i : Fin n, (L i.castSucc).comp (LinearMap.ker (L (Fin.last n))).subtype ≠ 0 := by
      intro i hzero
      have hsub : LinearMap.ker (L (Fin.last n)) ≤ LinearMap.ker (L i.castSucc) := by
        intro x hx
        rw [LinearMap.mem_ker]
        have := LinearMap.congr_fun hzero ⟨x, hx⟩
        simpa using this
      have hdim_i : Module.finrank ℝ (LinearMap.ker (L i.castSucc)) = 2 := by
        have := finrank_ker_of_ne_zero (L i.castSucc) (hL i.castSucc)
        omega
      have heq : LinearMap.ker (L (Fin.last n)) = LinearMap.ker (L i.castSucc) :=
        Submodule.eq_of_le_of_finrank_eq hsub (by omega)
      exact h2 i.castSucc (Fin.last n) (Fin.castSucc_lt_last i).ne heq.symm
    have hker_2 : ∀ i j : Fin n, i ≠ j → ∀ x : LinearMap.ker (L (Fin.last n)),
        ((L i.castSucc).comp (LinearMap.ker (L (Fin.last n))).subtype) x = 0 →
        ((L j.castSucc).comp (LinearMap.ker (L (Fin.last n))).subtype) x = 0 → x = 0 := by
      intro i j hij x hxi hxj
      apply Subtype.ext
      exact h3 i.castSucc j.castSucc (Fin.last n) (by simpa using hij)
        (Fin.castSucc_lt_last j).ne (Fin.castSucc_lt_last i).ne x.val hxi hxj (LinearMap.mem_ker.mp x.property)
    have hker_card : (SignSet (fun i : Fin n =>
        (L i.castSucc).comp (LinearMap.ker (L (Fin.last n))).subtype)).ncard = 2 * n :=
      signSet_card_dim2 hker_dim n hn _ hker_nz hker_2
    rw [hinit, hker_card]
    have h1 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    have h2' : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by norm_num) (n + 1)
    zify [h1, h2']
    ring

theorem putnam_1964_b4 {n : ℕ} (hn : 0 < n)
    (C : Fin n → Set (EuclideanSpace ℝ (Fin 3)))
    (v : Fin n → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ i, C i = Metric.sphere 0 1 ∩ {x : EuclideanSpace ℝ (Fin 3) | ⟪v i, x⟫_ℝ = 0 })
    (hv' : ∀ i, v i ≠ 0)
    (hCinj : Function.Injective C)
    (hT₂ : ∀ᵉ (x ∈ Metric.sphere 0 1) (y ∈ Metric.sphere 0 1),
      (Finset.univ.filter (fun i => {x, y} ⊆ (C i))).card ≤ 2)
    (IsRegion : Set (EuclideanSpace ℝ (Fin 3)) → Prop)
    (IsRegion_def : ∀ R, IsRegion R ↔ R.Nonempty ∧ ∃ sign : Fin n → SignType, (∀ i, sign i ≠ 0) ∧
      R = Metric.sphere 0 1 ∩ {x : EuclideanSpace ℝ (Fin 3) | ∀ i, signHom ⟪v i, x⟫_ℝ = sign i}) :
    {R | IsRegion R}.ncard = putnam_1964_b4_solution n := by
  let L : Fin n → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := fun i => (innerSL ℝ (v i)).toLinearMap
  have hL_apply : ∀ i x, L i x = ⟪v i, x⟫_ℝ := fun _ _ => rfl
  have hL_nz : ∀ i, L i ≠ 0 := by
    intro i h0
    have hvv : ⟪v i, v i⟫_ℝ = 0 := by
      have := LinearMap.congr_fun h0 (v i)
      simpa [hL_apply] using this
    exact hv' i (inner_self_eq_zero.mp hvv)
  have hL_ker_ne : ∀ i j, i ≠ j → LinearMap.ker (L i) ≠ LinearMap.ker (L j) := by
    intro i j hij heq
    apply hij
    apply hCinj
    rw [hv i, hv j]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    have hmem : ⟪v i, x⟫_ℝ = 0 ↔ ⟪v j, x⟫_ℝ = 0 := by
      change x ∈ LinearMap.ker (L i) ↔ x ∈ LinearMap.ker (L j)
      rw [heq]
    rw [hmem]
  have hL_3 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ x : EuclideanSpace ℝ (Fin 3),
      L i x = 0 → L j x = 0 → L k x = 0 → x = 0 := by
    intro i j k hij hjk hik x hxi hxj hxk
    by_contra hx0
    have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : EuclideanSpace ℝ (Fin 3) := (‖x‖⁻¹) • x
    have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (ne_of_gt hx_norm)]
    have hu_mem : ∀ l, L l x = 0 → {u, u} ⊆ C l := by
      intro l hl
      rw [hv l]
      intro y hy
      have hyu : y = u := by simpa using hy
      rw [hyu]
      refine ⟨hu_sph, ?_⟩
      simp only [Set.mem_setOf_eq, u, inner_smul_right]
      rw [show ⟪v l, x⟫_ℝ = 0 from hl, mul_zero]
    let S : Finset (Fin n) := {i, j, k}
    have hS_card : S.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hjk]
      simp [hij, hik]
    have hS_sub : S ⊆ Finset.univ.filter (fun l => {u, u} ⊆ C l) := by
      intro l hl
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ l, ?_⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact hu_mem l hxi
      · exact hu_mem l hxj
      · exact hu_mem l hxk
    have hcard_le : 3 ≤ (Finset.univ.filter (fun l => {u, u} ⊆ C l)).card :=
      calc 3 = S.card := hS_card.symm
        _ ≤ (Finset.univ.filter (fun l => {u, u} ⊆ C l)).card := Finset.card_le_card hS_sub
    have hbd := hT₂ u hu_sph u hu_sph
    omega
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
    simp
  have hcard_sign : (SignSet L).ncard = n ^ 2 - n + 2 :=
    signSet_card_dim3 hdim n hn L hL_nz hL_ker_ne hL_3
  let φ : (Fin n → SignType) → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun s => Metric.sphere 0 1 ∩ {x : EuclideanSpace ℝ (Fin 3) | ∀ i, signHom ⟪v i, x⟫_ℝ = s i}
  have hbij : Set.BijOn φ (SignSet L) {R | IsRegion R} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro s ⟨hs0, x, hx⟩
      rw [Set.mem_setOf_eq, IsRegion_def]
      have hx0 : x ≠ 0 := by
        intro h0
        have h := hx ⟨0, hn⟩
        rw [h0, map_zero, map_zero] at h
        exact hs0 ⟨0, hn⟩ h.symm
      have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : EuclideanSpace ℝ (Fin 3) := (‖x‖⁻¹) • x
      have hu_mem : u ∈ φ s := by
        refine ⟨?_, ?_⟩
        · simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (ne_of_gt hx_norm)]
        · intro i
          simp only [u, inner_smul_right, map_mul]
          have hpos : signHom (‖x‖⁻¹) = 1 := by
            rw [signHom_apply, sign_pos (inv_pos.mpr hx_norm)]
          rw [hpos, one_mul]
          exact hx i
      exact ⟨⟨u, hu_mem⟩, s, hs0, rfl⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      have hne : (φ s₁).Nonempty := by
        have hreg := (IsRegion_def (φ s₁)).mp ?_
        · exact hreg.1
        · obtain ⟨hs0, x, hx⟩ := hs₁
          rw [IsRegion_def]
          have hx0 : x ≠ 0 := by
            intro h0
            have h := hx ⟨0, hn⟩
            rw [h0, map_zero, map_zero] at h
            exact hs0 ⟨0, hn⟩ h.symm
          have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          let u : EuclideanSpace ℝ (Fin 3) := (‖x‖⁻¹) • x
          refine ⟨⟨u, ?_, ?_⟩, s₁, hs0, rfl⟩
          · simp only [Metric.mem_sphere, dist_zero_right, u, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (ne_of_gt hx_norm)]
          · intro i
            simp only [u, inner_smul_right, map_mul]
            rw [signHom_apply, sign_pos (inv_pos.mpr hx_norm), one_mul]
            exact hx i
      obtain ⟨u, hu⟩ := hne
      have hu2 : u ∈ φ s₂ := heq ▸ hu
      ext i
      rw [← hu.2 i, hu2.2 i]
    · intro R hR
      rw [Set.mem_setOf_eq, IsRegion_def] at hR
      obtain ⟨⟨u, hu⟩, s, hs0, hReq⟩ := hR
      rw [hReq] at hu
      exact ⟨s, ⟨hs0, u, hu.2⟩, hReq.symm⟩
  have hfin_sign : (SignSet L).Finite := Set.toFinite _
  rw [← Set.ncard_image_of_injOn hbij.injOn, hbij.image_eq] at hcard_sign
  exact hcard_sign
