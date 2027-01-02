import Mathlib

open EuclideanGeometry Topology Filter Complex
abbrev putnam_1965_a5_solution : ℕ → ℕ := fun n => 2^(n - 1)

open Classical in
private noncomputable def goodPerms (n : ℕ) : Finset (Equiv.Perm ℕ) :=
  {p ∈ permsOfFinset (Finset.Icc 1 n) |
    ∀ m ∈ Finset.Icc 2 n, ∃ k ∈ Finset.Ico 1 m, p m = p k + 1 ∨ p m = p k - 1}

private lemma mem_Icc_of_mem_permsOfFinset {n x : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ permsOfFinset (Finset.Icc 1 n)) (hx : x ∈ Finset.Icc 1 n) :
    p x ∈ Finset.Icc 1 n := by
  by_contra hpx
  have hfix : p (p x) = p x := by
    by_contra hne
    exact hpx ((mem_perms_of_finset_iff.mp hp) hne)
  have hxeq : p x = x := p.injective hfix
  rw [hxeq] at hpx
  exact hpx hx

private lemma symm_mem_Icc_of_mem_permsOfFinset {n x : ℕ} {p : Equiv.Perm ℕ}
    (hp : p ∈ permsOfFinset (Finset.Icc 1 n)) (hx : x ∈ Finset.Icc 1 n) :
    p.symm x ∈ Finset.Icc 1 n := by
  by_contra hpx
  have hfix : p (p.symm x) = p.symm x := by
    by_contra hne
    exact hpx ((mem_perms_of_finset_iff.mp hp) hne)
  rw [p.apply_symm_apply] at hfix
  rw [← hfix] at hpx
  exact hpx hx

private lemma last_eq_one_or_top {n : ℕ} (hn : 1 ≤ n) {p : Equiv.Perm ℕ}
    (hp : p ∈ goodPerms (n + 1)) : p (n + 1) = n + 1 ∨ p (n + 1) = 1 := by
  classical
  simp only [goodPerms, Finset.mem_filter] at hp
  have hp_mem : p ∈ permsOfFinset (Finset.Icc 1 (n + 1)) := hp.1
  have hp_cond : ∀ m ∈ Finset.Icc 2 (n + 1), ∃ k ∈ Finset.Ico 1 m, p m = p k + 1 ∨ p m = p k - 1 :=
    hp.2
  have ha_mem : p (n + 1) ∈ Finset.Icc 1 (n + 1) :=
    mem_Icc_of_mem_permsOfFinset hp_mem (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  set a := p (n + 1)
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha_mem).1
  have han : a ≤ n + 1 := (Finset.mem_Icc.mp ha_mem).2
  by_contra hneither
  push_neg at hneither
  have ha_gt : 1 < a := by omega
  have ha_lt : a < n + 1 := by omega
  let A : Finset ℕ := (Finset.Icc 1 n).filter (fun k => p k < a)
  let B : Finset ℕ := (Finset.Icc 1 n).filter (fun k => a < p k)
  have hAne : A.Nonempty := by
    refine ⟨p.symm 1, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · have h1 := symm_mem_Icc_of_mem_permsOfFinset hp_mem (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hne : p.symm 1 ≠ n + 1 := by
        intro heq
        have : p (n + 1) = 1 := by rw [← heq, p.apply_symm_apply]
        exact hneither.2 this
      rw [Finset.mem_Icc] at h1 ⊢
      omega
    · rw [p.apply_symm_apply]
      exact ha_gt
  have hBne : B.Nonempty := by
    refine ⟨p.symm (n + 1), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · have h1 := symm_mem_Icc_of_mem_permsOfFinset hp_mem (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hne : p.symm (n + 1) ≠ n + 1 := by
        intro heq
        have : p (n + 1) = n + 1 := by
          conv_lhs => rw [← heq]
          exact p.apply_symm_apply (n + 1)
        exact hneither.1 this
      rw [Finset.mem_Icc] at h1 ⊢
      omega
    · rw [p.apply_symm_apply]
      exact ha_lt
  have hp1_ne : p 1 ≠ a := by
    intro heq
    have := p.injective heq
    omega
  rcases lt_or_gt_of_ne hp1_ne with hp1 | hp1
  · let m := B.min' hBne
    have hmB : m ∈ B := Finset.min'_mem B hBne
    have hm_Icc : m ∈ Finset.Icc 1 n := (Finset.mem_filter.mp hmB).1
    have hpm : a < p m := (Finset.mem_filter.mp hmB).2
    have hm_ne1 : m ≠ 1 := by
      intro heq
      rw [heq] at hpm
      omega
    have hm2 : m ∈ Finset.Icc 2 (n + 1) := by
      rw [Finset.mem_Icc] at hm_Icc ⊢
      omega
    obtain ⟨k, hk, hpmk⟩ := hp_cond m hm2
    have hk_lt : k < m := (Finset.mem_Ico.mp hk).2
    have hk_ge : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_le : k ≤ n := by
      rw [Finset.mem_Icc] at hm_Icc
      omega
    have hk_notB : k ∉ B := fun hkB => not_lt_of_ge (Finset.min'_le B k hkB) hk_lt
    have hpk_le : p k ≤ a := by
      by_contra hgt
      push_neg at hgt
      exact hk_notB (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩, hgt⟩)
    have hpk_ne : p k ≠ a := by
      intro heq
      have := p.injective heq
      omega
    omega
  · let m := A.min' hAne
    have hmA : m ∈ A := Finset.min'_mem A hAne
    have hm_Icc : m ∈ Finset.Icc 1 n := (Finset.mem_filter.mp hmA).1
    have hpm : p m < a := (Finset.mem_filter.mp hmA).2
    have hm_ne1 : m ≠ 1 := by
      intro heq
      rw [heq] at hpm
      omega
    have hm2 : m ∈ Finset.Icc 2 (n + 1) := by
      rw [Finset.mem_Icc] at hm_Icc ⊢
      omega
    obtain ⟨k, hk, hpmk⟩ := hp_cond m hm2
    have hk_lt : k < m := (Finset.mem_Ico.mp hk).2
    have hk_ge : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_le : k ≤ n := by
      rw [Finset.mem_Icc] at hm_Icc
      omega
    have hk_notA : k ∉ A := fun hkA => not_lt_of_ge (Finset.min'_le A k hkA) hk_lt
    have hpk_ge : a ≤ p k := by
      by_contra hlt
      push_neg at hlt
      exact hk_notA (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩, hlt⟩)
    have hpk_ne : p k ≠ a := by
      intro heq
      have := p.injective heq
      omega
    omega

private def shiftCycle (n : ℕ) : Equiv.Perm ℕ where
  toFun x := if 1 ≤ x ∧ x ≤ n then x + 1 else if x = n + 1 then 1 else x
  invFun x := if 2 ≤ x ∧ x ≤ n + 1 then x - 1 else if x = 1 then n + 1 else x
  left_inv x := by
    dsimp only
    split_ifs <;> omega
  right_inv x := by
    dsimp only
    split_ifs <;> omega

private lemma card_goodPerms (n : ℕ) (hn : 1 ≤ n) : (goodPerms n).card = 2 ^ (n - 1) := by
  classical
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : goodPerms 1 = permsOfFinset (Finset.Icc 1 1) := by
      ext p
      simp [goodPerms]
    rw [h1, card_perms_of_finset]
    simp
  | succ n hn ih =>
    let S₁ := (goodPerms (n + 1)).filter (fun p => p (n + 1) = n + 1)
    let S₂ := (goodPerms (n + 1)).filter (fun p => p (n + 1) = 1)
    have hunion : goodPerms (n + 1) = S₁ ∪ S₂ := by
      ext p
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases last_eq_one_or_top hn hp with h1 | h2
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr ⟨hp, h2⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 : p (n + 1) = n + 1 := (Finset.mem_filter.mp hp1).2
      have h2 : p (n + 1) = 1 := (Finset.mem_filter.mp hp2).2
      omega
    have hS1 : S₁ = goodPerms n := by
      ext p
      simp only [S₁, goodPerms, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp_perm, hp_cond⟩, hlast⟩
        refine ⟨?_, ?_⟩
        · rw [mem_perms_of_finset_iff] at hp_perm ⊢
          intro x hx
          have hx' := hp_perm hx
          rw [Finset.mem_Icc] at hx' ⊢
          have hne : x ≠ n + 1 := fun heq => hx (heq ▸ hlast)
          omega
        · intro m hm
          exact hp_cond m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by
            have := (Finset.mem_Icc.mp hm).2; omega⟩)
      · rintro ⟨hp_perm, hp_cond⟩
        have hlast : p (n + 1) = n + 1 := by
          by_contra hne
          have hmem := (mem_perms_of_finset_iff.mp hp_perm) hne
          rw [Finset.mem_Icc] at hmem
          omega
        refine ⟨⟨?_, ?_⟩, hlast⟩
        · rw [mem_perms_of_finset_iff] at hp_perm ⊢
          intro x hx
          have hx' := hp_perm hx
          rw [Finset.mem_Icc] at hx' ⊢
          omega
        · intro m hm
          rw [Finset.mem_Icc] at hm
          by_cases hmn : m ≤ n
          · exact hp_cond m (Finset.mem_Icc.mpr ⟨hm.1, hmn⟩)
          · have hmeq : m = n + 1 := by omega
            subst hmeq
            refine ⟨p.symm n, ?_, Or.inl ?_⟩
            · have h1 := symm_mem_Icc_of_mem_permsOfFinset hp_perm (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
              rw [Finset.mem_Icc] at h1
              rw [Finset.mem_Ico]
              omega
            · rw [p.apply_symm_apply, hlast]
    have hS2 : S₂ = (goodPerms n).image (fun q => shiftCycle n * q) := by
      ext p
      simp only [S₂, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hp_good, hlast⟩
        simp only [goodPerms, Finset.mem_filter] at hp_good
        have hp_perm : p ∈ permsOfFinset (Finset.Icc 1 (n + 1)) := hp_good.1
        have hp_cond := hp_good.2
        refine ⟨(shiftCycle n)⁻¹ * p, ?_, by simp⟩
        simp only [goodPerms, Finset.mem_filter]
        have hq_perm : (shiftCycle n)⁻¹ * p ∈ permsOfFinset (Finset.Icc 1 n) := by
          rw [mem_perms_of_finset_iff]
          intro x hx
          by_cases hx_in : x ∈ Finset.Icc 1 (n + 1)
          · have hne_top : x ≠ n + 1 := by
              intro heq
              subst heq
              apply hx
              simp only [Equiv.Perm.coe_mul, Function.comp_apply, hlast]
              change (shiftCycle n).invFun 1 = n + 1
              simp [shiftCycle]
            rw [Finset.mem_Icc] at hx_in ⊢
            omega
          · exfalso
            apply hx
            have hpx : p x = x := by
              by_contra hne
              exact hx_in ((mem_perms_of_finset_iff.mp hp_perm) hne)
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, hpx]
            change (shiftCycle n).invFun x = x
            rw [Finset.mem_Icc] at hx_in
            simp only [shiftCycle]
            split_ifs <;> omega
        refine ⟨hq_perm, ?_⟩
        intro m hm
        have hm' : m ∈ Finset.Icc 2 (n + 1) := by
          rw [Finset.mem_Icc] at hm ⊢; omega
        obtain ⟨k, hk, hrel⟩ := hp_cond m hm'
        refine ⟨k, hk, ?_⟩
        have hm_in : m ∈ Finset.Icc 1 (n + 1) := by rw [Finset.mem_Icc] at hm ⊢; omega
        have hk_in : k ∈ Finset.Icc 1 (n + 1) := by
          rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc] at hm ⊢; omega
        have hpm_in : p m ∈ Finset.Icc 1 (n + 1) := mem_Icc_of_mem_permsOfFinset hp_perm hm_in
        have hpk_in : p k ∈ Finset.Icc 1 (n + 1) := mem_Icc_of_mem_permsOfFinset hp_perm hk_in
        have hpm_ne1 : p m ≠ 1 := by
          intro heq
          have := p.injective (heq.trans hlast.symm)
          rw [Finset.mem_Icc] at hm
          omega
        have hpk_ne1 : p k ≠ 1 := by
          intro heq
          have := p.injective (heq.trans hlast.symm)
          rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc] at hm
          omega
        have hqm : ((shiftCycle n)⁻¹ * p) m = p m - 1 := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          change (shiftCycle n).invFun (p m) = p m - 1
          rw [Finset.mem_Icc] at hpm_in
          simp only [shiftCycle]
          split_ifs <;> omega
        have hqk : ((shiftCycle n)⁻¹ * p) k = p k - 1 := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply]
          change (shiftCycle n).invFun (p k) = p k - 1
          rw [Finset.mem_Icc] at hpk_in
          simp only [shiftCycle]
          split_ifs <;> omega
        rw [Finset.mem_Icc] at hpm_in hpk_in
        omega
      · rintro ⟨q, hq_good, rfl⟩
        simp only [goodPerms, Finset.mem_filter] at hq_good
        have hq_perm : q ∈ permsOfFinset (Finset.Icc 1 n) := hq_good.1
        have hq_cond := hq_good.2
        have hq_top : q (n + 1) = n + 1 := by
          by_contra hne
          have hmem := (mem_perms_of_finset_iff.mp hq_perm) hne
          rw [Finset.mem_Icc] at hmem
          omega
        have hlast : (shiftCycle n * q) (n + 1) = 1 := by
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, hq_top]
          change (shiftCycle n).toFun (n + 1) = 1
          simp only [shiftCycle]
          split_ifs <;> omega
        refine ⟨?_, hlast⟩
        simp only [goodPerms, Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [mem_perms_of_finset_iff]
          intro x hx
          by_contra hx_out
          apply hx
          have hqx : q x = x := by
            by_contra hne
            have hmem := (mem_perms_of_finset_iff.mp hq_perm) hne
            rw [Finset.mem_Icc] at hmem hx_out
            omega
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, hqx]
          change (shiftCycle n).toFun x = x
          rw [Finset.mem_Icc] at hx_out
          simp only [shiftCycle]
          split_ifs <;> omega
        · intro m hm
          rw [Finset.mem_Icc] at hm
          by_cases hmn : m ≤ n
          · obtain ⟨k, hk, hrel⟩ := hq_cond m (Finset.mem_Icc.mpr ⟨hm.1, hmn⟩)
            refine ⟨k, hk, ?_⟩
            have hqm_in : q m ∈ Finset.Icc 1 n :=
              mem_Icc_of_mem_permsOfFinset hq_perm (Finset.mem_Icc.mpr ⟨by omega, hmn⟩)
            have hqk_in : q k ∈ Finset.Icc 1 n := by
              rw [Finset.mem_Ico] at hk
              exact mem_Icc_of_mem_permsOfFinset hq_perm (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
            have hpm : (shiftCycle n * q) m = q m + 1 := by
              simp only [Equiv.Perm.coe_mul, Function.comp_apply]
              change (shiftCycle n).toFun (q m) = q m + 1
              rw [Finset.mem_Icc] at hqm_in
              simp only [shiftCycle]
              split_ifs <;> omega
            have hpk : (shiftCycle n * q) k = q k + 1 := by
              simp only [Equiv.Perm.coe_mul, Function.comp_apply]
              change (shiftCycle n).toFun (q k) = q k + 1
              rw [Finset.mem_Icc] at hqk_in
              simp only [shiftCycle]
              split_ifs <;> omega
            rw [Finset.mem_Icc] at hqm_in hqk_in
            omega
          · have hmeq : m = n + 1 := by omega
            subst hmeq
            refine ⟨q.symm 1, ?_, Or.inr ?_⟩
            · have h1 := symm_mem_Icc_of_mem_permsOfFinset hq_perm (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
              rw [Finset.mem_Icc] at h1
              rw [Finset.mem_Ico]
              omega
            · have hpk : (shiftCycle n * q) (q.symm 1) = 2 := by
                simp only [Equiv.Perm.coe_mul, Function.comp_apply, q.apply_symm_apply]
                change (shiftCycle n).toFun 1 = 2
                simp only [shiftCycle]
                split_ifs <;> omega
              rw [hlast, hpk]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2,
      Finset.card_image_of_injective _ (mul_right_injective (shiftCycle n)), ih]
    have hpow : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [hpow, pow_succ]
    ring

theorem putnam_1965_a5 : ∀ n > 0, {p ∈ permsOfFinset (Finset.Icc 1 n) | ∀ m ∈ Finset.Icc 2 n, ∃ k ∈ Finset.Ico 1 m, p m = p k + 1 ∨ p m = p k - 1}.card = putnam_1965_a5_solution n := by
  intro n hn
  have hcard := card_goodPerms n hn
  have heq : {p ∈ permsOfFinset (Finset.Icc 1 n) |
      ∀ m ∈ Finset.Icc 2 n, ∃ k ∈ Finset.Ico 1 m, p m = p k + 1 ∨ p m = p k - 1} = goodPerms n := by
    ext p
    simp [goodPerms]
  rw [heq]
  exact hcard
