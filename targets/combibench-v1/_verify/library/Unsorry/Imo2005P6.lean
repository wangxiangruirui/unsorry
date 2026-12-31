import Mathlib

theorem imo_2005_p6 {participants : Type} [Fintype participants] [DecidableEq participants]
    (solved : Fin 6 → Finset participants)
    (h : ∀ i j, i ≠ j → (solved i ∩ solved j).card > (2 * Fintype.card participants : ℝ) / 5)
    (h' : ∀ i : participants, ∃ p : Fin 6, i ∉ solved p) :
    ∃ s : Finset participants, s.card ≥ 2 ∧
    (∀ i ∈ s, ∃ p : Finset (Fin 6), p.card = 5 ∧ ∀ j, j ∈ p ↔ i ∈ solved j) := by
  let N : ℕ := Fintype.card participants
  let probSet : participants → Finset (Fin 6) :=
    fun x => Finset.univ.filter fun p => x ∈ solved p
  let d : participants → ℕ := fun x => (probSet x).card
  have hd_le : ∀ x : participants, d x ≤ 5 := by
    intro x
    obtain ⟨p₀, hp₀⟩ := h' x
    have hsub : probSet x ⊆ Finset.univ.erase p₀ := by
      intro p hp
      have hxp : x ∈ solved p := (Finset.mem_filter.mp hp).2
      exact Finset.mem_erase.mpr ⟨fun heq => hp₀ (heq ▸ hxp), Finset.mem_univ p⟩
    calc d x ≤ (Finset.univ.erase p₀).card := Finset.card_le_card hsub
      _ = 5 := by rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin]
  let fiveSet : Finset participants := Finset.univ.filter fun x => d x = 5
  by_cases hfive : 2 ≤ fiveSet.card
  · refine ⟨fiveSet, hfive, fun x hx => ?_⟩
    have hdx : (probSet x).card = 5 := (Finset.mem_filter.mp hx).2
    exact ⟨probSet x, hdx, fun j => by simp [probSet]⟩
  · exfalso
    have hpair_nat : ∀ i j : Fin 6, i ≠ j → 2 * N < 5 * (solved i ∩ solved j).card := by
      intro i j hij
      have hreal := h i j hij
      have h5 : (2 * (N : ℝ)) < 5 * ((solved i ∩ solved j).card : ℝ) := by
        have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 5)).mp hreal
        linarith
      exact_mod_cast h5
    let L : ℕ := 2 * N / 5 + 1
    have hpair_ge : ∀ i j : Fin 6, i ≠ j → L ≤ (solved i ∩ solved j).card := by
      intro i j hij
      have hlt := hpair_nat i j hij
      dsimp only [L]
      omega
    have hrow_sum : ∀ p : Fin 6,
        ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase p, (solved p ∩ solved j).card =
          ∑ x ∈ solved p, (d x - 1) := by
      intro p
      have hrew : ∀ j ∈ (Finset.univ : Finset (Fin 6)).erase p,
          (solved p ∩ solved j).card = ∑ x ∈ solved p, if x ∈ solved j then 1 else 0 := by
        intro j _
        rw [← Finset.card_filter]
        congr 1
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.card_filter]
      have hfilt : ((Finset.univ : Finset (Fin 6)).erase p).filter (fun j => x ∈ solved j) =
          (probSet x).erase p := by
        ext j
        simp only [probSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        tauto
      have hp_mem : p ∈ probSet x := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hx⟩
      rw [hfilt, Finset.card_erase_of_mem hp_mem]
    have hdouble :
        ∑ p : Fin 6, ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase p, (solved p ∩ solved j).card =
          ∑ x : participants, d x * (d x - 1) := by
      simp_rw [hrow_sum]
      calc ∑ p : Fin 6, ∑ x ∈ solved p, (d x - 1)
          = ∑ p : Fin 6, ∑ x : participants, if x ∈ solved p then d x - 1 else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [← Finset.sum_filter]
              congr 1
              ext x
              simp
        _ = ∑ x : participants, ∑ p : Fin 6, if x ∈ solved p then d x - 1 else 0 := Finset.sum_comm
        _ = ∑ x : participants, d x * (d x - 1) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hT_ge : 30 * L ≤ ∑ x : participants, d x * (d x - 1) := by
      rw [← hdouble]
      calc 30 * L = ∑ _p : Fin 6, ∑ _j ∈ (Finset.univ : Finset (Fin 6)).erase _p, L := by
              have h1 : ∀ p : Fin 6, ∑ _j ∈ (Finset.univ : Finset (Fin 6)).erase p, L = 5 * L := by
                intro p
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p),
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              ring
        _ ≤ ∑ p : Fin 6, ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase p, (solved p ∩ solved j).card :=
              Finset.sum_le_sum fun p _ =>
                Finset.sum_le_sum fun j hj => hpair_ge p j (Finset.ne_of_mem_erase hj).symm
    have h5T_ge : 60 * N + 30 ≤ 5 * ∑ x : participants, d x * (d x - 1) := by
      rw [← hdouble, Finset.mul_sum]
      calc 60 * N + 30
          = ∑ _p : Fin 6, ∑ _j ∈ (Finset.univ : Finset (Fin 6)).erase _p, (2 * N + 1) := by
              have h1 : ∀ p : Fin 6,
                  ∑ _j ∈ (Finset.univ : Finset (Fin 6)).erase p, (2 * N + 1) = 5 * (2 * N + 1) := by
                intro p
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p),
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              ring
        _ ≤ ∑ p : Fin 6, 5 * ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase p, (solved p ∩ solved j).card := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j hj => ?_
              have := hpair_nat p j (Finset.ne_of_mem_erase hj).symm
              omega
    rcases Nat.lt_or_eq_of_le (by omega : fiveSet.card ≤ 1) with hfive0 | hfive1
    · have hzero : fiveSet.card = 0 := by omega
      have hall_le4 : ∀ x : participants, d x * (d x - 1) ≤ 12 := by
        intro x
        have hne5 : d x ≠ 5 := by
          intro h5
          have hpos : 0 < fiveSet.card :=
            Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, h5⟩⟩
          omega
        have hle := hd_le x
        have hle4 : d x ≤ 4 := by omega
        calc d x * (d x - 1) ≤ 4 * (4 - 1) := Nat.mul_le_mul hle4 (by omega)
          _ = 12 := rfl
      have hT_le : ∑ x : participants, d x * (d x - 1) ≤ 12 * N := by
        calc ∑ x : participants, d x * (d x - 1)
            ≤ ∑ _x : participants, 12 := Finset.sum_le_sum fun x _ => hall_le4 x
          _ = 12 * N := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      omega
    · obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hfive1
      have hx₀_mem : x₀ ∈ fiveSet := by rw [hx₀_eq]; exact Finset.mem_singleton_self x₀
      have hdx₀ : d x₀ = 5 := (Finset.mem_filter.mp hx₀_mem).2
      have hother_le4 : ∀ x ∈ (Finset.univ : Finset participants).erase x₀, d x ≤ 4 := by
        intro x hx
        have hne : x ≠ x₀ := Finset.ne_of_mem_erase hx
        have hne5 : d x ≠ 5 := by
          intro h5
          have hmem : x ∈ fiveSet := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h5⟩
          rw [hx₀_eq, Finset.mem_singleton] at hmem
          exact hne hmem
        have := hd_le x
        omega
      have hN_pos : 1 ≤ N := by
        have : 0 < Fintype.card participants := Fintype.card_pos_iff.mpr ⟨x₀⟩
        omega
      have hT_le : ∑ x : participants, d x * (d x - 1) ≤ 12 * N + 8 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hdx₀]
        have hrest : ∑ x ∈ (Finset.univ : Finset participants).erase x₀, d x * (d x - 1) ≤
            12 * (N - 1) := by
          calc ∑ x ∈ (Finset.univ : Finset participants).erase x₀, d x * (d x - 1)
              ≤ ∑ _x ∈ (Finset.univ : Finset participants).erase x₀, 12 := by
                  refine Finset.sum_le_sum fun x hx => ?_
                  have h4 := hother_le4 x hx
                  calc d x * (d x - 1) ≤ 4 * (4 - 1) := Nat.mul_le_mul h4 (by omega)
                    _ = 12 := rfl
            _ = 12 * (N - 1) := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀),
                    Finset.card_univ, smul_eq_mul, mul_comm]
        omega
      have hN_mod5 : N % 5 = 2 := by
        dsimp only [L] at hT_ge
        omega
      have hL_val : 30 * L = 12 * N + 6 := by
        dsimp only [L]
        omega
      have hall_eq4 : ∀ x ∈ (Finset.univ : Finset participants).erase x₀, d x = 4 := by
        intro x hx
        by_contra hne4
        have hle3 : d x ≤ 3 := by have := hother_le4 x hx; omega
        have hT_small : ∑ y : participants, d y * (d y - 1) ≤ 12 * N + 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hdx₀,
            ← Finset.add_sum_erase _ _ hx]
          have hdx_le : d x * (d x - 1) ≤ 6 := by
            calc d x * (d x - 1) ≤ 3 * (3 - 1) := Nat.mul_le_mul hle3 (by omega)
              _ = 6 := rfl
          have hrest2 : ∑ y ∈ ((Finset.univ : Finset participants).erase x₀).erase x,
              d y * (d y - 1) ≤ 12 * (N - 2) := by
            calc ∑ y ∈ ((Finset.univ : Finset participants).erase x₀).erase x, d y * (d y - 1)
                ≤ ∑ _y ∈ ((Finset.univ : Finset participants).erase x₀).erase x, 12 := by
                    refine Finset.sum_le_sum fun y hy => ?_
                    have h4 := hother_le4 y (Finset.mem_of_mem_erase hy)
                    calc d y * (d y - 1) ≤ 4 * (4 - 1) := Nat.mul_le_mul h4 (by omega)
                      _ = 12 := rfl
              _ = 12 * (N - 2) := by
                    rw [Finset.sum_const, Finset.card_erase_of_mem hx,
                      Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
                      smul_eq_mul, mul_comm]
                    congr 1
          have hN2 : 2 ≤ N := by
            have h1 : 1 ≤ ((Finset.univ : Finset participants).erase x₀).card :=
              Finset.card_pos.mpr ⟨x, hx⟩
            rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ] at h1
            omega
          omega
        omega
      have hT_eq : ∑ x : participants, d x * (d x - 1) = 30 * L + 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hdx₀]
        have hrest : ∑ x ∈ (Finset.univ : Finset participants).erase x₀, d x * (d x - 1) =
            12 * (N - 1) := by
          have hconst : ∀ x ∈ (Finset.univ : Finset participants).erase x₀, d x * (d x - 1) = 12 := by
            intro x hx
            rw [hall_eq4 x hx]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, smul_eq_mul, mul_comm]
        rw [hrest]
        omega
      let e : Fin 6 → Fin 6 → ℕ := fun p j => (solved p ∩ solved j).card - L
      let E : Fin 6 → ℕ := fun p => ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase p, e p j
      have he_symm : ∀ p j : Fin 6, e p j = e j p := by
        intro p j
        dsimp only [e]
        rw [Finset.inter_comm]
      have hrow_eq_E : ∀ p : Fin 6,
          ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase p, (solved p ∩ solved j).card = 5 * L + E p := by
        intro p
        have hadd : ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase p, (solved p ∩ solved j).card =
            ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase p, (L + e p j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hge := hpair_ge p j (Finset.ne_of_mem_erase hj).symm
          dsimp only [e]
          omega
        rw [hadd, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      have hsum_E : ∑ p : Fin 6, E p = 2 := by
        have h1 : ∑ p : Fin 6, (5 * L + E p) = 30 * L + 2 := by
          calc ∑ p : Fin 6, (5 * L + E p)
              = ∑ p : Fin 6, ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase p, (solved p ∩ solved j).card :=
                  Finset.sum_congr rfl fun p _ => (hrow_eq_E p).symm
            _ = ∑ x : participants, d x * (d x - 1) := hdouble
            _ = 30 * L + 2 := hT_eq
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
        omega
      obtain ⟨p₀, hp₀⟩ := h' x₀
      have hx₀_other : ∀ p : Fin 6, p ≠ p₀ → x₀ ∈ solved p := by
        intro p hp
        by_contra hnot
        have hsub : probSet x₀ ⊆ ((Finset.univ : Finset (Fin 6)).erase p₀).erase p := by
          intro q hq
          have hxq := (Finset.mem_filter.mp hq).2
          exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hxq),
            Finset.mem_erase.mpr ⟨fun heq => hp₀ (heq ▸ hxq), Finset.mem_univ q⟩⟩
        have hle := Finset.card_le_card hsub
        have hp_er : p ∈ (Finset.univ : Finset (Fin 6)).erase p₀ :=
          Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩
        rw [Finset.card_erase_of_mem hp_er, Finset.card_erase_of_mem (Finset.mem_univ p₀),
          Finset.card_univ, Fintype.card_fin] at hle
        change d x₀ ≤ 4 at hle
        omega
      have hmod_p0 : (5 * L + E p₀) % 3 = 0 := by
        rw [← hrow_eq_E p₀, hrow_sum p₀]
        have hconst : ∀ x ∈ solved p₀, d x - 1 = 3 := by
          intro x hx
          have hne : x ≠ x₀ := fun h => hp₀ (h ▸ hx)
          have h4 := hall_eq4 x (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
          omega
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        omega
      have hmod_other : ∀ p : Fin 6, p ≠ p₀ → (5 * L + E p) % 3 = 1 := by
        intro p hp
        have hx₀p : x₀ ∈ solved p := hx₀_other p hp
        rw [← hrow_eq_E p, hrow_sum p, ← Finset.add_sum_erase _ _ hx₀p, hdx₀]
        have hconst : ∀ x ∈ (solved p).erase x₀, d x - 1 = 3 := by
          intro x hx
          have hne : x ≠ x₀ := Finset.ne_of_mem_erase hx
          have h4 := hall_eq4 x (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩)
          omega
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        omega
      have hex_zero : ∃ p₁ : Fin 6, p₁ ≠ p₀ ∧ E p₁ = 0 := by
        by_contra hall_pos
        push_neg at hall_pos
        have hsum_ge : 5 ≤ ∑ p ∈ (Finset.univ : Finset (Fin 6)).erase p₀, E p := by
          calc 5 = ∑ _p ∈ (Finset.univ : Finset (Fin 6)).erase p₀, 1 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p₀),
                    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin 6)).erase p₀, E p := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  have hne0 := hall_pos p (Finset.ne_of_mem_erase hp)
                  omega
        have hle2 : ∑ p ∈ (Finset.univ : Finset (Fin 6)).erase p₀, E p ≤ 2 := by
          rw [← hsum_E]
          exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
        omega
      obtain ⟨p₁, hp₁_ne, hp₁_zero⟩ := hex_zero
      have h5L_mod3 : (5 * L) % 3 = 1 := by
        have h1 := hmod_other p₁ hp₁_ne
        rw [hp₁_zero, add_zero] at h1
        exact h1
      have hEp0_le : E p₀ ≤ 2 := by
        rw [← hsum_E]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p₀)
      have hEp0_eq2 : E p₀ = 2 := by omega
      have hother_sum0 : ∑ p ∈ (Finset.univ : Finset (Fin 6)).erase p₀, E p = 0 := by
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 6)) E (Finset.mem_univ p₀)
        rw [hsum_E, hEp0_eq2] at hsplit
        omega
      have hsymm_le : E p₀ ≤ ∑ j ∈ (Finset.univ : Finset (Fin 6)).erase p₀, E j := by
        dsimp only [E]
        refine Finset.sum_le_sum fun j hj => ?_
        rw [he_symm p₀ j]
        have hp0_mem : p₀ ∈ (Finset.univ : Finset (Fin 6)).erase j :=
          Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ p₀⟩
        exact Finset.single_le_sum (f := fun k => e j k) (fun _ _ => Nat.zero_le _) hp0_mem
      omega
