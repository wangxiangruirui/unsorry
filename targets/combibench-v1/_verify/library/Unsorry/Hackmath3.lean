import Mathlib

private def digit4 : Fin 4 → ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 8
  | 3 => 9

private def invDigit4 : ℕ → Fin 4
  | 3 => 0
  | 5 => 1
  | 8 => 2
  | _ => 3

private lemma digit4_inj : Function.Injective digit4 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [digit4] at h ⊢

private lemma digit4_ge_three (i : Fin 4) : 3 ≤ digit4 i := by
  fin_cases i <;> decide

private lemma digit4_le_nine (i : Fin 4) : digit4 i ≤ 9 := by
  fin_cases i <;> decide

private lemma digit4_mem (i : Fin 4) : digit4 i ∈ ({3, 5, 8, 9} : Finset ℕ) := by
  fin_cases i <;> decide

private lemma invDigit4_digit4 (i : Fin 4) : invDigit4 (digit4 i) = i := by
  fin_cases i <;> rfl

private lemma digit4_invDigit4 {x : ℕ} (hx : x ∈ ({3, 5, 8, 9} : Finset ℕ)) :
    digit4 (invDigit4 x) = x := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

private def permDigits (σ : Equiv.Perm (Fin 4)) : List ℕ :=
  [digit4 (σ 0), digit4 (σ 1), digit4 (σ 2), digit4 (σ 3)]

private def permToNat (σ : Equiv.Perm (Fin 4)) : ℕ :=
  digit4 (σ 0) + 10 * digit4 (σ 1) + 100 * digit4 (σ 2) + 1000 * digit4 (σ 3)

private lemma digits_four_digit {s : ℕ} (h1 : 1000 ≤ s) (h2 : s ≤ 9999) :
    Nat.digits 10 s = [s % 10, (s / 10) % 10, (s / 100) % 10, s / 1000] := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  rw [Nat.digits_def' (by norm_num) (by omega)]
  rw [Nat.digits_def' (by norm_num) (by omega)]
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h0 : s / 10 / 10 / 10 / 10 = 0 := by omega
  rw [h0, Nat.digits_zero]
  have e3 : (s / 10 / 10 / 10) % 10 = s / 1000 := by omega
  have e2 : s / 10 / 10 = s / 100 := by omega
  rw [e3, e2]

private lemma permToNat_bounds (σ : Equiv.Perm (Fin 4)) :
    1000 ≤ permToNat σ ∧ permToNat σ ≤ 9999 := by
  have h0u := digit4_le_nine (σ 0)
  have h1u := digit4_le_nine (σ 1)
  have h2u := digit4_le_nine (σ 2)
  have h3l := digit4_ge_three (σ 3)
  have h3u := digit4_le_nine (σ 3)
  dsimp only [permToNat]
  omega

private lemma digits_permToNat (σ : Equiv.Perm (Fin 4)) :
    Nat.digits 10 (permToNat σ) = permDigits σ := by
  obtain ⟨h1, h2⟩ := permToNat_bounds σ
  rw [digits_four_digit h1 h2]
  have h0u := digit4_le_nine (σ 0)
  have h1u := digit4_le_nine (σ 1)
  have h2u := digit4_le_nine (σ 2)
  have h3u := digit4_le_nine (σ 3)
  dsimp only [permToNat, permDigits]
  have d0 : (digit4 (σ 0) + 10 * digit4 (σ 1) + 100 * digit4 (σ 2) + 1000 * digit4 (σ 3)) % 10 =
      digit4 (σ 0) := by omega
  have d1 : ((digit4 (σ 0) + 10 * digit4 (σ 1) + 100 * digit4 (σ 2) + 1000 * digit4 (σ 3)) / 10) % 10 =
      digit4 (σ 1) := by omega
  have d2 : ((digit4 (σ 0) + 10 * digit4 (σ 1) + 100 * digit4 (σ 2) + 1000 * digit4 (σ 3)) / 100) % 10 =
      digit4 (σ 2) := by omega
  have d3 : (digit4 (σ 0) + 10 * digit4 (σ 1) + 100 * digit4 (σ 2) + 1000 * digit4 (σ 3)) / 1000 =
      digit4 (σ 3) := by omega
  rw [d0, d1, d2, d3]

private lemma toFinset_permDigits (σ : Equiv.Perm (Fin 4)) :
    (permDigits σ).toFinset = {3, 5, 8, 9} := by
  ext x
  rw [List.mem_toFinset]
  constructor
  · intro hx
    simp only [permDigits, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact digit4_mem _
  · intro hx
    have hmem : digit4 (σ (σ.symm (invDigit4 x))) ∈ permDigits σ := by
      generalize σ.symm (invDigit4 x) = j
      fin_cases j <;> simp [permDigits]
    rw [σ.apply_symm_apply, digit4_invDigit4 hx] at hmem
    exact hmem

theorem hackmath_3 (sol : Finset ℕ)
    (h_sol : ∀ s, s ∈ sol ↔ 1000 ≤ s ∧ s ≤ 9999 ∧ (Nat.digits 10 s).toFinset = {3, 5, 8, 9}) :
    sol.card = ((24) : ℕ ) := by
  have hbij : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = sol.card := by
    refine Finset.card_bij (fun σ _ => permToNat σ) ?_ ?_ ?_
    · intro σ _
      refine (h_sol _).mpr ⟨(permToNat_bounds σ).1, (permToNat_bounds σ).2, ?_⟩
      rw [digits_permToNat, toFinset_permDigits]
    · intro σ₁ _ σ₂ _ heq
      dsimp only at heq
      have hdig : permDigits σ₁ = permDigits σ₂ := by
        rw [← digits_permToNat σ₁, ← digits_permToNat σ₂, heq]
      simp only [permDigits, List.cons.injEq, and_true] at hdig
      apply Equiv.ext
      intro i
      fin_cases i
      · exact digit4_inj hdig.1
      · exact digit4_inj hdig.2.1
      · exact digit4_inj hdig.2.2.1
      · exact digit4_inj hdig.2.2.2
    · intro s hs
      obtain ⟨h1, h2, hset⟩ := (h_sol s).mp hs
      have hdig := digits_four_digit h1 h2
      set a := s % 10
      set b := (s / 10) % 10
      set c := (s / 100) % 10
      set d := s / 1000
      have hmem_iff : ∀ x, x ∈ ({3, 5, 8, 9} : Finset ℕ) ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
        intro x
        rw [← hset, hdig, List.mem_toFinset]
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
      have ha : a ∈ ({3, 5, 8, 9} : Finset ℕ) := (hmem_iff a).mpr (Or.inl rfl)
      have hb : b ∈ ({3, 5, 8, 9} : Finset ℕ) := (hmem_iff b).mpr (Or.inr (Or.inl rfl))
      have hc : c ∈ ({3, 5, 8, 9} : Finset ℕ) := (hmem_iff c).mpr (Or.inr (Or.inr (Or.inl rfl)))
      have hd : d ∈ ({3, 5, 8, 9} : Finset ℕ) := (hmem_iff d).mpr (Or.inr (Or.inr (Or.inr rfl)))
      let g : Fin 4 → Fin 4 := fun i => match i with
        | 0 => invDigit4 a
        | 1 => invDigit4 b
        | 2 => invDigit4 c
        | 3 => invDigit4 d
      have hg_surj : Function.Surjective g := by
        intro k
        rcases (hmem_iff (digit4 k)).mp (digit4_mem k) with h | h | h | h
        · exact ⟨0, by dsimp only [g]; rw [← h, invDigit4_digit4]⟩
        · exact ⟨1, by dsimp only [g]; rw [← h, invDigit4_digit4]⟩
        · exact ⟨2, by dsimp only [g]; rw [← h, invDigit4_digit4]⟩
        · exact ⟨3, by dsimp only [g]; rw [← h, invDigit4_digit4]⟩
      have hg_bij : Function.Bijective g :=
        (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, rfl⟩
      refine ⟨Equiv.ofBijective g hg_bij, Finset.mem_univ _, ?_⟩
      dsimp only [permToNat, Equiv.ofBijective_apply, g]
      rw [digit4_invDigit4 ha, digit4_invDigit4 hb, digit4_invDigit4 hc, digit4_invDigit4 hd]
      omega
  rw [← hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  decide
