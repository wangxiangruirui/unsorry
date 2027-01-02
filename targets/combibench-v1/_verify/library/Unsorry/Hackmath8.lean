import Mathlib

private lemma list_ofFn_count_eq_card {n : ℕ} (g : Fin n → Fin 2) (k : Fin 2) :
    (List.ofFn g).count k = (Finset.univ.filter (fun i : Fin n => g i = k)).card := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    by_cases h : g 0 = k <;> simp [h, add_comm]

theorem hackmath_8 (sols : Finset ((Fin 13 → Fin 2) × (Fin 7 → Fin 2)))
    (h_sols : ∀ f, f ∈ sols ↔ (∀ i, f.2 i = 0) ∧ ∀ k, ((List.ofFn f.1).count k  + (List.ofFn f.2).count k = 10)) :
    sols.card = ((286) : ℕ ) := by
  have hbij : ((Finset.univ : Finset (Fin 13)).powersetCard 3).card = sols.card := by
    refine Finset.card_bij
      (fun (s : Finset (Fin 13)) _ => (fun i => if i ∈ s then (0 : Fin 2) else 1, fun _ => (0 : Fin 2)))
      ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rw [h_sols]
      refine ⟨fun _ => rfl, fun k => ?_⟩
      rw [list_ofFn_count_eq_card, list_ofFn_count_eq_card]
      dsimp only
      fin_cases k
      · dsimp only
        have h1 : (Finset.univ.filter (fun i : Fin 13 => (if i ∈ s then (0 : Fin 2) else 1) = 0)) = s := by
          ext i; by_cases hi : i ∈ s <;> simp [hi]
        have h2 : (Finset.univ.filter (fun _ : Fin 7 => (0 : Fin 2) = 0)).card = 7 := by simp
        change (Finset.univ.filter (fun i : Fin 13 => (if i ∈ s then (0 : Fin 2) else 1) = 0)).card +
          (Finset.univ.filter (fun _ : Fin 7 => (0 : Fin 2) = 0)).card = 10
        rw [h1, hs.2, h2]
      · dsimp only
        have h1 : (Finset.univ.filter (fun i : Fin 13 => (if i ∈ s then (0 : Fin 2) else 1) = 1)) =
            Finset.univ \ s := by
          ext i; by_cases hi : i ∈ s <;> simp [hi]
        have h2 : (Finset.univ.filter (fun _ : Fin 7 => (0 : Fin 2) = 1)).card = 0 := by simp
        change (Finset.univ.filter (fun i : Fin 13 => (if i ∈ s then (0 : Fin 2) else 1) = 1)).card +
          (Finset.univ.filter (fun _ : Fin 7 => (0 : Fin 2) = 1)).card = 10
        rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          hs.2, h2]
    · intro s₁ _ s₂ _ heq
      have h1 : (fun i : Fin 13 => if i ∈ s₁ then (0 : Fin 2) else 1) =
          (fun i : Fin 13 => if i ∈ s₂ then (0 : Fin 2) else 1) := congrArg Prod.fst heq
      ext i
      have hi := congrFun h1 i
      by_cases h₁ : i ∈ s₁ <;> by_cases h₂ : i ∈ s₂ <;> simp [h₁, h₂] at hi ⊢
    · intro f hf
      obtain ⟨hf2, hcount⟩ := (h_sols f).mp hf
      let s : Finset (Fin 13) := Finset.univ.filter (fun i : Fin 13 => f.1 i = 0)
      have hs_card : s.card = 3 := by
        have h0 := hcount 0
        rw [list_ofFn_count_eq_card, list_ofFn_count_eq_card] at h0
        have h7 : (Finset.univ.filter (fun i : Fin 7 => f.2 i = 0)).card = 7 := by
          have : Finset.univ.filter (fun i : Fin 7 => f.2 i = 0) = Finset.univ := by
            ext i; simp [hf2 i]
          rw [this, Finset.card_univ, Fintype.card_fin]
        change s.card + _ = 10 at h0
        omega
      refine ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩, ?_⟩
      apply Prod.ext
      · funext i
        dsimp only [s]
        have hval : f.1 i = 0 ∨ f.1 i = 1 := by
          generalize f.1 i = x
          fin_cases x <;> simp
        rcases hval with h | h <;> simp [h]
      · funext i
        exact (hf2 i).symm
  rw [← hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide
