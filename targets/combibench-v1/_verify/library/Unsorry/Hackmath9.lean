import Mathlib

private def partialSums (f : Fin 6 → ℕ) : Finset ℕ :=
  {f 0, f 0 + f 1, f 0 + f 1 + f 2, f 0 + f 1 + f 2 + f 3, f 0 + f 1 + f 2 + f 3 + f 4}

private lemma eq_of_finset5_eq {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ}
    (ha : a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4)
    (hb : b0 < b1 ∧ b1 < b2 ∧ b2 < b3 ∧ b3 < b4)
    (heq : ({a0, a1, a2, a3, a4} : Finset ℕ) = {b0, b1, b2, b3, b4}) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 := by
  have mem_b : ∀ x, x ∈ ({a0, a1, a2, a3, a4} : Finset ℕ) →
      x = b0 ∨ x = b1 ∨ x = b2 ∨ x = b3 ∨ x = b4 := by
    intro x hx
    rw [heq] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have mem_a : ∀ x, x ∈ ({b0, b1, b2, b3, b4} : Finset ℕ) →
      x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 := by
    intro x hx
    rw [← heq] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have ha0 := mem_b a0 (by simp)
  have ha1 := mem_b a1 (by simp)
  have ha2 := mem_b a2 (by simp)
  have ha3 := mem_b a3 (by simp)
  have ha4 := mem_b a4 (by simp)
  have hb0 := mem_a b0 (by simp)
  have hb1 := mem_a b1 (by simp)
  have hb2 := mem_a b2 (by simp)
  have hb3 := mem_a b3 (by simp)
  have hb4 := mem_a b4 (by simp)
  have h0 : a0 = b0 := by omega
  have h1 : a1 = b1 := by omega
  have h2 : a2 = b2 := by omega
  have h3 : a3 = b3 := by omega
  have h4 : a4 = b4 := by omega
  exact ⟨h0, h1, h2, h3, h4⟩

theorem hackmath_9 (sols : Finset (Fin 6 → ℕ))
    (h_sols : ∀ f, f ∈ sols ↔ ((∀ i, f i > 0) ∧ (∑ i, f i = 10))) :
    sols.card = ((126) : ℕ ) := by
  have hbij : sols.card = ((Finset.Icc (1 : ℕ) 9).powersetCard 5).card := by
    refine Finset.card_bij (fun f _ => partialSums f) ?_ ?_ ?_
    · intro f hf
      obtain ⟨hpos, hsum⟩ := (h_sols f).mp hf
      rw [Fin.sum_univ_six] at hsum
      have h0 := hpos 0
      have h1 := hpos 1
      have h2 := hpos 2
      have h3 := hpos 3
      have h4 := hpos 4
      have h5 := hpos 5
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [partialSums, Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_Icc]
        omega
      · simp only [partialSums]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp; omega
        · simp; omega
        · simp; omega
        · simp; omega
    · intro f₁ hf₁ f₂ hf₂ heq
      obtain ⟨hpos₁, hsum₁⟩ := (h_sols f₁).mp hf₁
      obtain ⟨hpos₂, hsum₂⟩ := (h_sols f₂).mp hf₂
      rw [Fin.sum_univ_six] at hsum₁ hsum₂
      have ha1 := hpos₁ 1; have ha2 := hpos₁ 2; have ha3 := hpos₁ 3; have ha4 := hpos₁ 4
      have hb1 := hpos₂ 1; have hb2 := hpos₂ 2; have hb3 := hpos₂ 3; have hb4 := hpos₂ 4
      dsimp only [partialSums] at heq
      obtain ⟨e0, e1, e2, e3, e4⟩ := eq_of_finset5_eq
        ⟨by omega, by omega, by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega⟩
        heq
      funext i
      fin_cases i
      · exact e0
      · change f₁ 1 = f₂ 1; omega
      · change f₁ 2 = f₂ 2; omega
      · change f₁ 3 = f₂ 3; omega
      · change f₁ 4 = f₂ 4; omega
      · change f₁ 5 = f₂ 5; omega
    · intro S hS
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
      let l := S.sort (· ≤ ·)
      have hlen : l.length = 5 := by rw [Finset.length_sort, hcard]
      have hsorted : l.Sorted (· < ·) := S.sort_sorted_lt
      have hmeml : ∀ x, x ∈ l ↔ x ∈ S := fun x => S.mem_sort (· ≤ ·)
      match l, hlen, hsorted, hmeml with
      | [a, b, c, d, e], _, hsorted, hmeml =>
        rw [List.Sorted, List.pairwise_cons] at hsorted
        have hab : a < b := hsorted.1 b (by simp)
        have hs1 := List.pairwise_cons.mp hsorted.2
        have hbc : b < c := hs1.1 c (by simp)
        have hs2 := List.pairwise_cons.mp hs1.2
        have hcd : c < d := hs2.1 d (by simp)
        have hs3 := List.pairwise_cons.mp hs2.2
        have hde : d < e := hs3.1 e (by simp)
        have haI := Finset.mem_Icc.mp (hsub ((hmeml a).mp (by simp)))
        have heI := Finset.mem_Icc.mp (hsub ((hmeml e).mp (by simp)))
        let f : Fin 6 → ℕ := fun i => match i with
          | 0 => a
          | 1 => b - a
          | 2 => c - b
          | 3 => d - c
          | 4 => e - d
          | 5 => 10 - e
        refine ⟨f, (h_sols f).mpr ⟨?_, ?_⟩, ?_⟩
        · intro i
          fin_cases i <;> dsimp only [f] <;> omega
        · rw [Fin.sum_univ_six]
          dsimp only [f]
          omega
        · ext x
          rw [← hmeml x]
          simp only [partialSums, f, Finset.mem_insert, Finset.mem_singleton,
            List.mem_cons, List.mem_nil_iff, or_false]
          constructor <;> omega
      | [], hlen, _, _
      | [_], hlen, _, _
      | [_, _], hlen, _, _
      | [_, _, _], hlen, _, _
      | [_, _, _, _], hlen, _, _
      | _ :: _ :: _ :: _ :: _ :: _ :: _, hlen, _, _ =>
        simp at hlen
  rw [hbij, Finset.card_powersetCard, Nat.card_Icc]
  decide
