import Mathlib

open Set
abbrev putnam_1971_a2_solution : Set (Polynomial ℝ) := {Polynomial.X}

theorem putnam_1971_a2 (P : Polynomial ℝ) :
    (P.eval 0 = 0 ∧ (∀ x : ℝ, P.eval (x^2 + 1) = (P.eval x)^2 + 1)) ↔ P ∈ putnam_1971_a2_solution := by
  constructor
  · rintro ⟨h0, hrec⟩
    let a : ℕ → ℝ := Nat.rec 0 (fun _ prev => prev ^ 2 + 1)
    have ha_step : ∀ n : ℕ, a n < a (n + 1) := by
      intro n
      change a n < (a n) ^ 2 + 1
      nlinarith [sq_nonneg (a n - 1 / 2)]
    have ha_strict : StrictMono a := strictMono_nat_of_lt_succ ha_step
    have ha_fix : ∀ n : ℕ, P.eval (a n) = a n := by
      intro n
      induction n with
      | zero => exact h0
      | succ n ih =>
        change P.eval ((a n) ^ 2 + 1) = (a n) ^ 2 + 1
        rw [hrec (a n), ih]
    set Q : Polynomial ℝ := P - Polynomial.X
    have hQ_zero : Q = 0 := by
      by_contra hQ_ne
      let S : Finset ℝ := (Finset.range (Q.natDegree + 1)).image a
      have hS_card : S.card = Q.natDegree + 1 := by
        rw [Finset.card_image_of_injective _ ha_strict.injective, Finset.card_range]
      have hS_sub : S ⊆ Q.roots.toFinset := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_X, ha_fix n, sub_self]
      have hle1 : S.card ≤ Q.roots.toFinset.card := Finset.card_le_card hS_sub
      have hle2 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
      have hle3 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
      omega
    have hPX : P = Polynomial.X := sub_eq_zero.mp hQ_zero
    exact Set.mem_singleton_iff.mpr hPX
  · intro hP
    rw [putnam_1971_a2_solution, Set.mem_singleton_iff] at hP
    subst hP
    exact ⟨by simp, fun x => by simp⟩
