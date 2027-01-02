import Mathlib

open Nat

private lemma exists_max_pow_three {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, 3 ^ k ≤ n ∧ n < 3 ^ (k + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : n < 3
    · exact ⟨0, by omega, by simpa using h3⟩
    · obtain ⟨k, hk1, hk2⟩ := ih (n / 3) (by omega) (by omega)
      refine ⟨k + 1, ?_, ?_⟩
      · rw [pow_succ]; omega
      · rw [pow_succ]; omega

private lemma exists_antichain_nat : ∀ n : ℕ, 1 ≤ n →
    ∃ k : ℕ, ∃ a : Fin k → Fin 2 → ℕ,
      n = ∑ i : Fin k, 2 ^ (a i 0) * 3 ^ (a i 1) ∧
      ∀ i j : Fin k, i ≠ j → ¬ (2 ^ (a i 0) * 3 ^ (a i 1) ∣ 2 ^ (a j 0) * 3 ^ (a j 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases heven : 2 ∣ n
    · obtain ⟨m, rfl⟩ := heven
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < 2 * m := by omega
      obtain ⟨k, a, hsum, hanti⟩ := ih m hmlt hm1
      let a' : Fin k → Fin 2 → ℕ := fun i idx => if idx = 0 then a i 0 + 1 else a i 1
      refine ⟨k, a', ?_, ?_⟩
      · rw [hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [a', ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, pow_succ']
        ring
      · intro i j hij hdvd
        simp only [a', ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, pow_succ'] at hdvd
        have hdvd' : 2 * (2 ^ a i 0 * 3 ^ a i 1) ∣ 2 * (2 ^ a j 0 * 3 ^ a j 1) := by
          simpa [mul_assoc] using hdvd
        exact hanti i j hij ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd')
    · obtain ⟨t, ht_le, ht_lt⟩ := exists_max_pow_three hn
      by_cases heq : n = 3 ^ t
      · refine ⟨1, fun _ idx => if idx = 0 then 0 else t, ?_, ?_⟩
        · simp [heq]
        · intro i j hij
          exact absurd (Subsingleton.elim i j) hij
      · have hodd_pow : ¬ 2 ∣ 3 ^ t := by
          intro h2
          have := Nat.prime_two.dvd_of_dvd_pow h2
          omega
        have hsub_even : 2 ∣ (n - 3 ^ t) := by omega
        set m := (n - 3 ^ t) / 2
        have hm1 : 1 ≤ m := by omega
        have hmlt : m < n := by omega
        have hm_lt_pow : m < 3 ^ t := by
          rw [pow_succ] at ht_lt
          omega
        have hn_eq : n = 3 ^ t + 2 * m := by omega
        obtain ⟨k, a, hsum, hanti⟩ := ih m hmlt hm1
        let a' : Fin (k + 1) → Fin 2 → ℕ :=
          Fin.snoc (fun i idx => if idx = 0 then a i 0 + 1 else a i 1)
            (fun idx => if idx = 0 then 0 else t)
        refine ⟨k + 1, a', ?_, ?_⟩
        · rw [Fin.sum_univ_castSucc]
          have hlast : 2 ^ a' (Fin.last k) 0 * 3 ^ a' (Fin.last k) 1 = 3 ^ t := by
            simp [a', Fin.snoc_last]
          have hinit : (∑ i : Fin k, 2 ^ a' i.castSucc 0 * 3 ^ a' i.castSucc 1) = 2 * m := by
            rw [hsum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [a', Fin.snoc_castSucc, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, pow_succ']
            ring
          rw [hinit, hlast]
          omega
        · intro i j hij hdvd
          by_cases hi : i = Fin.last k
          · subst hi
            have hjlt : j.1 < k := by
              by_contra h
              exact hij (Fin.ext (by simp only [Fin.val_last]; omega)).symm
            let j' : Fin k := ⟨j.1, hjlt⟩
            have hjeq : j = j'.castSucc := Fin.ext rfl
            rw [hjeq] at hdvd
            simp only [a', Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte,
              show (1 : Fin 2) ≠ 0 by decide, pow_zero, one_mul] at hdvd
            have hcop : Nat.Coprime (3 ^ t) (2 ^ (a j' 0 + 1)) :=
              (show Nat.Coprime 3 2 by decide).pow _ _
            have h3dvd : 3 ^ t ∣ 3 ^ a j' 1 := hcop.dvd_of_dvd_mul_left hdvd
            have h3le : 3 ^ t ≤ 3 ^ a j' 1 := Nat.le_of_dvd (by positivity) h3dvd
            have hterm_le : 3 ^ a j' 1 ≤ m := by
              have h1 : 3 ^ a j' 1 ≤ 2 ^ a j' 0 * 3 ^ a j' 1 :=
                Nat.le_mul_of_pos_left _ (by positivity)
              have h2 : 2 ^ a j' 0 * 3 ^ a j' 1 ≤ ∑ r : Fin k, 2 ^ a r 0 * 3 ^ a r 1 :=
                Finset.single_le_sum (f := fun r : Fin k => 2 ^ a r 0 * 3 ^ a r 1)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j')
              omega
            omega
          · by_cases hj : j = Fin.last k
            · subst hj
              have hilt : i.1 < k := by
                by_contra h
                exact hi (Fin.ext (by simp only [Fin.val_last]; omega))
              let i' : Fin k := ⟨i.1, hilt⟩
              have hieq : i = i'.castSucc := Fin.ext rfl
              rw [hieq] at hdvd
              simp only [a', Fin.snoc_last, Fin.snoc_castSucc, ↓reduceIte,
                show (1 : Fin 2) ≠ 0 by decide, pow_zero, one_mul, pow_succ'] at hdvd
              have h2dvd : 2 ∣ 3 ^ t := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) hdvd
              exact hodd_pow h2dvd
            · have hilt : i.1 < k := by
                by_contra h
                exact hi (Fin.ext (by simp only [Fin.val_last]; omega))
              have hjlt : j.1 < k := by
                by_contra h
                exact hj (Fin.ext (by simp only [Fin.val_last]; omega))
              let i' : Fin k := ⟨i.1, hilt⟩
              let j' : Fin k := ⟨j.1, hjlt⟩
              have hieq : i = i'.castSucc := Fin.ext rfl
              have hjeq : j = j'.castSucc := Fin.ext rfl
              have hij' : i' ≠ j' := fun h => hij (by rw [hieq, hjeq, h])
              rw [hieq, hjeq] at hdvd
              simp only [a', Fin.snoc_castSucc, ↓reduceIte,
                show (1 : Fin 2) ≠ 0 by decide, pow_succ'] at hdvd
              have hdvd' : 2 * (2 ^ a i' 0 * 3 ^ a i' 1) ∣ 2 * (2 ^ a j' 0 * 3 ^ a j' 1) := by
                simpa [mul_assoc] using hdvd
              exact hanti i' j' hij' ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd')

theorem putnam_2005_a1 : ∀ n : ℤ, n > 0 → (∃ k : ℕ, ∃ a : Fin k → Fin 2 → ℕ, n = ∑ i : Fin k, 2^(a i 0)*3^(a i 1) ∧
(∀ i j : Fin k, i ≠ j → ¬(2^(a i 0)*3^(a i 1) ∣ 2^(a j 0)*3^(a j 1)))) := by
  intro n hn
  obtain ⟨k, a, hsum, hanti⟩ := exists_antichain_nat n.toNat (by omega)
  refine ⟨k, a, ?_, hanti⟩
  have hcast : ((n.toNat : ℕ) : ℤ) = ∑ i : Fin k, (2 : ℤ) ^ a i 0 * (3 : ℤ) ^ a i 1 := by
    exact_mod_cast hsum
  have hto : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hn)
  rw [← hto]
  exact hcast
