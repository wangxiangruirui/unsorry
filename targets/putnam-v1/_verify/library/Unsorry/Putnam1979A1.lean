import Mathlib

abbrev putnam_1979_a1_solution : Multiset ℕ := Multiset.replicate 659 3 + {2}

theorem putnam_1979_a1 (P : Multiset ℕ → Prop)
    (hP : ∀ a, P a ↔ Multiset.card a > 0 ∧ (∀ i ∈ a, i > 0) ∧ a.sum = 1979) :
    P putnam_1979_a1_solution ∧ ∀ a : Multiset ℕ, P a → putnam_1979_a1_solution.prod ≥ a.prod := by
  constructor
  · rw [hP]
    refine ⟨?_, ?_, ?_⟩
    · simp only [putnam_1979_a1_solution, Multiset.card_add, Multiset.card_replicate,
        Multiset.card_singleton]
      norm_num
    · intro i hi
      simp only [putnam_1979_a1_solution, Multiset.mem_add, Multiset.mem_replicate,
        Multiset.mem_singleton] at hi
      rcases hi with ⟨_, rfl⟩ | rfl <;> omega
    · simp only [putnam_1979_a1_solution, Multiset.sum_add, Multiset.sum_replicate,
        Multiset.sum_singleton, smul_eq_mul]
  · intro a ha
    have hsum : a.sum = 1979 := ((hP a).mp ha).2.2
    have hstep : ∀ x : ℕ, 3 ≤ x → (x + 1) ^ 3 ≤ 3 * x ^ 3 := by
      intro x hx
      have hx2 : 3 * x ≤ x * x := Nat.mul_le_mul_right x hx
      have hx3 : 3 * (x * x) ≤ x * (x * x) := Nat.mul_le_mul_right (x * x) hx
      nlinarith
    have hle : ∀ x : ℕ, x ^ 3 ≤ 3 ^ x := by
      intro x
      induction x with
      | zero => norm_num
      | succ n ih =>
        match n with
        | 0 => norm_num
        | 1 => norm_num
        | 2 => norm_num
        | m + 3 =>
          calc (m + 3 + 1) ^ 3 ≤ 3 * (m + 3) ^ 3 := hstep (m + 3) (by omega)
            _ ≤ 3 * 3 ^ (m + 3) := Nat.mul_le_mul_left 3 ih
            _ = 3 ^ (m + 3 + 1) := by ring
    have hne3 : ∀ x : ℕ, x ≠ 3 → 9 * x ^ 3 ≤ 8 * 3 ^ x := by
      intro x hx
      match x with
      | 0 => norm_num
      | 1 => norm_num
      | 2 => norm_num
      | 3 => exact absurd rfl hx
      | m + 4 =>
        clear hx
        induction m with
        | zero => norm_num
        | succ k ih =>
          calc 9 * (k + 1 + 4) ^ 3 = 9 * (k + 4 + 1) ^ 3 := by ring
            _ ≤ 9 * (3 * (k + 4) ^ 3) := Nat.mul_le_mul_left 9 (hstep (k + 4) (by omega))
            _ = 3 * (9 * (k + 4) ^ 3) := by ring
            _ ≤ 3 * (8 * 3 ^ (k + 4)) := Nat.mul_le_mul_left 3 ih
            _ = 8 * 3 ^ (k + 1 + 4) := by ring
    have hprod_le : ∀ b : Multiset ℕ, b.prod ^ 3 ≤ 3 ^ b.sum := by
      intro b
      induction b using Multiset.induction_on with
      | empty => norm_num
      | cons x s ih =>
        rw [Multiset.prod_cons, Multiset.sum_cons, mul_pow, pow_add]
        exact Nat.mul_le_mul (hle x) ih
    have hex : ∃ x ∈ a, x ≠ 3 := by
      by_contra hall
      push_neg at hall
      have hdvd : ∀ s : Multiset ℕ, (∀ x ∈ s, x = 3) → 3 ∣ s.sum := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons x t ih =>
          rw [Multiset.sum_cons, hs x (Multiset.mem_cons_self x t)]
          exact dvd_add dvd_rfl (ih fun y hy => hs y (Multiset.mem_cons_of_mem hy))
      have h3 : 3 ∣ 1979 := hsum ▸ hdvd a hall
      omega
    obtain ⟨x, hx, hx3⟩ := hex
    obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem hx
    have h9 : 9 * (x ::ₘ b).prod ^ 3 ≤ 8 * 3 ^ (x ::ₘ b).sum := by
      rw [Multiset.prod_cons, Multiset.sum_cons, mul_pow, pow_add]
      calc 9 * (x ^ 3 * b.prod ^ 3) = (9 * x ^ 3) * b.prod ^ 3 := by ring
        _ ≤ (8 * 3 ^ x) * 3 ^ b.sum := Nat.mul_le_mul (hne3 x hx3) (hprod_le b)
        _ = 8 * (3 ^ x * 3 ^ b.sum) := by ring
    rw [hsum] at h9
    have hsol_prod : putnam_1979_a1_solution.prod = 3 ^ 659 * 2 := by
      simp only [putnam_1979_a1_solution, Multiset.prod_add, Multiset.prod_replicate,
        Multiset.prod_singleton]
    have htarget : 8 * 3 ^ 1979 = 9 * (3 ^ 659 * 2) ^ 3 := by
      have hpow : 3 ^ 1979 = 9 * (3 ^ 659) ^ 3 := by
        rw [← pow_mul, show (9 : ℕ) = 3 ^ 2 from rfl, ← pow_add]
      rw [hpow, mul_pow]
      generalize 3 ^ 659 = t
      ring
    rw [htarget] at h9
    have hcube_le : (x ::ₘ b).prod ^ 3 ≤ (3 ^ 659 * 2) ^ 3 :=
      Nat.le_of_mul_le_mul_left h9 (by norm_num)
    rw [ge_iff_le, hsol_prod]
    by_contra hlt
    push_neg at hlt
    have : (3 ^ 659 * 2) ^ 3 < (x ::ₘ b).prod ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
    omega
