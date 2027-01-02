import Mathlib

open Filter Topology
abbrev putnam_1991_b1_solution : Set ℤ := {A : ℤ | ∃ x > 0, A = x ^ 2}

theorem putnam_1991_b1 (m S : ℤ → ℤ)
  (A : ℤ)
  (a : ℕ → ℤ)
  (hm : ∀ n, 0 ≤ n → (m n) ^ 2 ≤ n ∧ (∀ m' : ℤ, m' ^ 2 ≤ n → m' ≤ m n))
  (hS : ∀ n, 0 ≤ n → S n = n - (m n) ^ 2)
  (ha : a 0 = A ∧ (∀ k, a (k + 1) = a k + S (a k)))
  (hA : A > 0) :
  (∃ (K : ℕ) (c : ℕ), ∀ k ≥ K, a k = c) ↔ A ∈ putnam_1991_b1_solution := by
  have hm_nonneg : ∀ n, 0 ≤ n → 0 ≤ m n := fun n hn =>
    (hm n hn).2 0 (by simpa using hn)
  have hS_nonneg : ∀ n, 0 ≤ n → 0 ≤ S n := fun n hn => by
    rw [hS n hn]; linarith [(hm n hn).1]
  have hm_upper : ∀ n, 0 ≤ n → n < (m n + 1) ^ 2 := fun n hn => by
    by_contra h
    push_neg at h
    have hle := (hm n hn).2 (m n + 1) h
    linarith
  have ha_pos : ∀ k : ℕ, 0 < a k := by
    intro k
    induction k with
    | zero => rw [ha.1]; exact hA
    | succ k ih => rw [ha.2 k]; linarith [hS_nonneg (a k) (le_of_lt ih)]
  constructor
  · rintro ⟨K, c, hKc⟩
    have hSK : S (a K) = 0 := by
      have h1 := hKc K le_rfl
      have h2 := hKc (K + 1) (Nat.le_succ K)
      have h3 := ha.2 K
      linarith
    have hstep : ∀ n : ℤ, 0 < n → S n ≠ 0 → S (n + S n) ≠ 0 := by
      intro n hn hSn_ne hnext
      set r := m n
      have hr_nn : 0 ≤ r := hm_nonneg n (le_of_lt hn)
      have hSn_eq : S n = n - r ^ 2 := hS n (le_of_lt hn)
      have hSn_pos : 0 < S n := lt_of_le_of_ne (hS_nonneg n (le_of_lt hn)) (Ne.symm hSn_ne)
      have hSn_ub : S n ≤ 2 * r := by
        have hlt := hm_upper n (le_of_lt hn)
        nlinarith
      have hnext_nn : 0 ≤ n + S n := by linarith
      set s := m (n + S n)
      have hs_nn : 0 ≤ s := hm_nonneg (n + S n) hnext_nn
      have hnext_sq : n + S n = s ^ 2 := by
        have := hS (n + S n) hnext_nn
        linarith
      have hr2_lt : r ^ 2 < s ^ 2 := by linarith
      have hs2_lt : s ^ 2 < (r + 2) ^ 2 := by nlinarith
      have hr_lt_s : r < s := by nlinarith
      have hs_lt_r2 : s < r + 2 := by nlinarith
      have hs_eq : s = r + 1 := by omega
      rw [hs_eq] at hnext_sq
      have h2Sn : 2 * S n = 2 * r + 1 := by nlinarith
      omega
    have hSA : S A = 0 := by
      by_contra hne
      have hall : ∀ k : ℕ, S (a k) ≠ 0 := by
        intro k
        induction k with
        | zero => rw [ha.1]; exact hne
        | succ k ih => rw [ha.2 k]; exact hstep (a k) (ha_pos k) ih
      exact hall K hSK
    have hA_eq : A = (m A) ^ 2 := by
      have := hS A (le_of_lt hA); linarith
    have hmA_pos : 0 < m A := by
      have hnn := hm_nonneg A (le_of_lt hA)
      by_contra hle
      have h0 : m A = 0 := by omega
      rw [h0] at hA_eq
      linarith
    exact ⟨m A, hmA_pos, hA_eq⟩
  · rintro ⟨x, hx_pos, hAx⟩
    have hmA : m A = x := by
      have h1 : x ≤ m A := (hm A (le_of_lt hA)).2 x (by linarith [hAx])
      have h2 : (m A) ^ 2 ≤ x ^ 2 := by linarith [(hm A (le_of_lt hA)).1, hAx]
      have hnn := hm_nonneg A (le_of_lt hA)
      nlinarith
    have hSA : S A = 0 := by rw [hS A (le_of_lt hA), hmA, hAx]; ring
    have hak : ∀ k : ℕ, a k = A := by
      intro k
      induction k with
      | zero => exact ha.1
      | succ k ih => rw [ha.2 k, ih, hSA, add_zero]
    refine ⟨0, A.toNat, fun k _ => ?_⟩
    rw [hak k]
    exact (Int.toNat_of_nonneg (le_of_lt hA)).symm
