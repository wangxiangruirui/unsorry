import Mathlib

open MvPolynomial

theorem putnam_1976_a2 (P Q : MvPolynomial (Fin 2) ℤ)
    (hP : P = X 0 ^ 2 * X 1 + X 0 * X 1 ^ 2)
    (hQ : Q = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2)
    (F G : ℕ → MvPolynomial (Fin 2) ℤ)
    (hF : ∀ n, F n = (X 0 + X 1) ^ n - X 0 ^ n - X 1 ^ n)
    (hG : ∀ n, G n = (X 0 + X 1) ^ n + X 0 ^ n + X 1 ^ n)
    (n : ℕ)
    (hn : 0 < n) :
    ∃ A : MvPolynomial (Fin 2) ℤ,
      F n = aeval ![P, Q] A ∨
      G n = aeval ![P, Q] A := by
  let _ := hn
  let S : ℕ → MvPolynomial (Fin 2) ℤ := fun k => X 0 ^ k + X 1 ^ k + (-(X 0 + X 1)) ^ k
  have hcube : ∀ u : MvPolynomial (Fin 2) ℤ, u ^ 3 = Q * u - P →
      ∀ k : ℕ, u ^ (k + 3) = Q * u ^ (k + 1) - P * u ^ k := by
    intro u hu k
    calc u ^ (k + 3) = u ^ 3 * u ^ k := by ring
      _ = (Q * u - P) * u ^ k := by rw [hu]
      _ = Q * u ^ (k + 1) - P * u ^ k := by ring
  have hX0 : (X 0 : MvPolynomial (Fin 2) ℤ) ^ 3 = Q * X 0 - P := by rw [hP, hQ]; ring
  have hX1 : (X 1 : MvPolynomial (Fin 2) ℤ) ^ 3 = Q * X 1 - P := by rw [hP, hQ]; ring
  have hX01 : (-(X 0 + X 1) : MvPolynomial (Fin 2) ℤ) ^ 3 = Q * (-(X 0 + X 1)) - P := by
    rw [hP, hQ]; ring
  have hrec : ∀ k : ℕ, S (k + 3) = Q * S (k + 1) - P * S k := by
    intro k
    dsimp only [S]
    rw [hcube _ hX0 k, hcube _ hX1 k, hcube _ hX01 k]
    ring
  have hS : ∀ k : ℕ, ∃ A : MvPolynomial (Fin 2) ℤ, S k = aeval ![P, Q] A := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 =>
        refine ⟨3, ?_⟩
        rw [map_ofNat]
        dsimp only [S]
        simp only [pow_zero]
        ring
      | 1 =>
        refine ⟨0, ?_⟩
        rw [map_zero]
        dsimp only [S]
        simp only [pow_one]
        ring
      | 2 =>
        refine ⟨2 * X 1, ?_⟩
        rw [map_mul, map_ofNat, aeval_X]
        dsimp only [S]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hQ]
        ring
      | m + 3 =>
        obtain ⟨A1, hA1⟩ := ih (m + 1) (by omega)
        obtain ⟨A0, hA0⟩ := ih m (by omega)
        refine ⟨X 1 * A1 - X 0 * A0, ?_⟩
        rw [hrec m, hA1, hA0]
        simp
  obtain ⟨A, hA⟩ := hS n
  rcases Nat.even_or_odd n with heven | hodd
  · refine ⟨A, Or.inr ?_⟩
    rw [hG n, ← hA]
    dsimp only [S]
    rw [heven.neg_pow]
    ring
  · refine ⟨-A, Or.inl ?_⟩
    rw [hF n, map_neg, ← hA]
    dsimp only [S]
    rw [hodd.neg_pow]
    ring
