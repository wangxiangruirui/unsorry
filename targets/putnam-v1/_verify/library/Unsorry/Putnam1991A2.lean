import Mathlib

open Filter Topology
abbrev putnam_1991_a2_solution : Prop := False

theorem putnam_1991_a2 (n : ℕ) (hn : 1 ≤ n) :
  putnam_1991_a2_solution ↔ (∃ A B : Matrix (Fin n) (Fin n) ℝ,
    A ≠ B ∧ A ^ 3 = B ^ 3 ∧
    A ^ 2 * B = B ^ 2 * A ∧
    Nonempty (Invertible (A ^ 2 + B ^ 2))) := by
  have _ := hn
  simp only [putnam_1991_a2_solution, false_iff, not_exists, not_and]
  rintro A B hne h3 h21 ⟨hinv⟩
  letI := hinv
  have hprod : (A ^ 2 + B ^ 2) * (A - B) = 0 := by
    have hpow3 : ∀ M : Matrix (Fin n) (Fin n) ℝ, M ^ 3 = M ^ 2 * M := fun M => pow_succ M 2
    rw [add_mul, mul_sub, mul_sub, ← hpow3 A, ← hpow3 B, h3, h21]
    abel
  have h0 : A - B = 0 := by
    calc A - B = 1 * (A - B) := (one_mul _).symm
      _ = (⅟(A ^ 2 + B ^ 2) * (A ^ 2 + B ^ 2)) * (A - B) := by rw [invOf_mul_self]
      _ = ⅟(A ^ 2 + B ^ 2) * ((A ^ 2 + B ^ 2) * (A - B)) := by rw [Matrix.mul_assoc]
      _ = ⅟(A ^ 2 + B ^ 2) * 0 := by rw [hprod]
      _ = 0 := mul_zero _
  exact hne (sub_eq_zero.mp h0)
