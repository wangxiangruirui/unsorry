import Mathlib

open Filter Topology Nat
abbrev putnam_1990_a5_solution : Prop := False

theorem putnam_1990_a5 :
  putnam_1990_a5_solution ↔
  (∀ n ≥ 1, ∀ A B : Matrix (Fin n) (Fin n) ℝ,
    A * B * A * B = 0 → B * A * B * A = 0) := by
  constructor
  · exact False.elim
  · intro h
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
      if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0
    have hABAB : A * B * A * B = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
    have hBABA : B * A * B * A = 0 := h 3 (by omega) A B hABAB
    have h02 := congrFun (congrFun hBABA 0) 2
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] at h02
