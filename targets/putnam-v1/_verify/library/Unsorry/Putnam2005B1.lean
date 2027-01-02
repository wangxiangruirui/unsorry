import Mathlib

open Nat Set
noncomputable abbrev putnam_2005_b1_solution : MvPolynomial (Fin 2) ℝ := (MvPolynomial.X 1 - 2 * MvPolynomial.X 0) * (MvPolynomial.X 1 - 2 * MvPolynomial.X 0 - 1)

theorem putnam_2005_b1 : putnam_2005_b1_solution ≠ 0 ∧ ∀ a : ℝ, MvPolynomial.eval (fun n : Fin 2 => if (n = 0) then (Int.floor a : ℝ) else (Int.floor (2 * a))) putnam_2005_b1_solution = 0 := by
  constructor
  · intro h0
    have heval := congrArg (MvPolynomial.eval (fun n : Fin 2 => if n = 0 then (0 : ℝ) else 2)) h0
    simp [putnam_2005_b1_solution] at heval
    norm_num at heval
  · intro a
    simp only [putnam_2005_b1_solution, map_mul, map_sub, map_one, map_ofNat, MvPolynomial.eval_X,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    have h1 : (Int.floor a : ℝ) ≤ a := Int.floor_le a
    have h2 : a < (Int.floor a : ℝ) + 1 := Int.lt_floor_add_one a
    have h3 : (Int.floor (2 * a) : ℝ) ≤ 2 * a := Int.floor_le (2 * a)
    have h4 : 2 * a < (Int.floor (2 * a) : ℝ) + 1 := Int.lt_floor_add_one (2 * a)
    have hlo : 2 * Int.floor a ≤ Int.floor (2 * a) := by
      have : ((2 * Int.floor a : ℤ) : ℝ) < ((Int.floor (2 * a) + 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have : 2 * Int.floor a < Int.floor (2 * a) + 1 := by exact_mod_cast this
      omega
    have hhi : Int.floor (2 * a) ≤ 2 * Int.floor a + 1 := by
      have : ((Int.floor (2 * a) : ℤ) : ℝ) < ((2 * Int.floor a + 2 : ℤ) : ℝ) := by
        push_cast; linarith
      have : Int.floor (2 * a) < 2 * Int.floor a + 2 := by exact_mod_cast this
      omega
    have hcases : Int.floor (2 * a) = 2 * Int.floor a ∨
        Int.floor (2 * a) = 2 * Int.floor a + 1 := by omega
    rcases hcases with hc | hc
    · rw [hc]; push_cast; ring
    · rw [hc]; push_cast; ring
