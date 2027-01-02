import Mathlib

open Filter Topology Nat
abbrev putnam_1990_a1_solution : (ℕ → ℤ) × (ℕ → ℤ) := (fun n : ℕ => (n)!, fun n : ℕ => 2 ^ n)

theorem putnam_1990_a1 (T : ℕ → ℤ)
    (hT012 : T 0 = 2 ∧ T 1 = 3 ∧ T 2 = 6)
    (hTn : ∀ n, T (n + 3) = (n + 7) * T (n + 2) - 4 * (n + 3) * T (n + 1) + (4 * n + 4) * T n) :
    T = putnam_1990_a1_solution.1 + putnam_1990_a1_solution.2 := by
  have hmain : ∀ n : ℕ, T n = (n ! : ℤ) + 2 ^ n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => simp [hT012.1]
      | 1 => norm_num [hT012.2.1]
      | 2 => norm_num [hT012.2.2]
      | k + 3 =>
        have h0 := ih k (by omega)
        have h1 := ih (k + 1) (by omega)
        have h2 := ih (k + 2) (by omega)
        rw [hTn k, h0, h1, h2]
        have hf1 : ((k + 1)! : ℤ) = ((k : ℤ) + 1) * (k ! : ℤ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hf2 : ((k + 2)! : ℤ) = ((k : ℤ) + 2) * ((k : ℤ) + 1) * (k ! : ℤ) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
        have hf3 : ((k + 3)! : ℤ) = ((k : ℤ) + 3) * ((k : ℤ) + 2) * ((k : ℤ) + 1) * (k ! : ℤ) := by
          rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
        rw [hf1, hf2, hf3]
        ring
  funext n
  exact hmain n
