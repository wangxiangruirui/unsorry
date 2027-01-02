import Mathlib

open Nat Topology Filter

private def dblRec : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (n + 1) * dblRec n

private lemma dblRec_pos : ∀ n : ℕ, 0 < dblRec n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [dblRec]
    | 1 => simp [dblRec]
    | k + 2 =>
      simp only [dblRec]
      exact Nat.mul_pos (Nat.succ_pos k) (ih k (by omega))

private lemma dblRec_mul_succ : ∀ n : ℕ, dblRec n * dblRec (n + 1) = n ! := by
  intro n
  induction n with
  | zero => simp [dblRec]
  | succ n ih =>
    show dblRec (n + 1) * dblRec (n + 2) = (n + 1)!
    simp only [dblRec, Nat.factorial_succ]
    calc dblRec (n + 1) * ((n + 1) * dblRec n)
        = (n + 1) * (dblRec n * dblRec (n + 1)) := by ring
      _ = (n + 1) * n ! := by rw [ih]

theorem putnam_2004_a3 (u : ℕ → ℝ)
(hubase : u 0 = 1 ∧ u 1 = 1 ∧ u 2 = 1)
(hudet : ∀ n : ℕ, Matrix.det (fun i j : Fin 2 => u (n + i * 2 + j)) = (n)!)
: ∀ n : ℕ, ∃ m : ℤ, u n = m := by
  have hdet_eq : ∀ n : ℕ, u n * u (n + 3) - u (n + 1) * u (n + 2) = (n ! : ℝ) := by
    intro n
    have h := hudet n
    rw [Matrix.det_fin_two] at h
    simpa [Fin.val_zero, Fin.val_one] using h
  have hu_eq : ∀ n : ℕ, u n = (dblRec n : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp [dblRec, hubase.1]
      | 1 => simp [dblRec, hubase.2.1]
      | 2 => simp [dblRec, hubase.2.2]
      | k + 3 =>
        have h0 : u k = (dblRec k : ℝ) := ih k (by omega)
        have h1 : u (k + 1) = (dblRec (k + 1) : ℝ) := ih (k + 1) (by omega)
        have h2 : u (k + 2) = (dblRec (k + 2) : ℝ) := ih (k + 2) (by omega)
        have hd := hdet_eq k
        rw [h0, h1, h2] at hd
        have hnat : dblRec k * dblRec (k + 3) = dblRec (k + 1) * dblRec (k + 2) + k ! := by
          have h23 : dblRec (k + 3) = (k + 2) * dblRec (k + 1) := rfl
          have h12 : dblRec (k + 2) = (k + 1) * dblRec k := rfl
          rw [h23, h12]
          have hm := dblRec_mul_succ k
          calc dblRec k * ((k + 2) * dblRec (k + 1))
              = (k + 2) * (dblRec k * dblRec (k + 1)) := by ring
            _ = dblRec (k + 1) * ((k + 1) * dblRec k) + dblRec k * dblRec (k + 1) := by ring
            _ = dblRec (k + 1) * ((k + 1) * dblRec k) + k ! := by rw [hm]
        have hreal : (dblRec k : ℝ) * (dblRec (k + 3) : ℝ) =
            (dblRec (k + 1) : ℝ) * (dblRec (k + 2) : ℝ) + (k ! : ℝ) := by
          exact_mod_cast hnat
        have hmul : (dblRec k : ℝ) * u (k + 3) = (dblRec k : ℝ) * (dblRec (k + 3) : ℝ) := by
          linarith
        have hne : (dblRec k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dblRec_pos k).ne'
        exact mul_left_cancel₀ hne hmul
  intro n
  exact ⟨(dblRec n : ℤ), by rw [hu_eq n]; norm_cast⟩
