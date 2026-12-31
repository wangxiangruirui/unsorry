import Mathlib

open Topology Filter

theorem putnam_1992_a1 (f : ℤ → ℤ) :
  (f = fun n ↦ 1 - n) ↔
  (∀ n : ℤ, f (f n) = n) ∧ (∀ n : ℤ, f (f (n + 2) + 2) = n) ∧ (f 0 = 1) := by
  constructor
  · rintro rfl
    exact ⟨fun n => by dsimp only; omega, fun n => by dsimp only; omega, by dsimp only; omega⟩
  · rintro ⟨h1, h2, h3⟩
    have hf1 : f 1 = 0 := by
      rw [← h3]
      exact h1 0
    have hshift : ∀ n : ℤ, f (n + 2) = f n - 2 := by
      intro n
      have h := congrArg f (h2 n)
      rw [h1 (f (n + 2) + 2)] at h
      omega
    have hpos : ∀ m : ℕ, f (2 * (m : ℤ)) = 1 - 2 * (m : ℤ) ∧
        f (2 * (m : ℤ) + 1) = -(2 * (m : ℤ)) := by
      intro m
      induction m with
      | zero =>
        norm_num
        exact ⟨h3, hf1⟩
      | succ m ih =>
        push_cast
        have hA : f (2 * (m : ℤ) + 2) = f (2 * (m : ℤ)) - 2 := hshift (2 * (m : ℤ))
        have hB : f (2 * (m : ℤ) + 1 + 2) = f (2 * (m : ℤ) + 1) - 2 := hshift (2 * (m : ℤ) + 1)
        have hAe : 2 * ((m : ℤ) + 1) = 2 * (m : ℤ) + 2 := by ring
        have hBe : 2 * (m : ℤ) + 2 + 1 = 2 * (m : ℤ) + 1 + 2 := by ring
        rw [hAe, hBe]
        omega
    have hneg : ∀ m : ℕ, f (-(2 * (m : ℤ))) = 1 + 2 * (m : ℤ) ∧
        f (-(2 * (m : ℤ)) + 1) = 2 * (m : ℤ) := by
      intro m
      induction m with
      | zero =>
        norm_num
        exact ⟨h3, hf1⟩
      | succ m ih =>
        push_cast
        have hA := hshift (-(2 * ((m : ℤ) + 1)))
        have hB := hshift (-(2 * ((m : ℤ) + 1)) + 1)
        have hAe : -(2 * ((m : ℤ) + 1)) + 2 = -(2 * (m : ℤ)) := by ring
        have hBe : -(2 * ((m : ℤ) + 1)) + 1 + 2 = -(2 * (m : ℤ)) + 1 := by ring
        rw [hAe] at hA
        rw [hBe] at hB
        omega
    funext n
    by_cases hn : 0 ≤ n
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = n / 2 :=
        ⟨(n / 2).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hcases : n = 2 * (m : ℤ) ∨ n = 2 * (m : ℤ) + 1 := by omega
      have ⟨ha, hb⟩ := hpos m
      rcases hcases with h | h <;> rw [h] <;> omega
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = (-n + 1) / 2 :=
        ⟨((-n + 1) / 2).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hcases : n = -(2 * (m : ℤ)) ∨ n = -(2 * (m : ℤ)) + 1 := by omega
      have ⟨ha, hb⟩ := hneg m
      rcases hcases with h | h <;> rw [h] <;> omega
