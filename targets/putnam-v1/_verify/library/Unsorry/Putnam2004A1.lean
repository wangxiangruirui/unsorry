import Mathlib

open Nat Topology Filter
abbrev putnam_2004_a1_solution : Prop := True

private def diffD (attempts : ℕ → Fin 2) (k : ℕ) : ℤ :=
  5 * (∑ i : Fin k, ((attempts i).1 : ℤ)) - 4 * (k : ℤ)

private lemma diffD_succ (attempts : ℕ → Fin 2) (k : ℕ) :
    diffD attempts (k + 1) ≤ diffD attempts k + 1 := by
  unfold diffD
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc]
  have hle : ((attempts k).1 : ℤ) ≤ 1 := by
    have := (attempts k).2
    omega
  push_cast
  linarith

private lemma exists_diffD_zero (attempts : ℕ → Fin 2) :
    ∀ d a : ℕ, diffD attempts a < 0 → 0 < diffD attempts (a + d) →
      ∃ c : ℕ, a < c ∧ c < a + d ∧ diffD attempts c = 0
  | 0, a, ha, hb => by simp only [add_zero] at hb; linarith
  | d + 1, a, ha, hb => by
    by_cases h1 : diffD attempts (a + 1) < 0
    · obtain ⟨c, hc1, hc2, hcz⟩ := exists_diffD_zero attempts d (a + 1) h1 (by
        simpa [add_assoc, add_comm 1 d] using hb)
      exact ⟨c, by omega, by omega, hcz⟩
    · have hle : diffD attempts (a + 1) ≤ 0 := by
        have hstep := diffD_succ attempts a
        omega
      have h0 : diffD attempts (a + 1) = 0 := by omega
      have hd : 0 < d := by
        by_contra hd0
        have hdeq : d = 0 := by omega
        rw [hdeq] at hb
        linarith
      exact ⟨a + 1, by omega, by omega, h0⟩

theorem putnam_2004_a1 (S : (ℕ → Fin 2) → ℕ → ℝ)
  (hS : ∀ attempts, ∀ N ≥ 1, S attempts N = (∑ i : Fin N, (attempts i).1) / N) :
  (∀ attempts a b,
    (1 ≤ a ∧ a < b ∧ S attempts a < 0.8 ∧ S attempts b > 0.8) →
      (∃ c : ℕ, a < c ∧ c < b ∧ S attempts c = 0.8))
  ↔ putnam_2004_a1_solution := by
  simp only [putnam_2004_a1_solution, iff_true]
  intro attempts a b ⟨ha1, hab, hSa, hSb⟩
  have hS_iff_diff : ∀ N : ℕ, 1 ≤ N →
      (S attempts N * (5 * (N : ℝ)) - 4 * (N : ℝ)) = (diffD attempts N : ℝ) := by
    intro N hN
    rw [hS attempts N hN]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    unfold diffD
    push_cast
    field_simp [hN0]
  have hDa : diffD attempts a < 0 := by
    have h1 := hS_iff_diff a ha1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hlt : (diffD attempts a : ℝ) < 0 := by nlinarith
    exact_mod_cast hlt
  have hDb : 0 < diffD attempts b := by
    have h1 := hS_iff_diff b (by omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hgt : (0 : ℝ) < (diffD attempts b : ℝ) := by nlinarith
    exact_mod_cast hgt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  obtain ⟨c, hac, hcb, hDc⟩ := exists_diffD_zero attempts d a hDa hDb
  refine ⟨c, hac, hcb, ?_⟩
  have h1 := hS_iff_diff c (by omega)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hDcR : (diffD attempts c : ℝ) = 0 := by exact_mod_cast hDc
  nlinarith
