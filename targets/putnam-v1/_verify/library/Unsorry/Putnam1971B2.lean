import Mathlib

open Set MvPolynomial
abbrev putnam_1971_b2_solution : Set (ℝ → ℝ) := {fun x : ℝ => (x^3 - x^2 - 1)/(2 * x * (x - 1))}

theorem putnam_1971_b2 (S : Set ℝ)
(hS : S = univ \ {0, 1})
(P : (ℝ → ℝ) → Prop)
(hP : P = fun (F : ℝ → ℝ) => ∀ x ∈ S, F x + F ((x - 1)/x) = 1 + x)
: (∀ F ∈ putnam_1971_b2_solution, P F) ∧ ∀ f : ℝ → ℝ, P f → ∃ F ∈ putnam_1971_b2_solution, (∀ x ∈ S, f x = F x) := by
  subst hS hP
  have hmem : ∀ x ∈ (univ : Set ℝ) \ {0, 1}, x ≠ 0 ∧ x ≠ 1 := by
    intro x hx
    simp only [mem_diff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and, not_or] at hx
    exact hx
  constructor
  · intro F hF x hx
    rw [putnam_1971_b2_solution, mem_singleton_iff] at hF
    subst hF
    obtain ⟨hx0, hx1⟩ := hmem x hx
    have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have hg1 : (x - 1) / x - 1 ≠ 0 := by
      have : (x - 1) / x - 1 = -1 / x := by field_simp; ring
      rw [this]
      exact div_ne_zero (by norm_num) hx0
    field_simp
    ring
  · intro f hf
    refine ⟨fun x => (x ^ 3 - x ^ 2 - 1) / (2 * x * (x - 1)), rfl, ?_⟩
    intro x hx
    obtain ⟨hx0, hx1⟩ := hmem x hx
    have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have hgx_mem : (x - 1) / x ∈ (univ : Set ℝ) \ {0, 1} := by
      simp only [mem_diff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and, not_or]
      refine ⟨div_ne_zero hx1' hx0, ?_⟩
      intro heq
      have : x - 1 = x := by
        calc x - 1 = (x - 1) / x * x := by field_simp
          _ = 1 * x := by rw [heq]
          _ = x := one_mul x
      linarith
    have hggx_eq : ((x - 1) / x - 1) / ((x - 1) / x) = 1 / (1 - x) := by
      field_simp
      ring
    have hggx_mem : 1 / (1 - x) ∈ (univ : Set ℝ) \ {0, 1} := by
      simp only [mem_diff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and, not_or]
      refine ⟨div_ne_zero one_ne_zero h1x, ?_⟩
      intro heq
      have : (1 : ℝ) = 1 - x := by
        calc (1 : ℝ) = 1 / (1 - x) * (1 - x) := by field_simp
          _ = 1 * (1 - x) := by rw [heq]
          _ = 1 - x := one_mul _
      exact hx0 (by linarith)
    have hgggx_eq : (1 / (1 - x) - 1) / (1 / (1 - x)) = x := by
      field_simp
      ring
    have h1 : f x + f ((x - 1) / x) = 1 + x := hf x hx
    have h2 : f ((x - 1) / x) + f (1 / (1 - x)) = 1 + (x - 1) / x := by
      have := hf ((x - 1) / x) hgx_mem
      rwa [hggx_eq] at this
    have h3 : f (1 / (1 - x)) + f x = 1 + 1 / (1 - x) := by
      have := hf (1 / (1 - x)) hggx_mem
      rwa [hgggx_eq] at this
    have hcomb : 2 * f x = 1 + x + 1 / (1 - x) - (x - 1) / x := by linarith
    have halg : 1 + x + 1 / (1 - x) - (x - 1) / x = 2 * ((x ^ 3 - x ^ 2 - 1) / (2 * x * (x - 1))) := by
      field_simp
      ring
    linarith
