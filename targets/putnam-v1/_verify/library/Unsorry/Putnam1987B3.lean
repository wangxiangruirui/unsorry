import Mathlib

open MvPolynomial Real Nat

theorem putnam_1987_b3 (F : Type*) [Field F]
(hF : (1 : F) + 1 ≠ 0)
: {(x, y) : F × F | x ^ 2 + y ^ 2 = 1} = {(1, 0)} ∪ {((r ^ 2 - 1) / (r ^ 2 + 1), (2 * r) / (r ^ 2 + 1)) | r ∈ {r' : F | r' ^ 2 ≠ -1}} := by
  have h2 : (2 : F) ≠ 0 := by
    rw [← one_add_one_eq_two]
    exact hF
  ext ⟨x, y⟩
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hxy
    by_cases hx : x = 1
    · left
      subst hx
      have hy2 : y ^ 2 = 0 := by linear_combination hxy
      exact ⟨rfl, sq_eq_zero_iff.mp hy2⟩
    · right
      have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      have hcalc : (y / (1 - x)) ^ 2 + 1 = 2 / (1 - x) := by
        field_simp [h1mx]
        linear_combination hxy
      have hdenom : (y / (1 - x)) ^ 2 + 1 ≠ 0 := by
        rw [hcalc]
        exact div_ne_zero h2 h1mx
      refine ⟨y / (1 - x), fun hr => hdenom (by linear_combination hr), ?_, ?_⟩
      · rw [hcalc]
        field_simp [h1mx, h2]
        linear_combination hxy
      · rw [hcalc]
        field_simp [h1mx, h2]
  · rintro (⟨rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩)
    · ring
    · have hr1 : r ^ 2 + 1 ≠ 0 := fun h => hr (by linear_combination h)
      field_simp [hr1]
      ring
