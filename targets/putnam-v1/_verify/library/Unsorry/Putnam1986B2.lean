import Mathlib

open  Real Equiv
noncomputable abbrev putnam_1986_b2_solution : Finset (ℂ × ℂ × ℂ) := {(0, 0, 0), (0, -1, 1), (1, 0, -1), (-1, 1, 0)}

theorem putnam_1986_b2 : ({T : ℂ × ℂ × ℂ | ∃ x y z : ℂ, T = (x - y, y - z, z - x) ∧ x * (x - 1) + 2 * y * z = y * (y - 1) + 2 * z * x ∧ y * (y - 1) + 2 * z * x = z * (z - 1) + 2 * x * y} = putnam_1986_b2_solution) := by
  ext ⟨u, v, w⟩
  simp only [Set.mem_setOf_eq, Finset.mem_coe, putnam_1986_b2_solution, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, z, ⟨rfl, rfl, rfl⟩, h1, h2⟩
    have hu : (x - y) * ((x - y) + 2 * (y - z) - 1) = 0 := by linear_combination h1
    have hv : (y - z) * ((y - z) + 2 * (z - x) - 1) = 0 := by linear_combination h2
    have hw : (z - x) * ((z - x) + 2 * (x - y) - 1) = 0 := by linear_combination -h1 - h2
    rcases mul_eq_zero.mp hu with hu0 | hu1
    · rcases mul_eq_zero.mp hv with hv0 | hv1
      · left; exact ⟨hu0, hv0, by linear_combination -hu0 - hv0⟩
      · right; left; exact ⟨hu0, by linear_combination -hv1 - 2 * hu0, by linear_combination hv1 + hu0⟩
    · rcases mul_eq_zero.mp hv with hv0 | hv1
      · right; right; left; exact ⟨by linear_combination hu1 - 2 * hv0, hv0, by linear_combination hv0 - hu1⟩
      · rcases mul_eq_zero.mp hw with hw0 | hw1
        · right; right; right
          exact ⟨by linear_combination -hu1 - 2 * hw0, by linear_combination hu1 + hw0, hw0⟩
        · exfalso
          have h3 : (3 : ℂ) = 0 := by linear_combination -hu1 - hv1 - hw1
          norm_num at h3
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨0, 0, 0, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num⟩
