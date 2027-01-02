import Mathlib

abbrev putnam_2007_a1_solution : Set ℝ := {2 / 3, 3 / 2, (13 + √601) / 12, (13 - √601) / 12}

private lemma deriv_quad (α t : ℝ) :
    deriv (fun s : ℝ => α * s ^ 2 + α * s + 1 / 24) t = 2 * α * t + α := by
  have hd : HasDerivAt (fun s : ℝ => α * s ^ 2 + α * s + 1 / 24) (2 * α * t + α) t := by
    have h1 : HasDerivAt (fun s : ℝ => α * s ^ 2) (α * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul α
    have h2 : HasDerivAt (fun s : ℝ => α * s) (α * 1) t :=
      (hasDerivAt_id t).const_mul α
    have h3 : HasDerivAt (fun _ : ℝ => (1 : ℝ) / 24) 0 t := hasDerivAt_const t _
    convert (h1.add h2).add h3 using 1
    ring
  exact hd.deriv

theorem putnam_2007_a1 (P : (ℝ → ℝ) → Prop)
    (P_def : ∀ f, P f ↔ ∃ x y, f x = y ∧ f y = x ∧ deriv f x * deriv f y = 1)
    (α : ℝ) :
    P (fun t ↦ α * t ^ 2 + α * t + 1 / 24) ↔ α ∈ putnam_2007_a1_solution := by
  rw [P_def, putnam_2007_a1_solution]
  simp only [deriv_quad, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hsq601 : (√601) ^ 2 = 601 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨x, y, hfx, hfy, hder⟩
    have hα0 : α ≠ 0 := by
      intro h0
      rw [h0] at hder
      norm_num at hder
    have hxy : x = y := by
      by_contra hne
      have hsub : (x - y) * (α * (x + y + 1) + 1) = 0 := by nlinarith
      have hlin : α * (x + y + 1) + 1 = 0 := by
        rcases mul_eq_zero.mp hsub with h1 | h2
        · exact absurd (sub_eq_zero.mp h1) hne
        · exact h2
      have hsq : α ^ 2 * (x - y) ^ 2 = 0 := by nlinarith
      have : (α * (x - y)) ^ 2 = 0 := by nlinarith
      have : α * (x - y) = 0 := sq_eq_zero_iff.mp this
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hα0 h1
      · exact hne (sub_eq_zero.mp h2)
    subst hxy
    have hpm : (2 * α * x + α) = 1 ∨ (2 * α * x + α) = -1 := by
      have : (2 * α * x + α - 1) * (2 * α * x + α + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hpm with hp | hm
    · have hquad : (3 * α - 2) * (2 * α - 3) = 0 := by
        have hx : 2 * α * x = 1 - α := by linarith
        have h4 : 4 * α * (α * x ^ 2 + α * x + 1 / 24) = 4 * α * x := by rw [hfx]
        nlinarith
      rcases mul_eq_zero.mp hquad with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · have hquad : 6 * α ^ 2 - 13 * α - 18 = 0 := by
        have hx : 2 * α * x = -1 - α := by linarith
        have h4 : 4 * α * (α * x ^ 2 + α * x + 1 / 24) = 4 * α * x := by rw [hfx]
        nlinarith
      have hfac : (12 * α - 13 - √601) * (12 * α - 13 + √601) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num⟩
    · refine ⟨-1 / 6, -1 / 6, by norm_num, by norm_num, by norm_num⟩
    · refine ⟨(-1 - (13 + √601) / 12) / (2 * ((13 + √601) / 12)),
        (-1 - (13 + √601) / 12) / (2 * ((13 + √601) / 12)), ?_, ?_, ?_⟩
      · have hne : (13 + √601 : ℝ) ≠ 0 := by positivity
        field_simp [hne]
        nlinarith [hsq601]
      · have hne : (13 + √601 : ℝ) ≠ 0 := by positivity
        field_simp [hne]
        nlinarith [hsq601]
      · have hne : (13 + √601 : ℝ) ≠ 0 := by positivity
        field_simp [hne]
        ring
    · refine ⟨(-1 - (13 - √601) / 12) / (2 * ((13 - √601) / 12)),
        (-1 - (13 - √601) / 12) / (2 * ((13 - √601) / 12)), ?_, ?_, ?_⟩
      · have hne : (13 - √601 : ℝ) ≠ 0 := by
          intro h0
          have : (√601 : ℝ) = 13 := by linarith
          nlinarith [hsq601]
        field_simp [hne]
        nlinarith [hsq601]
      · have hne : (13 - √601 : ℝ) ≠ 0 := by
          intro h0
          have : (√601 : ℝ) = 13 := by linarith
          nlinarith [hsq601]
        field_simp [hne]
        nlinarith [hsq601]
      · have hne : (13 - √601 : ℝ) ≠ 0 := by
          intro h0
          have : (√601 : ℝ) = 13 := by linarith
          nlinarith [hsq601]
        field_simp [hne]
        ring
