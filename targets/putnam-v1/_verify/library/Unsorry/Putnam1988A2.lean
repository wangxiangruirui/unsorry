import Mathlib

open Set
abbrev putnam_1988_a2_solution : Prop := True

theorem putnam_1988_a2 (f : ℝ → ℝ)
    (hf : f = fun x ↦ Real.exp (x ^ 2)) :
    putnam_1988_a2_solution ↔
    (∃ a b : ℝ,
      a < b ∧
      ∃ g : ℝ → ℝ,
        (∃ x ∈ Ioo a b, g x ≠ 0) ∧
        DifferentiableOn ℝ g (Ioo a b) ∧
        ∀ x ∈ Ioo a b, deriv (fun y ↦ f y * g y) x = (deriv f x) * (deriv g x)) := by
  subst hf
  refine ⟨fun _ => ?_, fun _ => trivial⟩
  let g : ℝ → ℝ := fun x => Real.exp x * Real.sqrt (2 * x - 1)
  have hg_deriv : ∀ x ∈ Ioo (1 : ℝ) 2,
      HasDerivAt g (Real.exp x * Real.sqrt (2 * x - 1) +
        Real.exp x * (1 / Real.sqrt (2 * x - 1))) x := by
    intro x hx
    have hpos : 0 < 2 * x - 1 := by linarith [hx.1]
    have hlin : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (2 * y - 1))
        (1 / Real.sqrt (2 * x - 1)) x := by
      have h' := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp x hlin
      convert h' using 1
      have hsne : Real.sqrt (2 * x - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp [hsne]
    simpa [g] using (Real.hasDerivAt_exp x).mul hsqrt
  have hf_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (y ^ 2))
      (2 * x * Real.exp (x ^ 2)) x := by
    intro x
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert (Real.hasDerivAt_exp (x ^ 2)).comp x hsq using 1
    ring
  refine ⟨1, 2, by norm_num, g, ?_, ?_, ?_⟩
  · refine ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only [g]
    exact mul_ne_zero (Real.exp_ne_zero _) (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  · exact fun x hx => (hg_deriv x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    have hpos : 0 < 2 * x - 1 := by linarith [hx.1]
    have hsne : Real.sqrt (2 * x - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hfd := hf_deriv x
    have hgd := hg_deriv x hx
    have hprod : HasDerivAt (fun y : ℝ => (fun x : ℝ => Real.exp (x ^ 2)) y * g y)
        (2 * x * Real.exp (x ^ 2) * g x +
          Real.exp (x ^ 2) * (Real.exp x * Real.sqrt (2 * x - 1) +
            Real.exp x * (1 / Real.sqrt (2 * x - 1)))) x := hfd.mul hgd
    rw [hprod.deriv, hfd.deriv, hgd.deriv]
    dsimp only [g]
    field_simp [hsne]
    have hsq : Real.sqrt (2 * x - 1) ^ 2 = 2 * x - 1 := Real.sq_sqrt (le_of_lt hpos)
    nlinarith [hsq]
