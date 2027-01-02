import Mathlib

open Filter Topology

theorem putnam_1991_b2 (f g : ℝ → ℝ)
  (fgnconst : ¬∃ c, f = Function.const ℝ c ∨ g = Function.const ℝ c)
  (fgdiff : Differentiable ℝ f ∧ Differentiable ℝ g)
  (fadd : ∀ x y, f (x + y) = f x * f y - g x * g y)
  (gadd : ∀ x y, g (x + y) = f x * g y + g x * f y) :
  (deriv f 0 = 0) → (∀ x, (f x) ^ 2 + (g x) ^ 2 = 1) := by
  intro hdf0
  have hf00 : f 0 = f 0 ^ 2 - g 0 ^ 2 := by
    have := fadd 0 0; rw [add_zero] at this; linear_combination this
  have hg00 : g 0 = 2 * f 0 * g 0 := by
    have := gadd 0 0; rw [add_zero] at this; linear_combination this
  have hg0 : g 0 = 0 := by
    by_contra hne
    have hfac : g 0 * (2 * f 0 - 1) = 0 := by linarith
    have hf0_half : f 0 = 1 / 2 := by
      have := (mul_eq_zero.mp hfac).resolve_left hne
      linarith
    nlinarith [sq_nonneg (g 0)]
  have hf0 : f 0 = 1 := by
    rw [hg0] at hf00
    have hfac : f 0 * (f 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exfalso
      apply fgnconst
      refine ⟨0, Or.inl ?_⟩
      funext x
      have := fadd x 0
      rw [add_zero, h0, hg0] at this
      simpa using this
    · linarith
  let h : ℝ → ℝ := fun x => f x ^ 2 + g x ^ 2
  have hh_mul : ∀ x y, h (x + y) = h x * h y := by
    intro x y; dsimp only [h]; rw [fadd x y, gadd x y]; ring
  have hh_diff : Differentiable ℝ h := (fgdiff.1.pow 2).add (fgdiff.2.pow 2)
  have hdh0 : HasDerivAt h 0 0 := by
    have h1 := (fgdiff.1 0).hasDerivAt.pow 2
    have h2 := (fgdiff.2 0).hasDerivAt.pow 2
    convert h1.add h2 using 1
    rw [hdf0, hg0]
    ring
  have hdh_all : ∀ x, deriv h x = 0 := by
    intro x
    have hfun : (fun y => h (x + y)) = fun y => h x * h y := funext (hh_mul x)
    have hd1 : HasDerivAt (fun y => h (x + y)) (deriv h x) 0 := by
      have h0 : HasDerivAt h (deriv h x) (x + 0) := by
        rw [add_zero]; exact (hh_diff x).hasDerivAt
      simpa using h0.comp 0 ((hasDerivAt_id 0).const_add x)
    have hd2 : HasDerivAt (fun y => h x * h y) 0 0 := by
      simpa using hdh0.const_mul (h x)
    rw [hfun] at hd1
    exact hd1.unique hd2
  intro x
  have hconst := is_const_of_deriv_eq_zero hh_diff hdh_all x 0
  dsimp only [h] at hconst
  rw [hf0, hg0] at hconst
  norm_num at hconst
  exact hconst
