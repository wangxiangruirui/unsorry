import Mathlib

open Filter Topology Nat
abbrev putnam_1990_b1_solution : Set (ℝ → ℝ) := {fun x : ℝ => (Real.sqrt 1990) * Real.exp x, fun x : ℝ => -(Real.sqrt 1990) * Real.exp x}

theorem putnam_1990_b1 (P : (ℝ → ℝ) → Prop)
    (P_def : ∀ f, P f ↔ ∀ x,
      (f x) ^ 2 = (∫ t in (0 : ℝ)..x, (f t) ^ 2 + (deriv f t) ^ 2) + 1990)
    (f : ℝ → ℝ) :
    (ContDiff ℝ 1 f ∧ P f) ↔ f ∈ putnam_1990_b1_solution := by
  constructor
  · rintro ⟨hC1, hPf⟩
    rw [P_def] at hPf
    have hdiff : Differentiable ℝ f := hC1.differentiable (by norm_num)
    have hcont_f : Continuous f := hC1.continuous
    have hcont_df : Continuous (deriv f) := hC1.continuous_deriv (by norm_num)
    let g : ℝ → ℝ := fun t => (f t) ^ 2 + (deriv f t) ^ 2
    have hcont_g : Continuous g := (hcont_f.pow 2).add (hcont_df.pow 2)
    have hfun : (fun t => (f t) ^ 2) = fun t => (∫ u in (0 : ℝ)..t, g u) + 1990 :=
      funext hPf
    have hderiv_eq : ∀ x : ℝ, deriv f x = f x := by
      intro x
      have hd_lhs : HasDerivAt (fun t => (f t) ^ 2) (2 * f x * deriv f x) x := by
        have := (hdiff x).hasDerivAt.pow 2
        convert this using 1; ring
      have hd_rhs : HasDerivAt (fun t => (∫ u in (0 : ℝ)..t, g u) + 1990) (g x) x :=
        (intervalIntegral.integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 x)
          (hcont_g.stronglyMeasurableAtFilter _ _) hcont_g.continuousAt).add_const 1990
      rw [hfun] at hd_lhs
      have heq := hd_lhs.unique hd_rhs
      dsimp only [g] at heq
      have hsq : (deriv f x - f x) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    let h : ℝ → ℝ := fun x => f x * Real.exp (-x)
    have hh_deriv : ∀ x : ℝ, HasDerivAt h 0 x := by
      intro x
      have h1 : HasDerivAt f (f x) x := by rw [← hderiv_eq x]; exact (hdiff x).hasDerivAt
      have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
      convert h1.mul h2 using 1; ring
    have hh_diff : Differentiable ℝ h := fun x => (hh_deriv x).differentiableAt
    have hfx : ∀ x : ℝ, f x = f 0 * Real.exp x := by
      intro x
      have hconst := is_const_of_deriv_eq_zero hh_diff (fun t => (hh_deriv t).deriv) x 0
      dsimp only [h] at hconst
      rw [neg_zero, Real.exp_zero, mul_one] at hconst
      calc f x = (f x * Real.exp (-x)) * Real.exp x := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = f 0 * Real.exp x := by rw [hconst]
    have hf0_sq : (f 0) ^ 2 = (Real.sqrt 1990) ^ 2 := by
      have h0 := hPf 0
      rw [intervalIntegral.integral_same, zero_add] at h0
      rw [h0, Real.sq_sqrt (by norm_num)]
    simp only [putnam_1990_b1_solution, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hf0_sq with hf0 | hf0
    · left; funext x; rw [hfx x, hf0]
    · right; funext x; rw [hfx x, hf0]
  · intro hf
    have hcheck : ∀ c : ℝ, c ^ 2 = 1990 →
        ContDiff ℝ 1 (fun x => c * Real.exp x) ∧ P (fun x => c * Real.exp x) := by
      intro c hc
      refine ⟨contDiff_const.mul Real.contDiff_exp, ?_⟩
      rw [P_def]
      intro x
      have hderiv : ∀ t : ℝ, deriv (fun u => c * Real.exp u) t = c * Real.exp t := fun t =>
        ((Real.hasDerivAt_exp t).const_mul c).deriv
      have hhd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun u => (c * Real.exp u) ^ 2)
            ((c * Real.exp t) ^ 2 + (deriv (fun u => c * Real.exp u) t) ^ 2) t := by
        intro t _
        rw [hderiv t]
        have := ((Real.hasDerivAt_exp t).const_mul c).pow 2
        convert this using 1; ring
      have hcont : Continuous (fun t => (c * Real.exp t) ^ 2 + (deriv (fun u => c * Real.exp u) t) ^ 2) := by
        have : (fun t => (c * Real.exp t) ^ 2 + (deriv (fun u => c * Real.exp u) t) ^ 2) =
            fun t => 2 * (c * Real.exp t) ^ 2 := by
          funext t; rw [hderiv t]; ring
        rw [this]
        exact continuous_const.mul ((continuous_const.mul Real.continuous_exp).pow 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hcont.intervalIntegrable 0 x)]
      rw [Real.exp_zero, mul_one, hc]
      ring
    simp only [putnam_1990_b1_solution, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact hcheck (Real.sqrt 1990) (Real.sq_sqrt (by norm_num))
    · exact hcheck (-(Real.sqrt 1990)) (by rw [neg_sq, Real.sq_sqrt (by norm_num)])
