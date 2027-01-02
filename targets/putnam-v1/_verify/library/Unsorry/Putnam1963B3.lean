import Mathlib

open Topology Filter Polynomial
abbrev putnam_1963_b3_solution : Set (ℝ → ℝ) := {(fun u : ℝ => A * Real.sinh (k * u)) | (A : ℝ) (k : ℝ)} ∪ {(fun u : ℝ => A * u) | A : ℝ} ∪ {(fun u : ℝ => A * Real.sin (k * u)) | (A : ℝ) (k : ℝ)}

theorem putnam_1963_b3 (f : ℝ → ℝ) :
    f ∈ putnam_1963_b3_solution ↔
      (ContDiff ℝ 1 f ∧ Differentiable ℝ (deriv f) ∧
      ∀ x y : ℝ, (f x) ^ 2 - (f y) ^ 2 = f (x + y) * f (x - y)) := by
  constructor
  · intro hf
    rcases hf with (⟨A, k, rfl⟩ | ⟨A, rfl⟩) | ⟨A, k, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · exact contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))
      · have hderiv : deriv (fun u : ℝ => A * Real.sinh (k * u)) = fun u : ℝ => A * (Real.cosh (k * u) * k) := by
          funext u
          have h1 : HasDerivAt (fun t : ℝ => k * t) k u := by
            simpa using (hasDerivAt_id u).const_mul k
          have h2 : HasDerivAt (fun t : ℝ => Real.sinh (k * t)) (Real.cosh (k * u) * k) u :=
            (Real.hasDerivAt_sinh (k * u)).comp u h1
          exact (h2.const_mul A).deriv
        rw [hderiv]
        exact (differentiable_const A).mul ((Real.differentiable_cosh.comp ((differentiable_const k).mul differentiable_id)).mul (differentiable_const k))
      · intro x y
        dsimp only
        have hadd : k * (x + y) = k * x + k * y := by ring
        have hsub : k * (x - y) = k * x - k * y := by ring
        rw [hadd, hsub, Real.sinh_add, Real.sinh_sub]
        have hx := Real.cosh_sq' (k * x)
        have hy := Real.cosh_sq' (k * y)
        nlinarith [sq_nonneg (Real.sinh (k * x)), sq_nonneg (Real.sinh (k * y))]
    · refine ⟨?_, ?_, ?_⟩
      · exact contDiff_const.mul contDiff_id
      · have hderiv : deriv (fun u : ℝ => A * u) = fun _ : ℝ => A := by
          funext u
          simpa using ((hasDerivAt_id u).const_mul A).deriv
        rw [hderiv]
        exact differentiable_const A
      · intro x y
        ring
    · refine ⟨?_, ?_, ?_⟩
      · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
      · have hderiv : deriv (fun u : ℝ => A * Real.sin (k * u)) = fun u : ℝ => A * (Real.cos (k * u) * k) := by
          funext u
          have h1 : HasDerivAt (fun t : ℝ => k * t) k u := by
            simpa using (hasDerivAt_id u).const_mul k
          have h2 : HasDerivAt (fun t : ℝ => Real.sin (k * t)) (Real.cos (k * u) * k) u :=
            (Real.hasDerivAt_sin (k * u)).comp u h1
          exact (h2.const_mul A).deriv
        rw [hderiv]
        exact (differentiable_const A).mul ((Real.differentiable_cos.comp ((differentiable_const k).mul differentiable_id)).mul (differentiable_const k))
      · intro x y
        dsimp only
        have hadd : k * (x + y) = k * x + k * y := by ring
        have hsub : k * (x - y) = k * x - k * y := by ring
        rw [hadd, hsub, Real.sin_add, Real.sin_sub]
        have hx := Real.sin_sq_add_cos_sq (k * x)
        have hy := Real.sin_sq_add_cos_sq (k * y)
        nlinarith [sq_nonneg (Real.sin (k * x)), sq_nonneg (Real.sin (k * y))]
  · rintro ⟨hf1, hf2, hfeq⟩
    have hf_diff : Differentiable ℝ f := hf1.differentiable (by decide)
    have hf0 : f 0 = 0 := by
      have h0 := hfeq 0 0
      simp at h0
      exact h0
    have h1 : ∀ x y : ℝ, 2 * f x * deriv f x = deriv f (x + y) * f (x - y) + f (x + y) * deriv f (x - y) := by
      intro x y
      have hfun : (fun t : ℝ => (f t) ^ 2 - (f y) ^ 2) = fun t : ℝ => f (t + y) * f (t - y) := by
        funext t
        exact hfeq t y
      have hlhs : HasDerivAt (fun t : ℝ => (f t) ^ 2 - (f y) ^ 2) (2 * f x * deriv f x) x := by
        have h := ((hf_diff x).hasDerivAt.pow 2).sub_const ((f y) ^ 2)
        convert h using 1
        ring
      have hrhs : HasDerivAt (fun t : ℝ => f (t + y) * f (t - y))
          (deriv f (x + y) * f (x - y) + f (x + y) * deriv f (x - y)) x := by
        have ha : HasDerivAt (fun t : ℝ => f (t + y)) (deriv f (x + y)) x := by
          have := (hf_diff (x + y)).hasDerivAt.comp x ((hasDerivAt_id x).add_const y)
          simpa using this
        have hb : HasDerivAt (fun t : ℝ => f (t - y)) (deriv f (x - y)) x := by
          have := (hf_diff (x - y)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const y)
          simpa using this
        exact ha.mul hb
      rw [hfun] at hlhs
      exact hlhs.unique hrhs
    have h2 : ∀ u v : ℝ, deriv (deriv f) u * f v = f u * deriv (deriv f) v := by
      intro u v
      set x := (u + v) / 2
      set y := (u - v) / 2
      have hxy : x + y = u := by simp [x, y]; ring
      have hxmy : x - y = v := by simp [x, y]; ring
      have hfun : (fun t : ℝ => deriv f (x + t) * f (x - t) + f (x + t) * deriv f (x - t)) =
          fun _ : ℝ => 2 * f x * deriv f x := by
        funext t
        exact (h1 x t).symm
      have hrhs : HasDerivAt (fun t : ℝ => deriv f (x + t) * f (x - t) + f (x + t) * deriv f (x - t))
          (deriv (deriv f) (x + y) * f (x - y) - f (x + y) * deriv (deriv f) (x - y)) y := by
        have hda : HasDerivAt (fun t : ℝ => deriv f (x + t)) (deriv (deriv f) (x + y)) y := by
          have := (hf2 (x + y)).hasDerivAt.comp y ((hasDerivAt_id y).const_add x)
          simpa using this
        have hdb : HasDerivAt (fun t : ℝ => f (x - t)) (-deriv f (x - y)) y := by
          have := (hf_diff (x - y)).hasDerivAt.comp y ((hasDerivAt_id y).const_sub x)
          simpa using this
        have hdc : HasDerivAt (fun t : ℝ => f (x + t)) (deriv f (x + y)) y := by
          have := (hf_diff (x + y)).hasDerivAt.comp y ((hasDerivAt_id y).const_add x)
          simpa using this
        have hdd : HasDerivAt (fun t : ℝ => deriv f (x - t)) (-deriv (deriv f) (x - y)) y := by
          have := (hf2 (x - y)).hasDerivAt.comp y ((hasDerivAt_id y).const_sub x)
          simpa using this
        have hsum := (hda.mul hdb).add (hdc.mul hdd)
        convert hsum using 1
        ring
      have hconst : HasDerivAt (fun _ : ℝ => 2 * f x * deriv f x) 0 y := hasDerivAt_const y _
      rw [hfun] at hrhs
      have heq := hrhs.unique hconst
      rw [hxy, hxmy] at heq
      linarith
    by_cases hzero : ∀ v : ℝ, f v = 0
    · left
      right
      refine ⟨0, ?_⟩
      funext u
      simp [hzero u]
    · push_neg at hzero
      obtain ⟨v₀, hv₀⟩ := hzero
      set c : ℝ := deriv (deriv f) v₀ / f v₀
      have hode : ∀ u : ℝ, deriv (deriv f) u = c * f u := by
        intro u
        have h := h2 u v₀
        have hc : c * f v₀ = deriv (deriv f) v₀ := div_mul_cancel₀ _ hv₀
        have : deriv (deriv f) u * f v₀ = c * f u * f v₀ := by
          calc deriv (deriv f) u * f v₀ = f u * deriv (deriv f) v₀ := h
            _ = f u * (c * f v₀) := by rw [hc]
            _ = c * f u * f v₀ := by ring
        exact mul_right_cancel₀ hv₀ this
      rcases lt_trichotomy c 0 with hc | hc | hc
      · -- c < 0: sine solution
        right
        set k : ℝ := Real.sqrt (-c)
        have hk_pos : 0 < k := Real.sqrt_pos.mpr (neg_pos.mpr hc)
        have hk_sq : k ^ 2 = -c := Real.sq_sqrt (le_of_lt (neg_pos.mpr hc))
        set A : ℝ := deriv f 0 / k
        refine ⟨A, k, ?_⟩
        let g : ℝ → ℝ := fun u => f u - A * Real.sin (k * u)
        have hg_deriv : ∀ u : ℝ, HasDerivAt g (deriv f u - A * (Real.cos (k * u) * k)) u := by
          intro u
          have hsin : HasDerivAt (fun t : ℝ => A * Real.sin (k * t)) (A * (Real.cos (k * u) * k)) u := by
            have h1' : HasDerivAt (fun t : ℝ => k * t) k u := by
              simpa using (hasDerivAt_id u).const_mul k
            exact ((Real.hasDerivAt_sin (k * u)).comp u h1').const_mul A
          exact (hf_diff u).hasDerivAt.sub hsin
        have hg'_eq : deriv g = fun u => deriv f u - A * (Real.cos (k * u) * k) := by
          funext u
          exact (hg_deriv u).deriv
        have hg''_deriv : ∀ u : ℝ, HasDerivAt (deriv g) (-k ^ 2 * g u) u := by
          intro u
          rw [hg'_eq]
          have hcos : HasDerivAt (fun t : ℝ => A * (Real.cos (k * t) * k))
              (A * (-Real.sin (k * u) * k * k)) u := by
            have h1' : HasDerivAt (fun t : ℝ => k * t) k u := by
              simpa using (hasDerivAt_id u).const_mul k
            have h2' : HasDerivAt (fun t : ℝ => Real.cos (k * t)) (-Real.sin (k * u) * k) u :=
              (Real.hasDerivAt_cos (k * u)).comp u h1'
            exact (h2'.mul_const k).const_mul A
          have hsub := (hf2 u).hasDerivAt.sub hcos
          convert hsub using 1
          rw [hode u]
          simp only [g]
          have hc_eq : c = -k ^ 2 := by linarith
          rw [hc_eq]
          ring
        let E : ℝ → ℝ := fun u => (deriv g u) ^ 2 + k ^ 2 * (g u) ^ 2
        have hE_deriv : ∀ u : ℝ, HasDerivAt E 0 u := by
          intro u
          have hE1 : HasDerivAt (fun t => (deriv g t) ^ 2) (2 * deriv g u * (-k ^ 2 * g u)) u := by
            have := (hg''_deriv u).pow 2
            convert this using 1
            ring
          have hE2 : HasDerivAt (fun t => k ^ 2 * (g t) ^ 2) (k ^ 2 * (2 * g u * deriv g u)) u := by
            have hg_d : HasDerivAt g (deriv g u) u := by
              rw [hg'_eq]
              exact hg_deriv u
            have := (hg_d.pow 2).const_mul (k ^ 2)
            convert this using 1
            ring
          have hsum := hE1.add hE2
          convert hsum using 1
          ring
        have hE_const : ∀ u : ℝ, E u = E 0 :=
          fun u => is_const_of_deriv_eq_zero (fun t => (hE_deriv t).differentiableAt)
            (fun t => (hE_deriv t).deriv) u 0
        have hg0 : g 0 = 0 := by simp [g, hf0]
        have hg'0 : deriv g 0 = 0 := by
          rw [hg'_eq]
          simp [A]
          exact sub_self (deriv f 0) |> fun h => by
            have : deriv f 0 / k * k = deriv f 0 := div_mul_cancel₀ _ (ne_of_gt hk_pos)
            linarith
        have hE0 : E 0 = 0 := by simp [E, hg0, hg'0]
        funext u
        have hEu : (deriv g u) ^ 2 + k ^ 2 * (g u) ^ 2 = 0 := by
          simpa [E, hE0] using hE_const u
        have hgu : g u = 0 := by
          have h1' : k ^ 2 * (g u) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (deriv g u)]
          have h2' : (g u) ^ 2 ≤ 0 := by nlinarith [sq_pos_of_pos hk_pos]
          nlinarith [sq_nonneg (g u)]
        simp only [g] at hgu
        linarith
      · -- c = 0: linear solution
        left
        right
        set A : ℝ := deriv f 0
        refine ⟨A, ?_⟩
        have hconst' : ∀ u : ℝ, deriv f u = A :=
          fun u => is_const_of_deriv_eq_zero hf2 (fun t => by rw [hode t, hc, zero_mul]) u 0
        let g : ℝ → ℝ := fun u => f u - A * u
        have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := by
          intro u
          have h1' : HasDerivAt (fun t : ℝ => A * t) A u := by
            simpa using (hasDerivAt_id u).const_mul A
          have h2' := (hf_diff u).hasDerivAt.sub h1'
          convert h2' using 1
          rw [hconst' u, sub_self]
        have hg_const : ∀ u : ℝ, g u = g 0 :=
          fun u => is_const_of_deriv_eq_zero (fun t => (hg_deriv t).differentiableAt)
            (fun t => (hg_deriv t).deriv) u 0
        funext u
        have hgu : f u - A * u = 0 := by
          simpa [g, hf0] using hg_const u
        linarith
      · -- c > 0: sinh solution
        left
        left
        set k : ℝ := Real.sqrt c
        have hk_pos : 0 < k := Real.sqrt_pos.mpr hc
        have hk_sq : k ^ 2 = c := Real.sq_sqrt (le_of_lt hc)
        set A : ℝ := deriv f 0 / k
        refine ⟨A, k, ?_⟩
        let g₁ : ℝ → ℝ := fun u => Real.exp (-k * u) * (deriv f u + k * f u)
        let g₂ : ℝ → ℝ := fun u => Real.exp (k * u) * (deriv f u - k * f u)
        have hg₁_deriv : ∀ u : ℝ, HasDerivAt g₁ 0 u := by
          intro u
          have he : HasDerivAt (fun t : ℝ => Real.exp (-k * t)) (Real.exp (-k * u) * (-k)) u := by
            have h1' : HasDerivAt (fun t : ℝ => -k * t) (-k) u := by
              simpa using (hasDerivAt_id u).const_mul (-k)
            exact (Real.hasDerivAt_exp (-k * u)).comp u h1'
          have hsum : HasDerivAt (fun t : ℝ => deriv f t + k * f t) (deriv (deriv f) u + k * deriv f u) u :=
            (hf2 u).hasDerivAt.add ((hf_diff u).hasDerivAt.const_mul k)
          have hprod := he.mul hsum
          convert hprod using 1
          rw [hode u, ← hk_sq]
          ring
        have hg₂_deriv : ∀ u : ℝ, HasDerivAt g₂ 0 u := by
          intro u
          have he : HasDerivAt (fun t : ℝ => Real.exp (k * t)) (Real.exp (k * u) * k) u := by
            have h1' : HasDerivAt (fun t : ℝ => k * t) k u := by
              simpa using (hasDerivAt_id u).const_mul k
            exact (Real.hasDerivAt_exp (k * u)).comp u h1'
          have hsub : HasDerivAt (fun t : ℝ => deriv f t - k * f t) (deriv (deriv f) u - k * deriv f u) u :=
            (hf2 u).hasDerivAt.sub ((hf_diff u).hasDerivAt.const_mul k)
          have hprod := he.mul hsub
          convert hprod using 1
          rw [hode u, ← hk_sq]
          ring
        have hg₁_const : ∀ u : ℝ, g₁ u = deriv f 0 := by
          intro u
          have h := is_const_of_deriv_eq_zero (fun t => (hg₁_deriv t).differentiableAt)
            (fun t => (hg₁_deriv t).deriv) u 0
          simpa [g₁, hf0] using h
        have hg₂_const : ∀ u : ℝ, g₂ u = deriv f 0 := by
          intro u
          have h := is_const_of_deriv_eq_zero (fun t => (hg₂_deriv t).differentiableAt)
            (fun t => (hg₂_deriv t).deriv) u 0
          simpa [g₂, hf0] using h
        funext u
        have h1' : deriv f u + k * f u = deriv f 0 * Real.exp (k * u) := by
          have h := congr_arg (fun z => Real.exp (k * u) * z) (hg₁_const u)
          dsimp [g₁] at h
          have hexp : Real.exp (k * u) * Real.exp (-k * u) = 1 := by
            rw [← Real.exp_add]
            have : k * u + -k * u = 0 := by ring
            rw [this, Real.exp_zero]
          calc deriv f u + k * f u
              = (Real.exp (k * u) * Real.exp (-k * u)) * (deriv f u + k * f u) := by rw [hexp, one_mul]
            _ = Real.exp (k * u) * (Real.exp (-k * u) * (deriv f u + k * f u)) := by ring
            _ = Real.exp (k * u) * deriv f 0 := h
            _ = deriv f 0 * Real.exp (k * u) := by ring
        have h2' : deriv f u - k * f u = deriv f 0 * Real.exp (-k * u) := by
          have h := congr_arg (fun z => Real.exp (-k * u) * z) (hg₂_const u)
          dsimp [g₂] at h
          have hexp : Real.exp (-k * u) * Real.exp (k * u) = 1 := by
            rw [← Real.exp_add]
            have : -k * u + k * u = 0 := by ring
            rw [this, Real.exp_zero]
          calc deriv f u - k * f u
              = (Real.exp (-k * u) * Real.exp (k * u)) * (deriv f u - k * f u) := by rw [hexp, one_mul]
            _ = Real.exp (-k * u) * (Real.exp (k * u) * (deriv f u - k * f u)) := by ring
            _ = Real.exp (-k * u) * deriv f 0 := h
            _ = deriv f 0 * Real.exp (-k * u) := by ring
        rw [Real.sinh_eq]
        have hsub : 2 * k * f u = deriv f 0 * (Real.exp (k * u) - Real.exp (-(k * u))) := by
          have : -(k * u) = -k * u := by ring
          rw [this]
          linarith
        have hne : k ≠ 0 := ne_of_gt hk_pos
        dsimp [A]
        field_simp [hne]
        linarith
