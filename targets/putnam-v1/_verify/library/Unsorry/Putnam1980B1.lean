import Mathlib

open Real
abbrev putnam_1980_b1_solution : Set ℝ := {c : ℝ | c ≥ 1 / 2}

theorem putnam_1980_b1 (c : ℝ)
: (∀ x : ℝ, (exp x + exp (-x)) / 2 ≤ exp (c * x ^ 2)) ↔ c ∈ putnam_1980_b1_solution := by
  have hx2_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    intro x
    convert (hasDerivAt_pow 2 x).div_const 2 using 1
    push_cast
    ring
  have hneg_exp : ∀ x : ℝ, HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id' x).neg
    convert h1.exp using 1
    ring
  constructor
  · intro h
    let u' : ℝ → ℝ := fun x => (exp x - exp (-x)) / 2 - x
    have hu'_deriv : ∀ x : ℝ, HasDerivAt u' ((exp x + exp (-x)) / 2 - 1) x := by
      intro x
      have hsub := (((Real.hasDerivAt_exp x).sub (hneg_exp x)).div_const 2).sub
        (hasDerivAt_id' x)
      convert hsub using 1
      ring
    have hu'_mono : Monotone u' := by
      apply monotone_of_deriv_nonneg (fun x => (hu'_deriv x).differentiableAt)
      intro x
      rw [(hu'_deriv x).deriv]
      linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]
    let u : ℝ → ℝ := fun x => (exp x + exp (-x)) / 2 - (1 + x ^ 2 / 2)
    have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := by
      intro x
      have hsub := (((Real.hasDerivAt_exp x).add (hneg_exp x)).div_const 2).sub
        ((hx2_deriv x).const_add 1)
      convert hsub using 1
    have hu_mono : MonotoneOn u (Set.Ici 0) := by
      have hdiff : Differentiable ℝ u := fun x => (hu_deriv x).differentiableAt
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro x hx
      rw [interior_Ici] at hx
      rw [(hu_deriv x).deriv]
      have h0 : u' 0 = 0 := by
        dsimp only [u']
        norm_num
      linarith [hu'_mono (le_of_lt hx)]
    have hu_nonneg : ∀ x ≥ 0, 1 + x ^ 2 / 2 ≤ (exp x + exp (-x)) / 2 := by
      intro x hx
      have h0 : u 0 = 0 := by
        dsimp only [u]
        norm_num
      have hle : u 0 ≤ u x := hu_mono Set.self_mem_Ici hx hx
      rw [h0] at hle
      dsimp only [u] at hle
      linarith
    change c ≥ 1 / 2
    by_contra hc
    push_neg at hc
    by_cases hc0 : c ≤ 0
    · have h1 := h 1
      have hu1 := hu_nonneg 1 (by norm_num)
      have hexp : exp (c * 1 ^ 2) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hlt : (3 : ℝ) / 2 ≤ 1 :=
        le_trans (by norm_num) (le_trans hu1 (le_trans h1 hexp))
      norm_num at hlt
    · push_neg at hc0
      set t := (1 - 2 * c) / (2 * c)
      have h2c : 2 * c ≠ 0 := by linarith
      have ht : 0 < t := div_pos (by linarith) (by linarith)
      set x := Real.sqrt t
      have hx0 : 0 ≤ x := Real.sqrt_nonneg t
      have hx2 : x ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
      have hx2_mul : x ^ 2 * (2 * c) = 1 - 2 * c := by
        rw [hx2]
        exact div_mul_cancel₀ (1 - 2 * c) h2c
      have hct : c * x ^ 2 = (1 - 2 * c) / 2 := by linarith
      have h1mc : 0 < 1 - c * x ^ 2 := by linarith
      have hexp_neg : 1 - c * x ^ 2 ≤ exp (-(c * x ^ 2)) := by
        linarith [Real.add_one_le_exp (-(c * x ^ 2))]
      have hle : 1 + x ^ 2 / 2 ≤ exp (c * x ^ 2) := le_trans (hu_nonneg x hx0) (h x)
      have hprod : (1 + x ^ 2 / 2) * (1 - c * x ^ 2) ≤ 1 := by
        calc
          (1 + x ^ 2 / 2) * (1 - c * x ^ 2)
              ≤ exp (c * x ^ 2) * exp (-(c * x ^ 2)) :=
                mul_le_mul hle hexp_neg (le_of_lt h1mc) (le_of_lt (Real.exp_pos _))
          _ = exp (c * x ^ 2 + -(c * x ^ 2)) := (Real.exp_add _ _).symm
          _ = 1 := by
                rw [show c * x ^ 2 + -(c * x ^ 2) = 0 by ring, Real.exp_zero]
      have hident : (1 + x ^ 2 / 2) * (1 - c * x ^ 2) * (8 * c) = 8 * c + (1 - 2 * c) ^ 2 := by
        calc
          (1 + x ^ 2 / 2) * (1 - c * x ^ 2) * (8 * c)
              = (4 * (2 * c) + 2 * (x ^ 2 * (2 * c))) * (1 - c * x ^ 2) := by ring
          _ = (4 * (2 * c) + 2 * (1 - 2 * c)) * (1 - (1 - 2 * c) / 2) := by rw [hx2_mul, hct]
          _ = 8 * c + (1 - 2 * c) ^ 2 := by ring
      have h8c : (1 + x ^ 2 / 2) * (1 - c * x ^ 2) * (8 * c) ≤ 1 * (8 * c) :=
        mul_le_mul_of_nonneg_right hprod (by linarith)
      nlinarith
  · intro hc x
    let k : ℝ → ℝ := fun y => (1 + y) * exp (-2 * y) - (1 - y)
    have hk_deriv : ∀ y : ℝ, HasDerivAt k (1 - (2 * y + 1) * exp (-2 * y)) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id' y).const_add 1
      have h2 : HasDerivAt (fun t : ℝ => -2 * t) (-2) y := by
        convert (hasDerivAt_id' y).const_mul (-2) using 1
        ring
      have h3 : HasDerivAt (fun t : ℝ => exp (-2 * t)) (exp (-2 * y) * (-2)) y := h2.exp
      have h4 : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := (hasDerivAt_id' y).const_sub 1
      convert (h1.mul h3).sub h4 using 1
      ring
    have hk_mono : Monotone k := by
      apply monotone_of_deriv_nonneg (fun y => (hk_deriv y).differentiableAt)
      intro y
      rw [(hk_deriv y).deriv]
      have hle : (2 * y + 1) * exp (-2 * y) ≤ 1 := by
        calc
          (2 * y + 1) * exp (-2 * y)
              ≤ exp (2 * y) * exp (-2 * y) :=
                mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * y)) (le_of_lt (Real.exp_pos _))
          _ = exp (2 * y + -2 * y) := (Real.exp_add _ _).symm
          _ = 1 := by
                rw [show 2 * y + -2 * y = 0 by ring, Real.exp_zero]
      linarith
    let f : ℝ → ℝ := fun y => exp (y - y ^ 2 / 2) + exp (-y - y ^ 2 / 2)
    have hf_deriv : ∀ y : ℝ,
        HasDerivAt f (exp (y - y ^ 2 / 2) * (1 - y) + exp (-y - y ^ 2 / 2) * (-1 - y)) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - y) y :=
        (hasDerivAt_id' y).sub (hx2_deriv y)
      have h2 : HasDerivAt (fun t : ℝ => -t - t ^ 2 / 2) (-1 - y) y :=
        (hasDerivAt_id' y).neg.sub (hx2_deriv y)
      exact h1.exp.add h2.exp
    have hf_anti : AntitoneOn f (Set.Ici 0) := by
      have hdiff : Differentiable ℝ f := fun y => (hf_deriv y).differentiableAt
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro y hy
      rw [interior_Ici] at hy
      rw [(hf_deriv y).deriv]
      have hk0 : k 0 = 0 := by
        dsimp only [k]
        norm_num
      have hky : 1 - y ≤ (1 + y) * exp (-2 * y) := by
        have hle : k 0 ≤ k y := hk_mono (le_of_lt hy)
        rw [hk0] at hle
        dsimp only [k] at hle
        linarith
      have hmul : exp (y - y ^ 2 / 2) * (1 - y) ≤
          exp (y - y ^ 2 / 2) * ((1 + y) * exp (-2 * y)) :=
        mul_le_mul_of_nonneg_left hky (le_of_lt (Real.exp_pos _))
      have hexp_eq : exp (y - y ^ 2 / 2) * ((1 + y) * exp (-2 * y)) =
          exp (-y - y ^ 2 / 2) * (1 + y) := by
        calc
          exp (y - y ^ 2 / 2) * ((1 + y) * exp (-2 * y))
              = (exp (y - y ^ 2 / 2) * exp (-2 * y)) * (1 + y) := by ring
          _ = exp ((y - y ^ 2 / 2) + (-2 * y)) * (1 + y) := by rw [← Real.exp_add]
          _ = exp (-y - y ^ 2 / 2) * (1 + y) := by
                rw [show (y - y ^ 2 / 2) + (-2 * y) = -y - y ^ 2 / 2 by ring]
      linarith
    have hf_le : f x ≤ 2 := by
      have hf0 : f 0 = 2 := by
        dsimp only [f]
        norm_num
      by_cases hx0 : 0 ≤ x
      · linarith [hf_anti Set.self_mem_Ici hx0 hx0]
      · have hnx : 0 ≤ -x := by linarith
        have hfeven : f (-x) = f x := by
          dsimp only [f]
          rw [show -x - (-x) ^ 2 / 2 = -x - x ^ 2 / 2 by ring,
              show -(-x) - (-x) ^ 2 / 2 = x - x ^ 2 / 2 by ring]
          ring
        linarith [hf_anti Set.self_mem_Ici hnx hnx]
    have hhalf : (exp x + exp (-x)) / 2 ≤ exp (x ^ 2 / 2) := by
      have hmul : f x * exp (x ^ 2 / 2) ≤ 2 * exp (x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hf_le (le_of_lt (Real.exp_pos _))
      have hprod : f x * exp (x ^ 2 / 2) = exp x + exp (-x) := by
        dsimp only [f]
        rw [add_mul, ← Real.exp_add, ← Real.exp_add]
        rw [show x - x ^ 2 / 2 + x ^ 2 / 2 = x by ring,
            show -x - x ^ 2 / 2 + x ^ 2 / 2 = -x by ring]
      linarith
    have hcexp : exp (x ^ 2 / 2) ≤ exp (c * x ^ 2) := by
      apply Real.exp_le_exp.mpr
      change c ≥ 1 / 2 at hc
      nlinarith [sq_nonneg x]
    exact le_trans hhalf hcexp
