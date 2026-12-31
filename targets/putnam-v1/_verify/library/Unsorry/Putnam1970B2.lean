import Mathlib

open Metric Set EuclideanGeometry Filter Topology

theorem putnam_1970_b2 (T : ℝ)
(H : Polynomial ℝ)
(hT : T > 0)
(hH : H.degree ≤ 3)
: (H.eval (-T / Real.sqrt 3) + H.eval (T / Real.sqrt 3))/2 = ⨍ t in Set.Icc (-T) T, H.eval t := by
  have hnat : H.natDegree < 4 := Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (n := 3) hH)
  set a0 : ℝ := H.coeff 0
  set a1 : ℝ := H.coeff 1
  set a2 : ℝ := H.coeff 2
  set a3 : ℝ := H.coeff 3
  have heval : ∀ t : ℝ, H.eval t = a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 := by
    intro t
    rw [Polynomial.eval_eq_sum_range' hnat]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, mul_one, pow_one]
    rfl
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hLHS : (H.eval (-T / Real.sqrt 3) + H.eval (T / Real.sqrt 3)) / 2 = a0 + a2 * T ^ 2 / 3 := by
    rw [heval, heval]
    have hsq1 : (-T / Real.sqrt 3) ^ 2 = T ^ 2 / 3 := by
      rw [div_pow, neg_sq, hsqrt3_sq]
    have hsq2 : (T / Real.sqrt 3) ^ 2 = T ^ 2 / 3 := by
      rw [div_pow, hsqrt3_sq]
    have hcube : (-T / Real.sqrt 3) ^ 3 = -((T / Real.sqrt 3) ^ 3) := by
      ring
    rw [hsq1, hsq2, hcube]
    ring
  have hint : ∫ t in Set.Icc (-T) T, H.eval t = 2 * T * (a0 + a2 * T ^ 2 / 3) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    let F : ℝ → ℝ := fun t => a0 * t + a1 * t ^ 2 / 2 + a2 * t ^ 3 / 3 + a3 * t ^ 4 / 4
    have hderiv : ∀ t ∈ Set.uIcc (-T) T, HasDerivAt F (H.eval t) t := by
      intro t _
      rw [heval t]
      have h1 : HasDerivAt (fun t : ℝ => a0 * t) (a0 * 1) t := (hasDerivAt_id t).const_mul a0
      have h2 : HasDerivAt (fun t : ℝ => a1 * t ^ 2 / 2) ((a1 * (2 * t ^ 1)) / 2) t :=
        ((hasDerivAt_pow 2 t).const_mul a1).div_const 2
      have h3 : HasDerivAt (fun t : ℝ => a2 * t ^ 3 / 3) ((a2 * (3 * t ^ 2)) / 3) t :=
        ((hasDerivAt_pow 3 t).const_mul a2).div_const 3
      have h4 : HasDerivAt (fun t : ℝ => a3 * t ^ 4 / 4) ((a3 * (4 * t ^ 3)) / 4) t :=
        ((hasDerivAt_pow 4 t).const_mul a3).div_const 4
      convert ((h1.add h2).add h3).add h4 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (H.continuous.intervalIntegrable (-T) T)]
    dsimp only [F]
    ring
  have hvol : MeasureTheory.volume.real (Set.Icc (-T) T) = 2 * T := by
    rw [MeasureTheory.Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ T - -T)]
    ring
  rw [hLHS, MeasureTheory.setAverage_eq, hvol, hint, smul_eq_mul]
  have h2T : 2 * T ≠ 0 := by linarith
  field_simp [h2T]
