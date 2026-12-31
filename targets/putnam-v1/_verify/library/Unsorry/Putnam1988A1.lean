import Mathlib

open MeasureTheory
abbrev putnam_1988_a1_solution : ℝ := 6

theorem putnam_1988_a1 (R : Set (Fin 2 → ℝ))
    (hR : R = {p | |p 0| - |p 1| ≤ 1 ∧ |p 1| ≤ 1}) :
    (volume R).toReal = putnam_1988_a1_solution := by
  subst hR
  let S : Set (ℝ × ℝ) := {q | |q.1| - |q.2| ≤ 1 ∧ |q.2| ≤ 1}
  have hS_meas : MeasurableSet S := by
    have h1 : IsClosed {q : ℝ × ℝ | |q.1| - |q.2| ≤ 1} :=
      isClosed_le ((continuous_abs.comp continuous_fst).sub (continuous_abs.comp continuous_snd))
        continuous_const
    have h2 : IsClosed {q : ℝ × ℝ | |q.2| ≤ 1} :=
      isClosed_le (continuous_abs.comp continuous_snd) continuous_const
    exact (h1.inter h2).measurableSet
  have hpre : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹' S =
      {p : Fin 2 → ℝ | |p 0| - |p 1| ≤ 1 ∧ |p 1| ≤ 1} := by
    ext p
    rfl
  have hvol_eq : volume {p : Fin 2 → ℝ | |p 0| - |p 1| ≤ 1 ∧ |p 1| ≤ 1} = volume S := by
    rw [← hpre]
    exact (volume_preserving_finTwoArrow ℝ).measure_preimage hS_meas.nullMeasurableSet
  have hslice : ∀ y : ℝ, volume {x : ℝ | (x, y) ∈ S} =
      (Set.Icc (-1 : ℝ) 1).indicator (fun y => ENNReal.ofReal (2 + 2 * |y|)) y := by
    intro y
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hy]
      have hy' : |y| ≤ 1 := abs_le.mpr hy
      have hset : {x : ℝ | (x, y) ∈ S} = Set.Icc (-(1 + |y|)) (1 + |y|) := by
        ext x
        simp only [S, Set.mem_setOf_eq, Set.mem_Icc]
        constructor
        · rintro ⟨h1, _⟩
          exact abs_le.mp (by linarith)
        · intro hx
          have h1' : |x| ≤ 1 + |y| := abs_le.mpr hx
          exact ⟨by linarith, hy'⟩
      rw [hset, Real.volume_Icc]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hy]
      have hnot : ¬ |y| ≤ 1 := fun h => hy (abs_le.mp h)
      have hset : {x : ℝ | (x, y) ∈ S} = ∅ := by
        ext x
        simp only [S, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hnot h.2
      rw [hset, measure_empty]
  have hcont : Continuous (fun y : ℝ => 2 + 2 * |y|) :=
    continuous_const.add (continuous_const.mul continuous_abs)
  have hint_eval : ∫ y in Set.Icc (-1 : ℝ) 1, (2 + 2 * |y|) = 6 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
    have hleft : ∫ y in (-1 : ℝ)..0, (2 + 2 * |y|) = 3 := by
      have hcongr : ∀ y ∈ Set.uIcc (-1 : ℝ) 0, 2 + 2 * |y| = 2 - 2 * y := by
        intro y hy
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hy
        rw [abs_of_nonpos hy.2]
        ring
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ y ∈ Set.uIcc (-1 : ℝ) 0,
          HasDerivAt (fun t : ℝ => 2 * t - t * t) (2 - 2 * y) y := by
        intro y _
        have h := ((hasDerivAt_id y).const_mul 2).sub ((hasDerivAt_id y).mul (hasDerivAt_id y))
        convert h using 1
        simp only [id_eq]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable (-1) 0)]
      norm_num
    have hright : ∫ y in (0 : ℝ)..1, (2 + 2 * |y|) = 3 := by
      have hcongr : ∀ y ∈ Set.uIcc (0 : ℝ) 1, 2 + 2 * |y| = 2 + 2 * y := by
        intro y hy
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
        rw [abs_of_nonneg hy.1]
      rw [intervalIntegral.integral_congr hcongr]
      have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => 2 * t + t * t) (2 + 2 * y) y := by
        intro y _
        have h := ((hasDerivAt_id y).const_mul 2).add ((hasDerivAt_id y).mul (hasDerivAt_id y))
        convert h using 1
        simp only [id_eq]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
      norm_num
    linarith
  have hvolS : volume S = ENNReal.ofReal 6 := by
    change (volume.prod volume) S = ENNReal.ofReal 6
    rw [Measure.prod_apply_symm hS_meas]
    rw [lintegral_congr fun y =>
      show volume ((fun x : ℝ => (x, y)) ⁻¹' S) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun y => ENNReal.ofReal (2 + 2 * |y|)) y from hslice y]
    rw [lintegral_indicator measurableSet_Icc]
    have hint : IntegrableOn (fun y : ℝ => 2 + 2 * |y|) (Set.Icc (-1 : ℝ) 1) :=
      hcont.continuousOn.integrableOn_compact isCompact_Icc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)] (fun y : ℝ => 2 + 2 * |y|) :=
      Filter.Eventually.of_forall fun _ => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hint_eval]
  rw [hvol_eq, hvolS, ENNReal.toReal_ofReal (by norm_num)]
