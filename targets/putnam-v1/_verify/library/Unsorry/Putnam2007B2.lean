import Mathlib

open Set Nat Function

theorem putnam_2007_b2 (f : ℝ → ℝ)
(hf : ContDiffOn ℝ 1 f (Icc 0 1))
(hfint : ∫ x in (0)..1, f x = 0)
(max : ℝ)
(heqmax : ∃ x ∈ Icc (0 : ℝ) 1, |deriv f x| = max)
(hmaxub : ∀ x ∈ Icc (0 : ℝ) 1, |deriv f x| ≤ max)
: (∀ α ∈ (Ioo (0 : ℝ) 1), |∫ x in (0)..α, f x| ≤ (1 / 8) * max) := by
  have hmax_nn : 0 ≤ max := by
    rcases heqmax with ⟨x, _, hx⟩
    rw [← hx]
    exact abs_nonneg _
  have hf_cont : ContinuousOn f (Icc 0 1) := hf.continuousOn
  have hf_deriv : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt f (deriv f c) c := by
    intro c hc
    have hnhds : Icc (0 : ℝ) 1 ∈ nhds c := Icc_mem_nhds hc.1 hc.2
    have hdiff : DifferentiableAt ℝ f c :=
      (hf.differentiableOn one_ne_zero c ⟨le_of_lt hc.1, le_of_lt hc.2⟩).differentiableAt hnhds
    exact hdiff.hasDerivAt
  have hlip : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f u - f v| ≤ max * |u - v| := by
    have hord : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u ≤ v → |f v - f u| ≤ max * (v - u) := by
      intro u hu v hv huv
      rcases eq_or_lt_of_le huv with rfl | hlt
      · simp
      · have hcont_uv : ContinuousOn f (Icc u v) :=
          hf_cont.mono (Icc_subset_Icc hu.1 hv.2)
        have hderiv_uv : ∀ c ∈ Ioo u v, HasDerivAt f (deriv f c) c := fun c hc =>
          hf_deriv c ⟨lt_of_le_of_lt hu.1 hc.1, lt_of_lt_of_le hc.2 hv.2⟩
        rcases exists_hasDerivAt_eq_slope f (deriv f) hlt hcont_uv hderiv_uv with ⟨c, hc, hslope⟩
        have hcIcc : c ∈ Icc (0 : ℝ) 1 :=
          ⟨le_trans hu.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hv.2⟩
        have hsub : f v - f u = deriv f c * (v - u) := by
          have hne : v - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
          exact (eq_div_iff hne).mp hslope |>.symm
        rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
        exact mul_le_mul_of_nonneg_right (hmaxub c hcIcc) (le_of_lt (sub_pos.mpr hlt))
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
      exact hord u hu v hv huv
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact hord v hv u hu hvu
  intro α hα
  have hαIcc : α ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hα.1, le_of_lt hα.2⟩
  have hid : Continuous (fun x : ℝ => x) := continuous_id
  have hint_0α : IntervalIntegrable f MeasureTheory.volume 0 α := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (le_of_lt hα.1)]
    exact hf_cont.mono (Icc_subset_Icc le_rfl (le_of_lt hα.2))
  have hint_α1 : IntervalIntegrable f MeasureTheory.volume α 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (le_of_lt hα.2)]
    exact hf_cont.mono (Icc_subset_Icc (le_of_lt hα.1) le_rfl)
  have hsplit : (∫ x in (0 : ℝ)..α, f x) + (∫ x in α..1, f x) = 0 := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_0α hint_α1, hfint]
  have hbd1 : |(∫ x in (0 : ℝ)..α, f x) - α * f α| ≤ max * α ^ 2 / 2 := by
    have heq : (∫ x in (0 : ℝ)..α, (f x - f α)) = (∫ x in (0 : ℝ)..α, f x) - α * f α := by
      rw [intervalIntegral.integral_sub hint_0α intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← heq]
    have habs : |∫ x in (0 : ℝ)..α, (f x - f α)| ≤ ∫ x in (0 : ℝ)..α, |f x - f α| :=
      intervalIntegral.abs_integral_le_integral_abs (le_of_lt hα.1)
    have hcont_abs : ContinuousOn (fun x => |f x - f α|) (uIcc 0 α) := by
      rw [uIcc_of_le (le_of_lt hα.1)]
      exact ((hf_cont.mono (Icc_subset_Icc le_rfl (le_of_lt hα.2))).sub continuousOn_const).abs
    have hcont_rhs : ContinuousOn (fun x => max * (α - x)) (uIcc 0 α) :=
      continuousOn_const.mul (continuousOn_const.sub continuousOn_id)
    have hmono : (∫ x in (0 : ℝ)..α, |f x - f α|) ≤ ∫ x in (0 : ℝ)..α, max * (α - x) := by
      refine intervalIntegral.integral_mono_on (le_of_lt hα.1)
        hcont_abs.intervalIntegrable hcont_rhs.intervalIntegrable ?_
      intro x hx
      have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, le_trans hx.2 (le_of_lt hα.2)⟩
      have h1 := hlip x hxIcc α hαIcc
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub] at h1
      exact h1
    have hcalc : (∫ x in (0 : ℝ)..α, max * (α - x)) = max * α ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const (hid.intervalIntegrable 0 α),
        intervalIntegral.integral_const, integral_id]
      simp only [sub_zero, smul_eq_mul, zero_pow (by norm_num : 2 ≠ 0)]
      ring
    linarith
  have hbd2 : |(∫ x in α..1, f x) - (1 - α) * f α| ≤ max * (1 - α) ^ 2 / 2 := by
    have heq : (∫ x in α..1, (f x - f α)) = (∫ x in α..1, f x) - (1 - α) * f α := by
      rw [intervalIntegral.integral_sub hint_α1 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    rw [← heq]
    have habs : |∫ x in α..1, (f x - f α)| ≤ ∫ x in α..1, |f x - f α| :=
      intervalIntegral.abs_integral_le_integral_abs (le_of_lt hα.2)
    have hcont_abs : ContinuousOn (fun x => |f x - f α|) (uIcc α 1) := by
      rw [uIcc_of_le (le_of_lt hα.2)]
      exact ((hf_cont.mono (Icc_subset_Icc (le_of_lt hα.1) le_rfl)).sub continuousOn_const).abs
    have hcont_rhs : ContinuousOn (fun x => max * (x - α)) (uIcc α 1) :=
      continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
    have hmono : (∫ x in α..1, |f x - f α|) ≤ ∫ x in α..1, max * (x - α) := by
      refine intervalIntegral.integral_mono_on (le_of_lt hα.2)
        hcont_abs.intervalIntegrable hcont_rhs.intervalIntegrable ?_
      intro x hx
      have hxIcc : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans (le_of_lt hα.1) hx.1, hx.2⟩
      have h1 := hlip x hxIcc α hαIcc
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at h1
      exact h1
    have hcalc : (∫ x in α..1, max * (x - α)) = max * (1 - α) ^ 2 / 2 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hid.intervalIntegrable α 1) intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    linarith
  have hcomb : (∫ x in (0 : ℝ)..α, f x) =
      (1 - α) * ((∫ x in (0 : ℝ)..α, f x) - α * f α) -
      α * ((∫ x in α..1, f x) - (1 - α) * f α) := by
    have hneg : ∫ x in α..1, f x = -(∫ x in (0 : ℝ)..α, f x) := by linarith
    rw [hneg]
    ring
  have htri : |∫ x in (0 : ℝ)..α, f x| ≤
      (1 - α) * |(∫ x in (0 : ℝ)..α, f x) - α * f α| +
      α * |(∫ x in α..1, f x) - (1 - α) * f α| := by
    calc |∫ x in (0 : ℝ)..α, f x|
        = |(1 - α) * ((∫ x in (0 : ℝ)..α, f x) - α * f α) -
            α * ((∫ x in α..1, f x) - (1 - α) * f α)| := congrArg abs hcomb
      _ ≤ |(1 - α) * ((∫ x in (0 : ℝ)..α, f x) - α * f α)| +
          |α * ((∫ x in α..1, f x) - (1 - α) * f α)| := abs_sub _ _
      _ = (1 - α) * |(∫ x in (0 : ℝ)..α, f x) - α * f α| +
          α * |(∫ x in α..1, f x) - (1 - α) * f α| := by
            rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hα.2), abs_of_pos hα.1]
  have h1 : (1 - α) * |(∫ x in (0 : ℝ)..α, f x) - α * f α| ≤ (1 - α) * (max * α ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hbd1 (by linarith [hα.2])
  have h2 : α * |(∫ x in α..1, f x) - (1 - α) * f α| ≤ α * (max * (1 - α) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hbd2 (le_of_lt hα.1)
  have hquad : (1 - α) * (max * α ^ 2 / 2) + α * (max * (1 - α) ^ 2 / 2) ≤ (1 / 8) * max := by
    have hsq : 0 ≤ (α - 1 / 2) ^ 2 := sq_nonneg _
    have hprod : α * (1 - α) ≤ 1 / 4 := by nlinarith
    have hsum : (1 - α) * (max * α ^ 2 / 2) + α * (max * (1 - α) ^ 2 / 2) =
        max * (α * (1 - α)) / 2 := by ring
    rw [hsum]
    nlinarith
  linarith
