import Mathlib

open Topology Filter

theorem putnam_2000_a4 : ∃ y : ℝ, Tendsto (fun B : ℝ => ∫ x in Set.Ioo 0 B, Real.sin x * Real.sin (x ^ 2)) atTop (𝓝 y) := by
  let g : ℝ → ℝ := fun x => Real.sin x * Real.sin (x ^ 2)
  let G : ℝ → ℝ := fun x =>
    -(Real.sin x * Real.cos (x ^ 2)) / (2 * x) + (Real.cos x * Real.sin (x ^ 2)) / (4 * x ^ 2)
  let R : ℝ → ℝ := fun x =>
    (Real.sin x * Real.cos (x ^ 2)) / (2 * x ^ 2) -
    (Real.sin x * Real.sin (x ^ 2)) / (4 * x ^ 2) -
    (Real.cos x * Real.sin (x ^ 2)) / (2 * x ^ 3)
  have hG_deriv : ∀ x : ℝ, x ≠ 0 → HasDerivAt G (g x + R x) x := by
    intro x hx
    have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
    have h4x2 : 4 * x ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hcos_sq := hsq.cos
    have hsin_sq := hsq.sin
    have hnum1 := ((Real.hasDerivAt_sin x).mul hcos_sq).neg
    have hden1 : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hterm1 := hnum1.div hden1 h2x
    have hnum2 := (Real.hasDerivAt_cos x).mul hsin_sq
    have hden2 : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (8 * x) x := by
      have h := hsq.const_mul (4 : ℝ)
      convert h using 1
      ring
    have hterm2 := hnum2.div hden2 h4x2
    have hsum := hterm1.add hterm2
    convert hsum using 1
    dsimp only [g, R]
    simp only [Pi.neg_apply, Pi.mul_apply]
    field_simp [hx]
    ring
  have hR_cont : ContinuousOn R (Set.Ioi 0) := by
    have h1 : ContinuousOn (fun x : ℝ => (Real.sin x * Real.cos (x ^ 2)) / (2 * x ^ 2)) (Set.Ioi 0) := by
      refine ((Real.continuous_sin.mul (Real.continuous_cos.comp (continuous_pow 2))).continuousOn).div
        (continuousOn_const.mul (continuousOn_pow 2)) ?_
      intro x hx
      have hx' : 0 < x := hx
      positivity
    have h2 : ContinuousOn (fun x : ℝ => (Real.sin x * Real.sin (x ^ 2)) / (4 * x ^ 2)) (Set.Ioi 0) := by
      refine ((Real.continuous_sin.mul (Real.continuous_sin.comp (continuous_pow 2))).continuousOn).div
        (continuousOn_const.mul (continuousOn_pow 2)) ?_
      intro x hx
      have hx' : 0 < x := hx
      positivity
    have h3 : ContinuousOn (fun x : ℝ => (Real.cos x * Real.sin (x ^ 2)) / (2 * x ^ 3)) (Set.Ioi 0) := by
      refine ((Real.continuous_cos.mul (Real.continuous_sin.comp (continuous_pow 2))).continuousOn).div
        (continuousOn_const.mul (continuousOn_pow 3)) ?_
      intro x hx
      have hx' : 0 < x := hx
      positivity
    exact (h1.sub h2).sub h3
  have hR_int : MeasureTheory.IntegrableOn R (Set.Ioi 1) := by
    have hdom : MeasureTheory.IntegrableOn (fun x : ℝ => 2 * x ^ (-2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)).const_mul 2
    refine hdom.mono' ((hR_cont.mono (Set.Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx_pos : (0 : ℝ) < x := by linarith
    have hs1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    have hc1 : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
    have hs2 : |Real.sin (x ^ 2)| ≤ 1 := Real.abs_sin_le_one (x ^ 2)
    have hc2 : |Real.cos (x ^ 2)| ≤ 1 := Real.abs_cos_le_one (x ^ 2)
    have hprod1 : |Real.sin x * Real.cos (x ^ 2)| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (Real.sin x), abs_nonneg (Real.cos (x ^ 2))]
    have hprod2 : |Real.sin x * Real.sin (x ^ 2)| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (Real.sin x), abs_nonneg (Real.sin (x ^ 2))]
    have hprod3 : |Real.cos x * Real.sin (x ^ 2)| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (Real.cos x), abs_nonneg (Real.sin (x ^ 2))]
    have hterm1 : |(Real.sin x * Real.cos (x ^ 2)) / (2 * x ^ 2)| ≤ 1 / (2 * x ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * x ^ 2)]
      exact div_le_div_of_nonneg_right hprod1 (by positivity)
    have hterm2 : |(Real.sin x * Real.sin (x ^ 2)) / (4 * x ^ 2)| ≤ 1 / (4 * x ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * x ^ 2)]
      exact div_le_div_of_nonneg_right hprod2 (by positivity)
    have hterm3 : |(Real.cos x * Real.sin (x ^ 2)) / (2 * x ^ 3)| ≤ 1 / (2 * x ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * x ^ 3)]
      calc |Real.cos x * Real.sin (x ^ 2)| / (2 * x ^ 3)
          ≤ 1 / (2 * x ^ 3) := div_le_div_of_nonneg_right hprod3 (by positivity)
        _ ≤ 1 / (2 * x ^ 2) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            nlinarith [sq_pos_of_pos hx_pos]
    have htri : |R x| ≤ 1 / (2 * x ^ 2) + 1 / (4 * x ^ 2) + 1 / (2 * x ^ 2) := by
      dsimp only [R]
      calc |(Real.sin x * Real.cos (x ^ 2)) / (2 * x ^ 2) -
            (Real.sin x * Real.sin (x ^ 2)) / (4 * x ^ 2) -
            (Real.cos x * Real.sin (x ^ 2)) / (2 * x ^ 3)|
          ≤ |(Real.sin x * Real.cos (x ^ 2)) / (2 * x ^ 2) -
            (Real.sin x * Real.sin (x ^ 2)) / (4 * x ^ 2)| +
            |(Real.cos x * Real.sin (x ^ 2)) / (2 * x ^ 3)| := abs_sub _ _
        _ ≤ |(Real.sin x * Real.cos (x ^ 2)) / (2 * x ^ 2)| +
            |(Real.sin x * Real.sin (x ^ 2)) / (4 * x ^ 2)| +
            |(Real.cos x * Real.sin (x ^ 2)) / (2 * x ^ 3)| := by
            linarith [abs_sub ((Real.sin x * Real.cos (x ^ 2)) / (2 * x ^ 2))
              ((Real.sin x * Real.sin (x ^ 2)) / (4 * x ^ 2))]
        _ ≤ 1 / (2 * x ^ 2) + 1 / (4 * x ^ 2) + 1 / (2 * x ^ 2) := by linarith
    have hrpow : 2 * x ^ (-2 : ℝ) = 2 / x ^ 2 := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hx_pos),
        Real.rpow_natCast, div_eq_mul_inv]
    rw [Real.norm_eq_abs, hrpow]
    have hcmp : 1 / (2 * x ^ 2) + 1 / (4 * x ^ 2) + 1 / (2 * x ^ 2) = 5 / (4 * x ^ 2) := by
      field_simp [ne_of_gt hx_pos]
      ring
    have hle2 : 5 / (4 * x ^ 2) ≤ 2 / x ^ 2 := by
      have : 0 < x ^ 2 := sq_pos_of_pos hx_pos
      rw [div_le_div_iff₀ (by positivity) this]
      linarith
    linarith
  have hG_zero : Tendsto G atTop (𝓝 0) := by
    have hbound : ∀ᶠ B : ℝ in atTop, ‖G B‖ ≤ B⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with B hB
      have hB_pos : 0 < B := by linarith
      have hs1 : |Real.sin B| ≤ 1 := Real.abs_sin_le_one B
      have hc1 : |Real.cos B| ≤ 1 := Real.abs_cos_le_one B
      have hs2 : |Real.sin (B ^ 2)| ≤ 1 := Real.abs_sin_le_one (B ^ 2)
      have hc2 : |Real.cos (B ^ 2)| ≤ 1 := Real.abs_cos_le_one (B ^ 2)
      have hp1 : |Real.sin B * Real.cos (B ^ 2)| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (Real.sin B), abs_nonneg (Real.cos (B ^ 2))]
      have hp2 : |Real.cos B * Real.sin (B ^ 2)| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (Real.cos B), abs_nonneg (Real.sin (B ^ 2))]
      have ht1 : |-(Real.sin B * Real.cos (B ^ 2)) / (2 * B)| ≤ 1 / (2 * B) := by
        rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * B)]
        exact div_le_div_of_nonneg_right hp1 (by positivity)
      have ht2 : |(Real.cos B * Real.sin (B ^ 2)) / (4 * B ^ 2)| ≤ 1 / (4 * B) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 4 * B ^ 2)]
        calc |Real.cos B * Real.sin (B ^ 2)| / (4 * B ^ 2)
            ≤ 1 / (4 * B ^ 2) := div_le_div_of_nonneg_right hp2 (by positivity)
          _ ≤ 1 / (4 * B) := by
              apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
              nlinarith
      rw [Real.norm_eq_abs]
      have htri : |G B| ≤ 1 / (2 * B) + 1 / (4 * B) := by
        dsimp only [G]
        calc |-(Real.sin B * Real.cos (B ^ 2)) / (2 * B) +
              (Real.cos B * Real.sin (B ^ 2)) / (4 * B ^ 2)|
            ≤ |-(Real.sin B * Real.cos (B ^ 2)) / (2 * B)| +
              |(Real.cos B * Real.sin (B ^ 2)) / (4 * B ^ 2)| := abs_add_le _ _
          _ ≤ 1 / (2 * B) + 1 / (4 * B) := add_le_add ht1 ht2
      have hcmp : 1 / (2 * B) + 1 / (4 * B) ≤ B⁻¹ := by
        rw [← one_div]
        have hrew : 1 / (2 * B) + 1 / (4 * B) = 3 / (4 * B) := by
          field_simp [ne_of_gt hB_pos]
          ring
        rw [hrew, div_le_div_iff₀ (by positivity) hB_pos]
        linarith
      exact le_trans htri hcmp
    exact squeeze_zero_norm' hbound tendsto_inv_atTop_zero
  have hR_lim : Tendsto (fun B : ℝ => ∫ x in (1 : ℝ)..B, R x) atTop (𝓝 (∫ x in Set.Ioi 1, R x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hR_int tendsto_id
  have hg_cont : Continuous g := Real.continuous_sin.mul (Real.continuous_sin.comp (continuous_pow 2))
  have hformula : ∀ᶠ B : ℝ in atTop,
      (∫ x in Set.Ioo 0 B, g x) =
      ((∫ x in (0 : ℝ)..1, g x) - G 1) + G B - ∫ x in (1 : ℝ)..B, R x := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with B hB
    have h0B : (0 : ℝ) ≤ B := by linarith
    have h1 : (∫ x in Set.Ioo 0 B, g x) = ∫ x in (0 : ℝ)..B, g x := by
      rw [intervalIntegral.integral_of_le h0B, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have h2 : (∫ x in (0 : ℝ)..B, g x) = (∫ x in (0 : ℝ)..1, g x) + ∫ x in (1 : ℝ)..B, g x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 1) (hg_cont.intervalIntegrable 1 B)).symm
    have hR_int1B : IntervalIntegrable R MeasureTheory.volume 1 B :=
      (hR_cont.mono (fun x hx => by
        show 0 < x
        linarith [hx.1])).intervalIntegrable_of_Icc hB
    have hftc : (∫ x in (1 : ℝ)..B, (g x + R x)) = G B - G 1 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
        ((hg_cont.intervalIntegrable 1 B).add hR_int1B)
      intro x hx
      rw [Set.uIcc_of_le hB] at hx
      exact hG_deriv x (by linarith [hx.1])
    have hsplit : (∫ x in (1 : ℝ)..B, (g x + R x)) =
        (∫ x in (1 : ℝ)..B, g x) + ∫ x in (1 : ℝ)..B, R x :=
      intervalIntegral.integral_add (hg_cont.intervalIntegrable 1 B) hR_int1B
    linarith
  refine ⟨(∫ x in (0 : ℝ)..1, g x) - G 1 - ∫ x in Set.Ioi 1, R x, ?_⟩
  have hlim : Tendsto (fun B : ℝ => ((∫ x in (0 : ℝ)..1, g x) - G 1) + G B - ∫ x in (1 : ℝ)..B, R x)
      atTop (𝓝 (((∫ x in (0 : ℝ)..1, g x) - G 1) + 0 - ∫ x in Set.Ioi 1, R x)) :=
    (tendsto_const_nhds.add hG_zero).sub hR_lim
  rw [add_zero] at hlim
  exact hlim.congr' (hformula.mono fun B h => h.symm)
