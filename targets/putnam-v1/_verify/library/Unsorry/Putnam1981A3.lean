import Mathlib

open Topology Filter Set Polynomial Function
abbrev putnam_1981_a3_solution : Prop := False

private lemma exp_diff_div_nonneg (y x : ℝ) : 0 ≤ (Real.exp x - Real.exp y) / (x - y) := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (le_of_lt (Real.exp_strictMono hlt))) (by linarith)
  · simp
  · exact div_nonneg (sub_nonneg.mpr (le_of_lt (Real.exp_strictMono hgt))) (by linarith)

private lemma exp_diff_div_le {t y x : ℝ} (hy : y < t) (hx : x < t) :
    (Real.exp x - Real.exp y) / (x - y) ≤ Real.exp t := by
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hmvt := exists_hasDerivAt_eq_slope Real.exp (fun u => Real.exp u) hlt
      (Real.continuous_exp.continuousOn) (fun u _ => Real.hasDerivAt_exp u)
    rcases hmvt with ⟨c, ⟨_, hcx⟩, hc⟩
    rw [← hc]
    exact Real.exp_le_exp.mpr (le_of_lt (lt_trans hcx hx))
  · simp only [sub_self, div_zero]
    exact le_of_lt (Real.exp_pos t)
  · have hsym : (Real.exp x - Real.exp y) / (x - y) = (Real.exp y - Real.exp x) / (y - x) := by
      have hne : x - y ≠ 0 := by linarith
      have hne' : y - x ≠ 0 := by linarith
      field_simp [hne, hne']
      ring
    rw [hsym]
    have hmvt := exists_hasDerivAt_eq_slope Real.exp (fun u => Real.exp u) hgt
      (Real.continuous_exp.continuousOn) (fun u _ => Real.hasDerivAt_exp u)
    rcases hmvt with ⟨c, ⟨_, hcy⟩, hc⟩
    rw [← hc]
    exact Real.exp_le_exp.mpr (le_of_lt (lt_trans hcy hy))

theorem putnam_1981_a3 (f : ℝ → ℝ)
(hf : f = fun t : ℝ => Real.exp (-t) * ∫ y in (Ico 0 t), ∫ x in (Ico 0 t), (Real.exp x - Real.exp y) / (x - y))
: (∃ L : ℝ, Tendsto f atTop (𝓝 L)) ↔ putnam_1981_a3_solution := by
  subst hf
  simp only [putnam_1981_a3_solution, iff_false, not_exists]
  intro L hL
  have hbound : ∀ t : ℝ, 4 ≤ t →
      (Real.exp (-1) / 2) * (Real.log t - Real.log 2) ≤
      Real.exp (-t) * ∫ y in Ico 0 t, ∫ x in Ico 0 t, (Real.exp x - Real.exp y) / (x - y) := by
    intro t ht
    let μ := MeasureTheory.volume.restrict (Ico (0 : ℝ) t)
    have hfin : MeasureTheory.IsFiniteMeasure μ := by
      refine ⟨?_⟩
      simp only [μ, MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    have hK_meas : Measurable (fun p : ℝ × ℝ => (Real.exp p.2 - Real.exp p.1) / (p.2 - p.1)) := by
      fun_prop
    have hK_prod_int : MeasureTheory.Integrable
        (fun p : ℝ × ℝ => (Real.exp p.2 - Real.exp p.1) / (p.2 - p.1)) (μ.prod μ) := by
      refine MeasureTheory.Integrable.of_bound hK_meas.aestronglyMeasurable (Real.exp t) ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ Ico (0 : ℝ) t ×ˢ Ico (0 : ℝ) t := by
        dsimp only [μ]
        rw [MeasureTheory.Measure.prod_restrict]
        exact MeasureTheory.ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
      filter_upwards [hae] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (exp_diff_div_nonneg p.1 p.2)]
      exact exp_diff_div_le hp.1.2 hp.2.2
    have houter_int : MeasureTheory.IntegrableOn
        (fun y : ℝ => ∫ x in Ico 0 t, (Real.exp x - Real.exp y) / (x - y)) (Ico 0 t) :=
      hK_prod_int.integral_prod_left
    have hinner_int : ∀ y ∈ Ico (0 : ℝ) t, MeasureTheory.IntegrableOn
        (fun x : ℝ => (Real.exp x - Real.exp y) / (x - y)) (Ico 0 t) := by
      intro y hy
      have hm : Measurable (fun x : ℝ => (Real.exp x - Real.exp y) / (x - y)) := by fun_prop
      refine MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable (Real.exp t) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ico] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (exp_diff_div_nonneg y x)]
      exact exp_diff_div_le hy.2 hx.2
    have hinner_ge : ∀ y ∈ Ico (0 : ℝ) (t - 2),
        Real.exp (t - 1) / (2 * (t - y)) ≤
        ∫ x in Ico 0 t, (Real.exp x - Real.exp y) / (x - y) := by
      intro y hy
      have hy_in : y ∈ Ico (0 : ℝ) t := ⟨hy.1, by linarith [hy.2]⟩
      have hsub : Ico (t - 1) t ⊆ Ico (0 : ℝ) t := fun x hx => ⟨by linarith [hx.1], hx.2⟩
      have hmono1 : ∫ x in Ico (t - 1) t, (Real.exp x - Real.exp y) / (x - y) ≤
          ∫ x in Ico 0 t, (Real.exp x - Real.exp y) / (x - y) :=
        MeasureTheory.setIntegral_mono_set (hinner_int y hy_in)
          (Filter.Eventually.of_forall fun x => exp_diff_div_nonneg y x)
          (Filter.Eventually.of_forall fun x hx => hsub hx)
      have hconst_le : ∀ x ∈ Ico (t - 1) t,
          Real.exp (t - 1) / (2 * (t - y)) ≤ (Real.exp x - Real.exp y) / (x - y) := by
        intro x hx
        have hxy_pos : 0 < x - y := by linarith [hx.1, hy.2]
        have hty_pos : 0 < t - y := by linarith [hy.2]
        have hxy_le : x - y ≤ t - y := by linarith [hx.2]
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hexp_y : Real.exp y ≤ Real.exp (t - 1) / 2 := by
          have h1 : Real.exp y ≤ Real.exp (t - 2) := Real.exp_le_exp.mpr (by linarith [hy.2])
          have h2 : Real.exp (t - 1) = Real.exp (t - 2) * Real.exp 1 := by
            rw [← Real.exp_add]; congr 1; ring
          have h3 : Real.exp (t - 2) * 2 ≤ Real.exp (t - 2) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left he2 (le_of_lt (Real.exp_pos _))
          linarith
        have hnum : Real.exp (t - 1) / 2 ≤ Real.exp x - Real.exp y := by
          have : Real.exp (t - 1) ≤ Real.exp x := Real.exp_le_exp.mpr hx.1
          linarith
        calc Real.exp (t - 1) / (2 * (t - y))
            = (Real.exp (t - 1) / 2) / (t - y) := by rw [div_div]
          _ ≤ (Real.exp (t - 1) / 2) / (x - y) :=
              div_le_div_of_nonneg_left (by positivity) hxy_pos hxy_le
          _ ≤ (Real.exp x - Real.exp y) / (x - y) :=
              div_le_div_of_nonneg_right hnum (le_of_lt hxy_pos)
      have hconst_int : MeasureTheory.IntegrableOn
          (fun _ : ℝ => Real.exp (t - 1) / (2 * (t - y))) (Ico (t - 1) t) := by
        refine MeasureTheory.integrableOn_const ?_
        rw [Real.volume_Ico]
        exact ENNReal.ofReal_lt_top.ne
      have hmono2 : ∫ _x in Ico (t - 1) t, Real.exp (t - 1) / (2 * (t - y)) ≤
          ∫ x in Ico (t - 1) t, (Real.exp x - Real.exp y) / (x - y) :=
        MeasureTheory.setIntegral_mono_on hconst_int ((hinner_int y hy_in).mono_set hsub)
          measurableSet_Ico hconst_le
      have hval : ∫ _x in Ico (t - 1) t, Real.exp (t - 1) / (2 * (t - y)) =
          Real.exp (t - 1) / (2 * (t - y)) := by
        rw [MeasureTheory.setIntegral_const, Real.volume_real_Ico_of_le (by linarith)]
        simp
      linarith
    have houter_sub : Ico (0 : ℝ) (t - 2) ⊆ Ico (0 : ℝ) t := fun y hy => ⟨hy.1, by linarith [hy.2]⟩
    have houter_nn : ∀ y : ℝ, 0 ≤ ∫ x in Ico 0 t, (Real.exp x - Real.exp y) / (x - y) := fun y =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ico fun x _ => exp_diff_div_nonneg y x
    have hmono_out1 : ∫ y in Ico 0 (t - 2), ∫ x in Ico 0 t, (Real.exp x - Real.exp y) / (x - y) ≤
        ∫ y in Ico 0 t, ∫ x in Ico 0 t, (Real.exp x - Real.exp y) / (x - y) :=
      MeasureTheory.setIntegral_mono_set houter_int (Filter.Eventually.of_forall houter_nn)
        (Filter.Eventually.of_forall fun y hy => houter_sub hy)
    have hlow_cont : ContinuousOn (fun y : ℝ => Real.exp (t - 1) / (2 * (t - y))) (Icc 0 (t - 2)) := by
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) ?_
      intro y hy
      change 2 * (t - y) ≠ 0
      linarith [hy.2]
    have hlow_int : MeasureTheory.IntegrableOn
        (fun y : ℝ => Real.exp (t - 1) / (2 * (t - y))) (Ico 0 (t - 2)) :=
      (hlow_cont.integrableOn_Icc).mono_set Ico_subset_Icc_self
    have hmono_out2 : ∫ y in Ico 0 (t - 2), Real.exp (t - 1) / (2 * (t - y)) ≤
        ∫ y in Ico 0 (t - 2), ∫ x in Ico 0 t, (Real.exp x - Real.exp y) / (x - y) :=
      MeasureTheory.setIntegral_mono_on hlow_int (houter_int.mono_set houter_sub)
        measurableSet_Ico hinner_ge
    have hftc : ∫ y in Ico 0 (t - 2), Real.exp (t - 1) / (2 * (t - y)) =
        (Real.exp (t - 1) / 2) * (Real.log t - Real.log 2) := by
      rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ t - 2)]
      let G : ℝ → ℝ := fun y => -(Real.exp (t - 1) / 2) * Real.log (t - y)
      have hG : ∀ y ∈ uIcc (0 : ℝ) (t - 2),
          HasDerivAt G (Real.exp (t - 1) / (2 * (t - y))) y := by
        intro y hy
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t - 2)] at hy
        have hty : t - y ≠ 0 := by linarith [hy.2]
        have hd1 : HasDerivAt (fun u : ℝ => t - u) (-1) y := by
          simpa using (hasDerivAt_const y t).sub (hasDerivAt_id y)
        have hd2 : HasDerivAt (fun u : ℝ => Real.log (t - u)) (-1 / (t - y)) y := hd1.log hty
        have hd3 := hd2.const_mul (-(Real.exp (t - 1) / 2))
        convert hd3 using 1
        field_simp [hty]
      have hint : IntervalIntegrable (fun y : ℝ => Real.exp (t - 1) / (2 * (t - y)))
          MeasureTheory.volume 0 (t - 2) :=
        hlow_cont.intervalIntegrable_of_Icc (by linarith)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
      dsimp only [G]
      have hsub2 : t - (t - 2) = 2 := by ring
      rw [hsub2, sub_zero]
      ring
    have hcomb : (Real.exp (t - 1) / 2) * (Real.log t - Real.log 2) ≤
        ∫ y in Ico 0 t, ∫ x in Ico 0 t, (Real.exp x - Real.exp y) / (x - y) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos (-t)))
    have hexp_eq : Real.exp (-t) * ((Real.exp (t - 1) / 2) * (Real.log t - Real.log 2)) =
        (Real.exp (-1) / 2) * (Real.log t - Real.log 2) := by
      have h1 : Real.exp (-t) * Real.exp (t - 1) = Real.exp (-1) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← h1]
      ring
    linarith
  rcases (Metric.tendsto_atTop.mp hL) 1 one_pos with ⟨M, hM⟩
  set t0 : ℝ := max (max M 4) (Real.exp (Real.log 2 + 2 * Real.exp 1 * (max L 0 + 2)))
  have ht0_geM : M ≤ t0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have ht0_ge4 : 4 ≤ t0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have ht0_geE : Real.exp (Real.log 2 + 2 * Real.exp 1 * (max L 0 + 2)) ≤ t0 := le_max_right _ _
  have hclose := hM t0 ht0_geM
  rw [Real.dist_eq] at hclose
  have hltL : Real.exp (-t0) *
      (∫ y in Ico 0 t0, ∫ x in Ico 0 t0, (Real.exp x - Real.exp y) / (x - y)) < L + 1 := by
    linarith [(abs_lt.mp hclose).2]
  have hlog_ge : Real.log 2 + 2 * Real.exp 1 * (max L 0 + 2) ≤ Real.log t0 := by
    calc Real.log 2 + 2 * Real.exp 1 * (max L 0 + 2)
        = Real.log (Real.exp (Real.log 2 + 2 * Real.exp 1 * (max L 0 + 2))) :=
          (Real.log_exp _).symm
      _ ≤ Real.log t0 := Real.log_le_log (Real.exp_pos _) ht0_geE
  have hgeL : max L 0 + 2 ≤ (Real.exp (-1) / 2) * (Real.log t0 - Real.log 2) := by
    have hmul := mul_le_mul_of_nonneg_left (show 2 * Real.exp 1 * (max L 0 + 2) ≤
      Real.log t0 - Real.log 2 by linarith) (by positivity : 0 ≤ Real.exp (-1) / 2)
    have hsimp : (Real.exp (-1) / 2) * (2 * Real.exp 1 * (max L 0 + 2)) = max L 0 + 2 := by
      have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      calc (Real.exp (-1) / 2) * (2 * Real.exp 1 * (max L 0 + 2))
          = (Real.exp (-1) * Real.exp 1) * (max L 0 + 2) := by ring
        _ = 1 * (max L 0 + 2) := by rw [h1]
        _ = max L 0 + 2 := one_mul _
    linarith
  have hge_main := hbound t0 ht0_ge4
  have hLmax : L ≤ max L 0 := le_max_left L 0
  linarith
