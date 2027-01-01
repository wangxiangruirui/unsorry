import Mathlib

open Metric Set EuclideanGeometry Filter Topology

theorem putnam_1970_b4 (x : ℝ → ℝ)
(hdiff : DifferentiableOn ℝ x (Set.Icc 0 1) ∧ DifferentiableOn ℝ (deriv x) (Set.Icc 0 1))
(hx : x 1 - x 0 = 1)
(hv : deriv x 0 = 0 ∧ deriv x 1 = 0)
(hs : ∀ t ∈ Set.Ioo 0 1, |deriv x t| ≤ 3/2)
: ∃ t ∈ Set.Icc 0 1, |(deriv (deriv x)) t| ≥ 9/2 := by
  by_contra hcontra
  push_neg at hcontra
  have hderiv_x : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt x (deriv x t) t := fun t ht =>
    (hdiff.1.differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hderiv_dx : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (deriv x) (deriv (deriv x) t) t := fun t ht =>
    (hdiff.2.differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hdx_left : ∀ t ∈ Ioo (0 : ℝ) 1, deriv x t < (9 / 2) * t := by
    intro t ht
    have hcont : ContinuousOn (deriv x) (Icc 0 t) :=
      hdiff.2.continuousOn.mono (Icc_subset_Icc_right ht.2.le)
    have hhd : ∀ u ∈ Ioo 0 t, HasDerivAt (deriv x) (deriv (deriv x) u) u := fun u hu =>
      hderiv_dx u ⟨hu.1, hu.2.trans ht.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv x) (deriv (deriv x)) ht.1 hcont hhd
    have hc_mem : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, (hc.2.trans ht.2).le⟩
    have hbd : deriv (deriv x) c < 9 / 2 := (abs_lt.mp (hcontra c hc_mem)).2
    rw [hv.1, sub_zero, sub_zero] at hslope
    have h1 : deriv x t / t < 9 / 2 := by linarith
    exact (div_lt_iff₀ ht.1).mp h1
  have hdx_right : ∀ t ∈ Ioo (0 : ℝ) 1, deriv x t < (9 / 2) * (1 - t) := by
    intro t ht
    have hcont : ContinuousOn (deriv x) (Icc t 1) :=
      hdiff.2.continuousOn.mono (Icc_subset_Icc_left ht.1.le)
    have hhd : ∀ u ∈ Ioo t 1, HasDerivAt (deriv x) (deriv (deriv x) u) u := fun u hu =>
      hderiv_dx u ⟨ht.1.trans hu.1, hu.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv x) (deriv (deriv x)) ht.2 hcont hhd
    have hc_mem : c ∈ Icc (0 : ℝ) 1 := ⟨(ht.1.trans hc.1).le, hc.2.le⟩
    have hbd : -(9 / 2 : ℝ) < deriv (deriv x) c := (abs_lt.mp (hcontra c hc_mem)).1
    rw [hv.2, zero_sub] at hslope
    have hpos : 0 < 1 - t := by linarith [ht.2]
    have h1 : -(9 / 2 : ℝ) < -(deriv x t) / (1 - t) := by linarith
    have h2 : -(9 / 2 : ℝ) * (1 - t) < -(deriv x t) := (lt_div_iff₀ hpos).mp h1
    linarith
  have hseg1 : x (1 / 3) - x 0 < 1 / 4 := by
    let F : ℝ → ℝ := fun t => (9 / 4) * t ^ 2 - x t
    have hFderiv : ∀ t ∈ Ioo (0 : ℝ) (1 / 3), HasDerivAt F ((9 / 2) * t - deriv x t) t := by
      intro t ht
      have h1 : HasDerivAt (fun u : ℝ => (9 / 4 : ℝ) * u ^ 2) ((9 / 2) * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (9 / 4 : ℝ) using 1
        ring
      exact h1.sub (hderiv_x t ⟨ht.1, by linarith [ht.2]⟩)
    have hFmono : StrictMonoOn F (Icc 0 (1 / 3)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 3))
      · exact (continuousOn_const.mul (continuousOn_pow 2)).sub
          (hdiff.1.continuousOn.mono (Icc_subset_Icc_right (by norm_num)))
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hFderiv t ht).deriv]
        have := hdx_left t ⟨ht.1, by linarith [ht.2]⟩
        linarith
    have hlt := hFmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) < 1 / 3)
    dsimp only [F] at hlt
    linarith
  have hseg2 : x (2 / 3) - x (1 / 3) ≤ 1 / 2 := by
    have hcont : ContinuousOn x (Icc (1 / 3) (2 / 3)) :=
      hdiff.1.continuousOn.mono (Icc_subset_Icc (by norm_num) (by norm_num))
    have hhd : ∀ t ∈ Ioo (1 / 3 : ℝ) (2 / 3), HasDerivAt x (deriv x t) t := fun t ht =>
      hderiv_x t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope x (deriv x) (by norm_num : (1 / 3 : ℝ) < 2 / 3) hcont hhd
    have hbd : deriv x c ≤ 3 / 2 := (abs_le.mp (hs c ⟨by linarith [hc.1], by linarith [hc.2]⟩)).2
    have h1 : (x (2 / 3) - x (1 / 3)) / (2 / 3 - 1 / 3) ≤ 3 / 2 := by linarith
    norm_num at h1
    linarith
  have hseg3 : x 1 - x (2 / 3) < 1 / 4 := by
    let G : ℝ → ℝ := fun t => -(9 / 4) * (1 - t) ^ 2 - x t
    have hGderiv : ∀ t ∈ Ioo (2 / 3 : ℝ) 1, HasDerivAt G ((9 / 2) * (1 - t) - deriv x t) t := by
      intro t ht
      have h1 : HasDerivAt (fun u : ℝ => -(9 / 4 : ℝ) * (1 - u) ^ 2) ((9 / 2) * (1 - t)) t := by
        have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
          ring
        convert (hsub.pow 2).const_mul (-(9 / 4 : ℝ)) using 1
        ring
      exact h1.sub (hderiv_x t ⟨by linarith [ht.1], ht.2⟩)
    have hGmono : StrictMonoOn G (Icc (2 / 3) 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc (2 / 3) 1)
      · exact (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).sub
          (hdiff.1.continuousOn.mono (Icc_subset_Icc_left (by norm_num)))
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hGderiv t ht).deriv]
        have := hdx_right t ⟨by linarith [ht.1], ht.2⟩
        linarith
    have hlt := hGmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (2 / 3 : ℝ) < 1)
    dsimp only [G] at hlt
    linarith
  linarith
