import Mathlib

open Set Nat Polynomial Filter Topology

private lemma exists_gt_neg_eps (y : ℝ → ℝ) (hy_diff : Differentiable ℝ y)
    {ε X₁ a : ℝ} (hε : 0 < ε) (ha : X₁ ≤ a)
    (hbound : ∀ x ≥ X₁, |(deriv y x) ^ 2 + (y x) ^ 3| < ε ^ 3 / 2) :
    ∃ t ∈ Set.Icc a (a + 4 / Real.sqrt ε), -ε < y t := by
  by_contra hcon
  push_neg at hcon
  set b : ℝ := a + 4 / Real.sqrt ε
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hab : a < b := by
    have : 0 < 4 / Real.sqrt ε := div_pos (by norm_num) hsqrt_pos
    linarith
  have hdy_sq : ∀ t ∈ Set.Icc a b, (-y t) ^ 3 / 2 < (deriv y t) ^ 2 := by
    intro t ht
    have hyt : y t ≤ -ε := hcon t ht
    have hbnd := hbound t (_root_.le_trans ha ht.1)
    have hlo : -(ε ^ 3 / 2) < (deriv y t) ^ 2 + (y t) ^ 3 := (abs_lt.mp hbnd).1
    have hu : ε ≤ -y t := by linarith
    have hu3 : ε ^ 3 ≤ (-y t) ^ 3 := pow_le_pow_left₀ (_root_.le_of_lt hε) hu 3
    have hcube : (y t) ^ 3 = -((-y t) ^ 3) := by ring
    linarith
  let g : ℝ → ℝ := fun t => (Real.sqrt (-y t))⁻¹
  let g' : ℝ → ℝ := fun t => deriv y t / (2 * (-y t) * Real.sqrt (-y t))
  have hg_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t := by
    intro t ht
    have hyt : y t ≤ -ε := hcon t ht
    have hu_pos : 0 < -y t := by linarith
    have hsu_pos : 0 < Real.sqrt (-y t) := Real.sqrt_pos.mpr hu_pos
    have hraw :=
      ((Real.hasDerivAt_sqrt hu_pos.ne').comp t (hy_diff t).hasDerivAt.neg).inv hsu_pos.ne'
    convert hraw using 1
    dsimp only [g', Function.comp_apply, Pi.neg_apply]
    have hsq : Real.sqrt (-y t) ^ 2 = -y t := Real.sq_sqrt (_root_.le_of_lt hu_pos)
    rw [hsq]
    field_simp [hsu_pos.ne', hu_pos.ne']
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun t ht =>
    (hg_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope g g' hab hg_cont (fun t ht => hg_deriv t (Set.Ioo_subset_Icc_self ht))
  have hc_Icc : c ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hc
  have hg'_sq : (1 / 3 : ℝ) ^ 2 < (g' c) ^ 2 := by
    have hyt : y c ≤ -ε := hcon c hc_Icc
    have hu_pos : 0 < -y c := by linarith
    have hsq : Real.sqrt (-y c) ^ 2 = -y c := Real.sq_sqrt (_root_.le_of_lt hu_pos)
    have hdyc := hdy_sq c hc_Icc
    have hgc_eq : (g' c) ^ 2 = (deriv y c) ^ 2 / (4 * (-y c) ^ 3) := by
      dsimp only [g']
      rw [div_pow, mul_pow, mul_pow, hsq]
      ring
    rw [hgc_eq]
    have hden_pos : 0 < 4 * (-y c) ^ 3 := by positivity
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hg'_abs : 1 / 3 < |g' c| := by
    have h1 : (1 / 3 : ℝ) ^ 2 < |g' c| ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (g' c)]
  have hba_eq : b - a = 4 / Real.sqrt ε := by dsimp only [b]; ring
  have hdiff_gt : 4 / (3 * Real.sqrt ε) < |g b - g a| := by
    have hgb : g b - g a = g' c * (b - a) := by
      have hne : b - a ≠ 0 := by linarith
      exact ((eq_div_iff hne).mp hslope).symm
    rw [hgb, abs_mul, abs_of_pos (by linarith : 0 < b - a), hba_eq]
    have hmul : (1 / 3 : ℝ) * (4 / Real.sqrt ε) < |g' c| * (4 / Real.sqrt ε) :=
      mul_lt_mul_of_pos_right hg'_abs (div_pos (by norm_num) hsqrt_pos)
    have heq : (1 / 3 : ℝ) * (4 / Real.sqrt ε) = 4 / (3 * Real.sqrt ε) := by ring
    linarith
  have hg_bounds : ∀ t ∈ Set.Icc a b, 0 < g t ∧ g t ≤ 1 / Real.sqrt ε := by
    intro t ht
    have hyt : y t ≤ -ε := hcon t ht
    have hu : ε ≤ -y t := by linarith
    have hsu_ge : Real.sqrt ε ≤ Real.sqrt (-y t) := Real.sqrt_le_sqrt hu
    have hsu_pos : 0 < Real.sqrt (-y t) := _root_.lt_of_lt_of_le hsqrt_pos hsu_ge
    refine ⟨inv_pos.mpr hsu_pos, ?_⟩
    rw [one_div]
    exact inv_anti₀ hsqrt_pos hsu_ge
  have hga := hg_bounds a ⟨le_rfl, _root_.le_of_lt hab⟩
  have hgb := hg_bounds b ⟨_root_.le_of_lt hab, le_rfl⟩
  have hdiff_le : |g b - g a| ≤ 1 / Real.sqrt ε := by
    rw [abs_le]
    constructor <;> linarith
  have hcontra_lt : 1 / Real.sqrt ε < 4 / (3 * Real.sqrt ε) := by
    have : 0 < 1 / (3 * Real.sqrt ε) := div_pos _root_.zero_lt_one (by positivity)
    have heq : 4 / (3 * Real.sqrt ε) - 1 / Real.sqrt ε = 1 / (3 * Real.sqrt ε) := by
      field_simp [hsqrt_pos.ne']
      ring
    linarith
  linarith

theorem putnam_1974_b2 (y : ℝ → ℝ)
(ycontdiff : ContDiff ℝ 1 y)
(limy : Tendsto (fun x : ℝ => (deriv y x)^2 + (y x)^3) atTop (𝓝 0))
: Tendsto y atTop (𝓝 0) ∧ Tendsto (deriv y) atTop (𝓝 0) := by
  have hy_diff : Differentiable ℝ y := ycontdiff.differentiable (by norm_num)
  have hy_cont : Continuous y := hy_diff.continuous
  have hy_tend : Tendsto y atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp limy (ε ^ 3 / 2) (by positivity)
    have hbound : ∀ x ≥ X₁, |(deriv y x) ^ 2 + (y x) ^ 3| < ε ^ 3 / 2 := by
      intro x hx
      simpa [Real.dist_eq] using hX₁ x hx
    obtain ⟨x₀, hx₀_Icc, hx₀_gt⟩ := exists_gt_neg_eps y hy_diff hε le_rfl hbound
    refine ⟨x₀, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    have hx_ge : X₁ ≤ x := _root_.le_trans hx₀_Icc.1 hx
    refine ⟨?_, ?_⟩
    · by_contra hle
      push_neg at hle
      obtain ⟨x₃, hx₃_Icc, hx₃_gt⟩ := exists_gt_neg_eps y hy_diff hε hx_ge hbound
      have hx₀_lt_x : x₀ < x := _root_.lt_of_le_of_ne hx (fun heq => by linarith [heq ▸ hx₀_gt])
      have hx_lt_x₃ : x < x₃ := _root_.lt_of_le_of_ne hx₃_Icc.1 (fun heq => by linarith [heq ▸ hx₃_gt])
      have hx₀_le_x₃ : x₀ ≤ x₃ := _root_.le_of_lt (_root_.lt_trans hx₀_lt_x hx_lt_x₃)
      obtain ⟨c, hc_Icc, hc_min⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hx₀_le_x₃) hy_cont.continuousOn
      have hcy_le : y c ≤ -ε := _root_.le_trans (hc_min ⟨_root_.le_of_lt hx₀_lt_x, _root_.le_of_lt hx_lt_x₃⟩) hle
      have hc_gt_x₀ : x₀ < c := _root_.lt_of_le_of_ne hc_Icc.1 (fun heq => by linarith [heq ▸ hx₀_gt])
      have hc_lt_x₃ : c < x₃ := _root_.lt_of_le_of_ne hc_Icc.2 (fun heq => by linarith [heq ▸ hx₃_gt])
      have hlocal : IsLocalMin y c := hc_min.isLocalMin (Icc_mem_nhds hc_gt_x₀ hc_lt_x₃)
      have hdyc : deriv y c = 0 := hlocal.deriv_eq_zero
      have hbc := hbound c (_root_.le_trans hx₀_Icc.1 hc_Icc.1)
      rw [hdyc] at hbc
      have hlo : -(ε ^ 3 / 2) < (y c) ^ 3 := by
        have := (abs_lt.mp hbc).1
        linarith
      have hu : ε ≤ -y c := by linarith
      have hu3 : ε ^ 3 ≤ (-y c) ^ 3 := pow_le_pow_left₀ (_root_.le_of_lt hε) hu 3
      have hcube : (y c) ^ 3 = -((-y c) ^ 3) := by ring
      have hε3 : 0 < ε ^ 3 := by positivity
      linarith
    · have hbnd := hbound x hx_ge
      have hhi : (deriv y x) ^ 2 + (y x) ^ 3 < ε ^ 3 / 2 := (abs_lt.mp hbnd).2
      have hy3 : (y x) ^ 3 < ε ^ 3 := by
        have hsq : 0 ≤ (deriv y x) ^ 2 := sq_nonneg (deriv y x)
        have hε3 : 0 < ε ^ 3 := by positivity
        linarith
      by_contra hcon
      push_neg at hcon
      have hge3 : ε ^ 3 ≤ (y x) ^ 3 := pow_le_pow_left₀ (_root_.le_of_lt hε) hcon 3
      linarith
  refine ⟨hy_tend, ?_⟩
  have hy3_tend : Tendsto (fun x : ℝ => (y x) ^ 3) atTop (𝓝 0) := by
    simpa [zero_pow (by norm_num : 3 ≠ 0)] using hy_tend.pow 3
  have hdy2_tend : Tendsto (fun x : ℝ => (deriv y x) ^ 2) atTop (𝓝 0) := by
    have hsub := limy.sub hy3_tend
    simp only [add_sub_cancel_right, sub_self] at hsub
    exact hsub
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdy2_tend (ε ^ 2) (by positivity)
  refine ⟨N, fun x hx => ?_⟩
  have h1 := hN x hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero]
  have h2 : |deriv y x| ^ 2 < ε ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (deriv y x)]
