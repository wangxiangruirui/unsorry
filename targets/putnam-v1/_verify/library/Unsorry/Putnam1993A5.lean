import Mathlib

theorem putnam_1993_a5 : ¬Irrational ((∫ x in Set.Ioo (-100) (-10), (((x ^ 2 - x) / (x ^ 3 - 3 * x + 1)) ^ 2)) + (∫ x in Set.Ioo (1 / 101) (1 / 11), (((x ^ 2 - x) / (x ^ 3 - 3 * x + 1)) ^ 2)) + (∫ x in Set.Ioo (101 / 100) (11 / 10), (((x ^ 2 - x) / (x ^ 3 - 3 * x + 1)) ^ 2))) := by
  let g : ℝ → ℝ := fun x => ((x ^ 2 - x) / (x ^ 3 - 3 * x + 1)) ^ 2
  let T : ℝ → ℝ := fun x => 1 / (1 - x)
  let T' : ℝ → ℝ := fun x => 1 / (1 - x) ^ 2
  let S : ℝ → ℝ := fun x => (x - 1) / x
  let S' : ℝ → ℝ := fun x => 1 / x ^ 2
  have hP_neg : ∀ x ∈ Set.uIcc (-100 : ℝ) (-10), x ^ 3 - 3 * x + 1 < 0 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-100 : ℝ) ≤ -10)] at hx
    have hx2 : 100 ≤ x ^ 2 := by nlinarith [hx.2]
    have hfac : x ^ 3 - 3 * x + 1 = x * (x ^ 2 - 3) + 1 := by ring
    rw [hfac]
    nlinarith [hx.2]
  have hP_ne : ∀ x ∈ Set.uIcc (-100 : ℝ) (-10), x ^ 3 - 3 * x + 1 ≠ 0 :=
    fun x hx => ne_of_lt (hP_neg x hx)
  have hx_ne : ∀ x ∈ Set.uIcc (-100 : ℝ) (-10), x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-100 : ℝ) ≤ -10)] at hx
    linarith [hx.2]
  have h1x_ne : ∀ x ∈ Set.uIcc (-100 : ℝ) (-10), 1 - x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-100 : ℝ) ≤ -10)] at hx
    linarith [hx.2]
  have hT_deriv : ∀ x ∈ Set.uIcc (-100 : ℝ) (-10), HasDerivAt T (T' x) x := by
    intro x hx
    have hne := h1x_ne x hx
    have hd : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hdiv := (hasDerivAt_const x (1 : ℝ)).div hd hne
    convert hdiv using 1
    dsimp only [T']
    ring
  have hS_deriv : ∀ x ∈ Set.uIcc (-100 : ℝ) (-10), HasDerivAt S (S' x) x := by
    intro x hx
    have hne := hx_ne x hx
    have hd1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
    have hdiv := hd1.div (hasDerivAt_id x) hne
    convert hdiv using 1
    dsimp only [S', id]
    field_simp [hne]
    ring
  have hT'_cont : ContinuousOn T' (Set.uIcc (-100 : ℝ) (-10)) :=
    continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun x hx => pow_ne_zero 2 (h1x_ne x hx))
  have hS'_cont : ContinuousOn S' (Set.uIcc (-100 : ℝ) (-10)) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (hx_ne x hx))
  have hT_cont : ContinuousOn T (Set.uIcc (-100 : ℝ) (-10)) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) h1x_ne
  have hS_cont : ContinuousOn S (Set.uIcc (-100 : ℝ) (-10)) :=
    (continuousOn_id.sub continuousOn_const).div continuousOn_id hx_ne
  have hg_cont_on : ∀ K : Set ℝ, (∀ u ∈ K, u ^ 3 - 3 * u + 1 ≠ 0) → ContinuousOn g K := by
    intro K hK
    refine (((continuousOn_id.pow 2).sub continuousOn_id).div ?_ hK).pow 2
    exact ((continuousOn_id.pow 3).sub (continuousOn_const.mul continuousOn_id)).add continuousOn_const
  have hg_cont_I : ContinuousOn g (Set.uIcc (-100 : ℝ) (-10)) := hg_cont_on _ hP_ne
  have hg_cont_T : ContinuousOn g (T '' Set.uIcc (-100 : ℝ) (-10)) := by
    refine hg_cont_on _ ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1x := h1x_ne x hx
    have hP := hP_ne x hx
    have hval : (T x) ^ 3 - 3 * (T x) + 1 = -(x ^ 3 - 3 * x + 1) / (1 - x) ^ 3 := by
      dsimp only [T]; field_simp [h1x]; ring
    rw [hval]
    exact div_ne_zero (neg_ne_zero.mpr hP) (pow_ne_zero 3 h1x)
  have hg_cont_S : ContinuousOn g (S '' Set.uIcc (-100 : ℝ) (-10)) := by
    refine hg_cont_on _ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx0 := hx_ne x hx
    have hP := hP_ne x hx
    have hval : (S x) ^ 3 - 3 * (S x) + 1 = -(x ^ 3 - 3 * x + 1) / x ^ 3 := by
      dsimp only [S]; field_simp [hx0]; ring
    rw [hval]
    exact div_ne_zero (neg_ne_zero.mpr hP) (pow_ne_zero 3 hx0)
  have hI2 : (∫ u in (1 / 101 : ℝ)..(1 / 11), g u) = ∫ x in (-100 : ℝ)..(-10), (g ∘ T) x * T' x := by
    have hsub := intervalIntegral.integral_comp_mul_deriv' hT_deriv hT'_cont hg_cont_T
    have hT1 : T (-100) = 1 / 101 := by dsimp only [T]; norm_num
    have hT2 : T (-10) = 1 / 11 := by dsimp only [T]; norm_num
    rw [hT1, hT2] at hsub
    exact hsub.symm
  have hI3 : (∫ u in (101 / 100 : ℝ)..(11 / 10), g u) = ∫ x in (-100 : ℝ)..(-10), (g ∘ S) x * S' x := by
    have hsub := intervalIntegral.integral_comp_mul_deriv' hS_deriv hS'_cont hg_cont_S
    have hS1 : S (-100) = 101 / 100 := by dsimp only [S]; norm_num
    have hS2 : S (-10) = 11 / 10 := by dsimp only [S]; norm_num
    rw [hS1, hS2] at hsub
    exact hsub.symm
  have hsum_eq : (∫ x in Set.Ioo (-100 : ℝ) (-10), g x) +
      (∫ x in Set.Ioo (1 / 101 : ℝ) (1 / 11), g x) +
      (∫ x in Set.Ioo (101 / 100 : ℝ) (11 / 10), g x) =
      ((-10) ^ 2 * (-1) + (-10)) / ((-10) ^ 3 - 3 * (-10) + 1) -
      ((-100) ^ 2 * (-1) + (-100)) / ((-100) ^ 3 - 3 * (-100) + 1) := by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-100 : ℝ) ≤ -10),
        ← intervalIntegral.integral_of_le (by norm_num : (1 / 101 : ℝ) ≤ 1 / 11),
        ← intervalIntegral.integral_of_le (by norm_num : (101 / 100 : ℝ) ≤ 11 / 10),
        hI2, hI3]
    have hint1 : IntervalIntegrable g MeasureTheory.volume (-100) (-10) := hg_cont_I.intervalIntegrable
    have hint2 : IntervalIntegrable (fun x => (g ∘ T) x * T' x) MeasureTheory.volume (-100) (-10) :=
      ((hg_cont_T.comp hT_cont (Set.mapsTo_image T _)).mul hT'_cont).intervalIntegrable
    have hint3 : IntervalIntegrable (fun x => (g ∘ S) x * S' x) MeasureTheory.volume (-100) (-10) :=
      ((hg_cont_S.comp hS_cont (Set.mapsTo_image S _)).mul hS'_cont).intervalIntegrable
    rw [← intervalIntegral.integral_add hint1 hint2,
        ← intervalIntegral.integral_add (hint1.add hint2) hint3]
    let F : ℝ → ℝ := fun x => (x ^ 2 * (-1) + x) / (x ^ 3 - 3 * x + 1)
    have hF_deriv : ∀ x ∈ Set.uIcc (-100 : ℝ) (-10),
        HasDerivAt F (g x + (g ∘ T) x * T' x + (g ∘ S) x * S' x) x := by
      intro x hx
      have hP := hP_ne x hx
      have hx0 := hx_ne x hx
      have h1x := h1x_ne x hx
      have hnum : HasDerivAt (fun t : ℝ => t ^ 2 * (-1) + t) (2 * x * (-1) + 1) x := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ 1) x := by simpa using hasDerivAt_pow 2 x
        simpa using (h1.mul_const (-1 : ℝ)).add (hasDerivAt_id x)
      have hden : HasDerivAt (fun t : ℝ => t ^ 3 - 3 * t + 1) (3 * x ^ 2 - 3) x := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
        have h2 : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
        simpa using (h1.sub h2).add_const (1 : ℝ)
      have hdiv := hnum.div hden hP
      convert hdiv using 1
      dsimp only [g, T, T', S, S', Function.comp_apply]
      have hPT : (1 / (1 - x)) ^ 3 - 3 * (1 / (1 - x)) + 1 = -(x ^ 3 - 3 * x + 1) / (1 - x) ^ 3 := by
        field_simp [h1x]; ring
      have hPS : ((x - 1) / x) ^ 3 - 3 * ((x - 1) / x) + 1 = -(x ^ 3 - 3 * x + 1) / x ^ 3 := by
        field_simp [hx0]; ring
      rw [hPT, hPS]
      field_simp [hP, hx0, h1x]
      ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv ((hint1.add hint2).add hint3)
  change ¬Irrational ((∫ x in Set.Ioo (-100 : ℝ) (-10), g x) +
      (∫ x in Set.Ioo (1 / 101 : ℝ) (1 / 11), g x) +
      (∫ x in Set.Ioo (101 / 100 : ℝ) (11 / 10), g x))
  rw [hsum_eq]
  have hrat : (((-10 : ℝ) ^ 2 * (-1) + (-10)) / ((-10) ^ 3 - 3 * (-10) + 1) -
      ((-100 : ℝ) ^ 2 * (-1) + (-100)) / ((-100) ^ 3 - 3 * (-100) + 1)) =
      ((((-10 : ℚ) ^ 2 * (-1) + (-10)) / ((-10) ^ 3 - 3 * (-10) + 1) -
      ((-100 : ℚ) ^ 2 * (-1) + (-100)) / ((-100) ^ 3 - 3 * (-100) + 1) : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [hrat]
  exact Rat.not_irrational _
