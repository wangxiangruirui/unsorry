import Mathlib

private noncomputable def kernelPhi (t : ℝ) : ℝ :=
  (1 - Real.cos t) / t ^ (3 / 2 : ℝ)

private noncomputable def kernelPhiA (a t : ℝ) : ℝ :=
  (1 - Real.cos (a * t)) / t ^ (3 / 2 : ℝ)

private lemma one_sub_cos_nonneg (t : ℝ) : 0 ≤ 1 - Real.cos t := by
  linarith [Real.cos_le_one t]

private lemma one_sub_cos_le_sq_div_two (t : ℝ) : 1 - Real.cos t ≤ t ^ 2 / 2 := by
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at h1
    have h3 := Real.sin_sq_add_cos_sq (t / 2)
    linarith
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    have h1 : |Real.sin (t / 2)| ^ 2 ≤ |t / 2| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsin 2
    simpa [sq_abs] using h1
  linarith

private lemma integrableOn_kernelPhi :
    MeasureTheory.IntegrableOn kernelPhi (Set.Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn kernelPhi (Set.Ioi (0 : ℝ)) := by
    unfold kernelPhi
    apply ContinuousOn.div
    · exact (continuous_const.sub Real.continuous_cos).continuousOn
    · exact (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (Set.mem_Ioi.mp hx)))
    · intro x hx
      exact ne_of_gt (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hx) _)
  have hIoc : MeasureTheory.IntegrableOn kernelPhi (Set.Ioc (0 : ℝ) 1) := by
    have hg_cont : ContinuousOn (fun t : ℝ => (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) (Set.Icc 0 1) :=
      (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by norm_num))).continuousOn
    have hg_int : MeasureTheory.IntegrableOn
        (fun t : ℝ => (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) (Set.Ioc 0 1) :=
      hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine hg_int.mono' (hcont.mono Set.Ioc_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := ht.1
    have hnn : 0 ≤ kernelPhi t :=
      div_nonneg (one_sub_cos_nonneg t) (le_of_lt (Real.rpow_pos_of_pos ht_pos _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold kernelPhi
    have h1 : (1 - Real.cos t) / t ^ (3 / 2 : ℝ) ≤ (t ^ 2 / 2) / t ^ (3 / 2 : ℝ) :=
      div_le_div_of_nonneg_right (one_sub_cos_le_sq_div_two t)
        (le_of_lt (Real.rpow_pos_of_pos ht_pos _))
    have h2 : (t ^ 2 / 2) / t ^ (3 / 2 : ℝ) = (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
      have ht2 : t ^ (2 : ℕ) = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
      rw [ht2, div_div, mul_comm (2 : ℝ), ← div_div, ← Real.rpow_sub ht_pos]
      norm_num
      ring
    linarith
  have hIoi1 : MeasureTheory.IntegrableOn kernelPhi (Set.Ioi (1 : ℝ)) := by
    have hg_int : MeasureTheory.IntegrableOn
        (fun t : ℝ => (2 : ℝ) * t ^ (-(3 / 2 : ℝ))) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul 2
    have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi (by norm_num)
    refine hg_int.mono' (hcont.mono hsub |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    have hnn : 0 ≤ kernelPhi t :=
      div_nonneg (one_sub_cos_nonneg t) (le_of_lt (Real.rpow_pos_of_pos ht_pos _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    unfold kernelPhi
    have h1 : 1 - Real.cos t ≤ 2 := by linarith [Real.neg_one_le_cos t]
    calc
      (1 - Real.cos t) / t ^ (3 / 2 : ℝ)
          ≤ 2 / t ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos ht_pos _))
      _ = 2 * t ^ (-(3 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact hIoc.union hIoi1

private lemma kernelPhi_integral_pos :
    0 < ∫ t in Set.Ioi (0 : ℝ), kernelPhi t := by
  let S : Set ℝ := Set.Icc (Real.pi / 2) Real.pi
  have hS_sub : S ⊆ Set.Ioi (0 : ℝ) := by
    intro t ht
    have hpi : 0 < Real.pi := Real.pi_pos
    exact Set.mem_Ioi.mpr (by linarith [ht.1])
  have hphi_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ kernelPhi t := fun t ht =>
    div_nonneg (one_sub_cos_nonneg t) (le_of_lt (Real.rpow_pos_of_pos ht _))
  have hstep1 : ∫ t in S, kernelPhi t ≤ ∫ t in Set.Ioi (0 : ℝ), kernelPhi t :=
    MeasureTheory.setIntegral_mono_set integrableOn_kernelPhi
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        exact hphi_nn t ht)
      hS_sub.eventuallyLE
  let c : ℝ := 1 / Real.pi ^ (3 / 2 : ℝ)
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact div_pos zero_lt_one (Real.rpow_pos_of_pos Real.pi_pos _)
  have hstep2 : ∫ _t in S, c ≤ ∫ t in S, kernelPhi t := by
    refine MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      (integrableOn_kernelPhi.mono_set hS_sub)
      measurableSet_Icc ?_
    intro t ht
    have ht_pos : 0 < t := hS_sub ht
    have hcos : Real.cos t ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2, Real.pi_pos])
    have h1 : 1 ≤ 1 - Real.cos t := by linarith
    have hpow : t ^ (3 / 2 : ℝ) ≤ Real.pi ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow ht_pos.le ht.2 (by norm_num)
    dsimp only [c, kernelPhi]
    calc
      1 / Real.pi ^ (3 / 2 : ℝ)
          ≤ 1 / t ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos ht_pos _) hpow
      _ ≤ (1 - Real.cos t) / t ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos ht_pos _))
  have hconst : ∫ _t in S, c = (Real.pi / 2) * c := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hpos_const : 0 < (Real.pi / 2) * c := mul_pos (by linarith [Real.pi_pos]) hc_pos
  linarith

private lemma integrableOn_kernelPhiA (a : ℝ) :
    MeasureTheory.IntegrableOn (kernelPhiA a) (Set.Ioi (0 : ℝ)) := by
  by_cases ha : a = 0
  · subst ha
    have hzero : kernelPhiA 0 = 0 := by
      funext t
      simp [kernelPhiA]
    rw [hzero]
    exact MeasureTheory.integrableOn_zero
  · let c : ℝ := |a|
    have hc : 0 < c := abs_pos.mpr ha
    have hcomp : MeasureTheory.IntegrableOn (fun t : ℝ => kernelPhi (c * t)) (Set.Ioi 0) := by
      rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff kernelPhi 0 hc, mul_zero]
      exact integrableOn_kernelPhi
    have hmul : MeasureTheory.IntegrableOn
        (fun t : ℝ => c ^ (3 / 2 : ℝ) * kernelPhi (c * t)) (Set.Ioi 0) :=
      hcomp.const_mul (c ^ (3 / 2 : ℝ))
    refine hmul.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    dsimp only [kernelPhi, kernelPhiA]
    have hcos : Real.cos (c * t) = Real.cos (a * t) := by
      rcases le_or_gt 0 a with h | h
      · simp [c, abs_of_nonneg h]
      · simp [c, abs_of_neg h, neg_mul, Real.cos_neg]
    rw [hcos, Real.mul_rpow hc.le ht_pos.le, ← mul_div_assoc,
      mul_div_mul_left _ _ (ne_of_gt (Real.rpow_pos_of_pos hc _))]

private lemma integral_kernelPhiA (a : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), kernelPhiA a t =
      √|a| * ∫ t in Set.Ioi (0 : ℝ), kernelPhi t := by
  by_cases ha : a = 0
  · subst ha
    have hzero : kernelPhiA 0 = 0 := by
      funext t
      simp [kernelPhiA]
    rw [hzero]
    simp
  · let c : ℝ := |a|
    have hc : 0 < c := abs_pos.mpr ha
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), kernelPhiA a t =
        ∫ t in Set.Ioi (0 : ℝ), c ^ (3 / 2 : ℝ) * kernelPhi (c * t) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      dsimp only [kernelPhi, kernelPhiA]
      have hcos : Real.cos (c * t) = Real.cos (a * t) := by
        rcases le_or_gt 0 a with h | h
        · simp [c, abs_of_nonneg h]
        · simp [c, abs_of_neg h, neg_mul, Real.cos_neg]
      rw [hcos, Real.mul_rpow hc.le ht_pos.le, ← mul_div_assoc,
        mul_div_mul_left _ _ (ne_of_gt (Real.rpow_pos_of_pos hc _))]
    rw [hcongr, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi kernelPhi 0 hc, mul_zero, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one c, ← Real.rpow_add hc]
    dsimp only [c]
    norm_num

theorem imo2021p2 {n : ℕ} (x : Fin n → ℝ) : ∑ i, ∑ j, √|x i - x j| ≤ ∑ i, ∑ j, √|x i + x j| := by
  let C : ℝ := ∫ t in Set.Ioi (0 : ℝ), kernelPhi t
  have hC : 0 < C := kernelPhi_integral_pos
  have hdiff_int : ∀ i j : Fin n,
      MeasureTheory.IntegrableOn
        (fun t => kernelPhiA (x i + x j) t - kernelPhiA (x i - x j) t) (Set.Ioi (0 : ℝ)) :=
    fun i j => (integrableOn_kernelPhiA (x i + x j)).sub (integrableOn_kernelPhiA (x i - x j))
  have hsum_int : ∀ i : Fin n,
      MeasureTheory.IntegrableOn
        (fun t => ∑ j : Fin n, (kernelPhiA (x i + x j) t - kernelPhiA (x i - x j) t))
        (Set.Ioi (0 : ℝ)) :=
    fun i => MeasureTheory.integrable_finsetSum Finset.univ fun j _ => hdiff_int i j
  have heq :
      ∫ t in Set.Ioi (0 : ℝ),
        (∑ i : Fin n, ∑ j : Fin n, (kernelPhiA (x i + x j) t - kernelPhiA (x i - x j) t)) =
      C * ((∑ i : Fin n, ∑ j : Fin n, √|x i + x j|) -
           (∑ i : Fin n, ∑ j : Fin n, √|x i - x j|)) := by
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hsum_int i)]
    have hinner : ∀ i : Fin n,
        ∫ t in Set.Ioi (0 : ℝ),
          (∑ j : Fin n, (kernelPhiA (x i + x j) t - kernelPhiA (x i - x j) t)) =
        ∑ j : Fin n, (√|x i + x j| * C - √|x i - x j| * C) := by
      intro i
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ => hdiff_int i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_sub (integrableOn_kernelPhiA _) (integrableOn_kernelPhiA _),
        integral_kernelPhiA, integral_kernelPhiA]
    simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm C]
    ring
  have hnn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ),
      (∑ i : Fin n, ∑ j : Fin n, (kernelPhiA (x i + x j) t - kernelPhiA (x i - x j) t)) := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have htrig : ∀ i j : Fin n,
        kernelPhiA (x i + x j) t - kernelPhiA (x i - x j) t =
          (2 / t ^ (3 / 2 : ℝ)) * (Real.sin (x i * t) * Real.sin (x j * t)) := by
      intro i j
      dsimp only [kernelPhiA]
      rw [show (x i + x j) * t = x i * t + x j * t by ring,
          show (x i - x j) * t = x i * t - x j * t by ring,
          Real.cos_add, Real.cos_sub]
      ring
    simp_rw [htrig, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← sq]
    exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt (Real.rpow_pos_of_pos ht_pos _)))
      (sq_nonneg _)
  rw [heq] at hnn
  have hsub_nn : 0 ≤ (∑ i : Fin n, ∑ j : Fin n, √|x i + x j|) -
      (∑ i : Fin n, ∑ j : Fin n, √|x i - x j|) :=
    nonneg_of_mul_nonneg_right hnn hC
  linarith
