import Mathlib

open MeasureTheory Set
open scoped Topology
abbrev putnam_1962_a2_solution : Set (ℝ → ℝ) := {f | (∃ a c : ℝ, 0 ≤ a ∧ f = (fun x : ℝ ↦ a / (1 - c * x) ^ 2)) ∨ (∃ a c : ℝ, 0 ≤ a ∧ 0 < c ∧ f = (fun x : ℝ ↦ if x < 1 / c then a / (1 - c * x) ^ 2 else 0)) ∨ (0 ≤ f ∧ ∀ x : ℝ, 0 < x → f x = 0) ∨ (∃ e : ℝ, 0 < e ∧ f 0 = 0 ∧ 0 ≤ f ∧ ∀ x ∈ Ioo (0 : ℝ) e, (⨍ t in Ico (0 : ℝ) x, f t) = 0)}

private lemma setAverage_Ico_eq (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    (⨍ t in Ico (0 : ℝ) x, f t) = (∫ t in Ico (0 : ℝ) x, f t) / x := by
  rw [setAverage_eq, Measure.real, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal (le_of_lt hx), smul_eq_mul, div_eq_inv_mul]

private lemma integral_Ico_eq_intervalIntegral (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Ico (0 : ℝ) x, f t) = ∫ t in (0 : ℝ)..x, f t := by
  rw [intervalIntegral.integral_of_le hx]
  exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc

private lemma avg_rat_eq {a c x : ℝ} (hx : 0 < x) (hcx : 0 < 1 - c * x) :
    (⨍ t in Ico (0 : ℝ) x, a / (1 - c * t) ^ 2) = a / (1 - c * x) := by
  rw [setAverage_Ico_eq _ hx, integral_Ico_eq_intervalIntegral _ (le_of_lt hx)]
  have hpos_on : ∀ t ∈ uIcc (0 : ℝ) x, 0 < 1 - c * t := by
    intro t ht
    rw [uIcc_of_le (le_of_lt hx)] at ht
    by_cases hc : 0 ≤ c
    · nlinarith [ht.1, ht.2]
    · nlinarith [ht.1, ht.2]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ => a * u / (1 - c * u)) (a / (1 - c * t) ^ 2) t := by
    intro t ht
    have hne : 1 - c * t ≠ 0 := ne_of_gt (hpos_on t ht)
    have h1 : HasDerivAt (fun u : ℝ => a * u) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have h2 : HasDerivAt (fun u : ℝ => 1 - c * u) (-c) t := by
      have := (hasDerivAt_id t).const_mul c
      simpa using (hasDerivAt_const t (1 : ℝ)).sub this
    have hq := h1.div h2 hne
    convert hq using 1
    field_simp [hne]
    ring
  have hcont : ContinuousOn (fun t : ℝ => a / (1 - c * t) ^ 2) (uIcc 0 x) := by
    refine continuousOn_const.div ?_ (fun t ht => pow_ne_zero 2 (ne_of_gt (hpos_on t ht)))
    exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hint]
  simp only [mul_zero, zero_div, sub_zero]
  field_simp [ne_of_gt hx, ne_of_gt hcx]

private lemma classify_on_integrable {f : ℝ → ℝ} {a b : ℝ} (hf_nn : 0 ≤ f) (ha : 0 < a)
    (hb : 0 < b) (hint : IntegrableOn f (Ico 0 b) volume)
    (heq : ∀ x ∈ Ioc 0 b, (⨍ t in Ico (0 : ℝ) x, f t) = √(a * f x))
    (hFb_pos : 0 < ∫ t in Ico (0 : ℝ) b, f t) :
    ∃ c : ℝ, ∀ x ∈ Ioc 0 b, 0 < 1 - c * x ∧
      (∫ t in Ico (0 : ℝ) x, f t) = a * x / (1 - c * x) ∧
      f x = a / (1 - c * x) ^ 2 := by
  let F : ℝ → ℝ := fun x => ∫ t in Ico (0 : ℝ) x, f t
  have hF_nn : ∀ x : ℝ, 0 ≤ F x := fun x =>
    MeasureTheory.setIntegral_nonneg measurableSet_Ico (fun t _ => hf_nn t)
  have hF_int_eq : ∀ x ∈ Icc (0 : ℝ) b, F x = ∫ t in (0 : ℝ)..x, f t := fun x hx =>
    integral_Ico_eq_intervalIntegral f hx.1
  have hint_iv : IntervalIntegrable f volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hb),
      ← integrableOn_congr_set_ae MeasureTheory.Ico_ae_eq_Ioc]
    exact hint
  have hint_icc : IntegrableOn f (uIcc 0 b) volume := by
    rw [uIcc_of_le (le_of_lt hb)]
    exact (integrableOn_congr_set_ae MeasureTheory.Ico_ae_eq_Icc).mp hint
  have hF_cont : ContinuousOn F (Icc 0 b) := by
    have h1 : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, f t) (uIcc 0 b) :=
      intervalIntegral.continuousOn_primitive_interval hint_icc
    rw [uIcc_of_le (le_of_lt hb)] at h1
    exact h1.congr (fun x hx => hF_int_eq x hx)
  have hf_from_F : ∀ x ∈ Ioc 0 b, f x = F x ^ 2 / (a * x ^ 2) := by
    intro x hx
    have h1 := heq x hx
    rw [setAverage_Ico_eq f hx.1] at h1
    have hsq : (F x / x) ^ 2 = a * f x := by
      rw [h1, Real.sq_sqrt (mul_nonneg (le_of_lt ha) (hf_nn x))]
    have hx_ne : x ≠ 0 := ne_of_gt hx.1
    have ha_ne : a ≠ 0 := ne_of_gt ha
    field_simp [hx_ne, ha_ne] at hsq ⊢
    linarith
  have hf_cont : ContinuousOn f (Ioc 0 b) := by
    have h1 : ContinuousOn (fun x => F x ^ 2 / (a * x ^ 2)) (Ioc 0 b) := by
      refine ((hF_cont.mono Ioc_subset_Icc_self).pow 2).div
        (continuousOn_const.mul (continuousOn_id.pow 2)) ?_
      intro x hx
      exact ne_of_gt (mul_pos ha (sq_pos_of_pos hx.1))
    exact h1.congr hf_from_F
  have hF_deriv : ∀ x ∈ Ioo 0 b, HasDerivAt F (f x) x := by
    intro x hx
    have hint_x : IntervalIntegrable f volume 0 x :=
      hint_iv.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le (le_of_lt hb)]; exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩))
    have hopen : Ioo 0 b ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
    have hcont_at : ContinuousAt f x := (hf_cont.mono Ioo_subset_Ioc_self).continuousAt hopen
    have hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume :=
      (hf_cont.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    have hd : HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, f t) (f x) x :=
      intervalIntegral.integral_hasDerivAt_right hint_x hmeas hcont_at
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen] with u hu
    exact hF_int_eq u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  have hF_mono : ∀ u ∈ Icc (0 : ℝ) b, ∀ v ∈ Icc (0 : ℝ) b, u ≤ v → F u ≤ F v := by
    intro u hu v hv huv
    have hint_u : IntegrableOn f (Ico 0 u) volume := hint.mono_set (Ico_subset_Ico_right hu.2)
    have hint_uv : IntegrableOn f (Ico u v) volume := hint.mono_set (Ico_subset_Ico hu.1 hv.2)
    have hsplit : F v = F u + ∫ t in Ico u v, f t := by
      simp only [F]
      rw [← MeasureTheory.setIntegral_union (Ico_disjoint_Ico_same) measurableSet_Ico hint_u hint_uv,
        Ico_union_Ico_eq_Ico hu.1 huv]
    have hnn : 0 ≤ ∫ t in Ico u v, f t :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ico (fun t _ => hf_nn t)
    linarith
  -- Key ODE lemma on any open subinterval (u₀, b) where F > 0
  have hode_on : ∀ u₀, 0 ≤ u₀ → u₀ < b → (∀ x ∈ Ioo u₀ b, 0 < F x) →
      ∃ c : ℝ, ∀ x ∈ Ioo u₀ b, F x * (1 - c * x) = a * x := by
    intro u₀ hu₀ hub hFpos
    let G : ℝ → ℝ := fun x => 1 / (a * x) - 1 / F x
    have hG_deriv : ∀ x ∈ Ioo u₀ b, HasDerivAt G 0 x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_le_of_lt hu₀ hx.1
      have hFx_pos : 0 < F x := hFpos x hx
      have h1 : HasDerivAt (fun t : ℝ => 1 / (a * t)) (-a / (a * x) ^ 2) x := by
        have hmul : HasDerivAt (fun t : ℝ => a * t) a x := by
          simpa using (hasDerivAt_id x).const_mul a
        have := (hasDerivAt_const x (1 : ℝ)).div hmul (ne_of_gt (mul_pos ha hx_pos))
        convert this using 1; ring
      have h2 : HasDerivAt (fun t : ℝ => 1 / F t) (-f x / F x ^ 2) x := by
        have := (hasDerivAt_const x (1 : ℝ)).div (hF_deriv x ⟨hx_pos, hx.2⟩) (ne_of_gt hFx_pos)
        convert this using 1; ring
      have hsub := h1.sub h2
      convert hsub using 1
      rw [hf_from_F x ⟨hx_pos, le_of_lt hx.2⟩]
      field_simp [ne_of_gt ha, ne_of_gt hx_pos, ne_of_gt hFx_pos]
      ring
    set xmid := (u₀ + b) / 2
    have hxmid : xmid ∈ Ioo u₀ b := ⟨by dsimp only [xmid]; linarith, by dsimp only [xmid]; linarith⟩
    refine ⟨a * G xmid, fun x hx => ?_⟩
    have hG_eq : G x = G xmid :=
      (convex_Ioo u₀ b).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hG_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hG_deriv t ht).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
            (isOpen_Ioo.uniqueDiffOn t ht)]
          simp)
        hx hxmid
    have hx_pos : 0 < x := lt_of_le_of_lt hu₀ hx.1
    have hFx_pos : 0 < F x := hFpos x hx
    have hGx : 1 / (a * x) - 1 / F x = G xmid := hG_eq
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hFx_ne : F x ≠ 0 := ne_of_gt hFx_pos
    have hmul : F x - a * x = (a * x * F x) * G xmid := by
      have h := congrArg (fun t => (a * x * F x) * t) hGx
      dsimp only at h
      rw [mul_sub] at h
      have h1 : a * x * F x * (1 / (a * x)) = F x := by field_simp [ha_ne, hx_ne]
      have h2 : a * x * F x * (1 / F x) = a * x := by field_simp [hFx_ne]
      linarith
    linear_combination hmul
  -- Prove F x > 0 for all x ∈ Ioo 0 b
  have hF_all_pos : ∀ x ∈ Ioo 0 b, 0 < F x := by
    by_contra hnot
    push_neg at hnot
    obtain ⟨x₀, hx₀, hFx₀⟩ := hnot
    have hFx₀_eq : F x₀ = 0 := le_antisymm hFx₀ (hF_nn x₀)
    let Z : Set ℝ := {x ∈ Ioo 0 b | F x = 0}
    have hZ_ne : Z.Nonempty := ⟨x₀, hx₀, hFx₀_eq⟩
    have hZ_bdd : BddAbove Z := ⟨b, fun x hx => le_of_lt hx.1.2⟩
    set x₁ := sSup Z
    have hx₁_ge : x₀ ≤ x₁ := le_csSup hZ_bdd ⟨hx₀, hFx₀_eq⟩
    have hx₁_pos : 0 < x₁ := lt_of_lt_of_le hx₀.1 hx₁_ge
    have hx₁_le_b : x₁ ≤ b := csSup_le hZ_ne (fun x hx => le_of_lt hx.1.2)
    have hFx₁_eq : F x₁ = 0 := by
      -- Since F is continuous on [0, b] and F = 0 on (0, x₁)
      have hZ_le : ∀ x ∈ Ioo 0 x₁, F x = 0 := by
        intro x hx
        obtain ⟨z, hzZ, hxz⟩ := (lt_csSup_iff hZ_bdd hZ_ne).mp hx.2
        have hle := hF_mono x ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hx₁_le_b⟩
          z ⟨le_of_lt hzZ.1.1, le_of_lt hzZ.1.2⟩ (le_of_lt hxz)
        rw [hzZ.2] at hle
        exact le_antisymm hle (hF_nn x)
      -- Use sequence x₁ - x₁ / (k + 2) → x₁
      have hseq : Filter.Tendsto (fun k : ℕ => x₁ - x₁ / ((k : ℝ) + 2)) Filter.atTop (𝓝 x₁) := by
        have h1 : Filter.Tendsto (fun k : ℕ => x₁ / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := x₁)).sub h1
      have hmem : ∀ k : ℕ, x₁ - x₁ / ((k : ℝ) + 2) ∈ Icc (0 : ℝ) b := fun k => by
        have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hdiv_pos : 0 < x₁ / ((k : ℝ) + 2) := div_pos hx₁_pos (by linarith)
        have hdiv_lt : x₁ / ((k : ℝ) + 2) < x₁ := by
          rw [div_lt_iff₀ (by linarith)]; nlinarith
        exact ⟨by linarith, by linarith⟩
      have hF_seq : Filter.Tendsto (fun k : ℕ => F (x₁ - x₁ / ((k : ℝ) + 2))) Filter.atTop (𝓝 (F x₁)) :=
        (hF_cont x₁ ⟨le_of_lt hx₁_pos, hx₁_le_b⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq (Filter.Eventually.of_forall hmem))
      have hF_seq0 : (fun k : ℕ => F (x₁ - x₁ / ((k : ℝ) + 2))) = fun _ => 0 := by
        funext k
        have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hdiv_pos : 0 < x₁ / ((k : ℝ) + 2) := div_pos hx₁_pos (by linarith)
        have hdiv_lt : x₁ / ((k : ℝ) + 2) < x₁ := by
          rw [div_lt_iff₀ (by linarith)]; nlinarith
        exact hZ_le _ ⟨by linarith, by linarith⟩
      rw [hF_seq0] at hF_seq
      exact tendsto_nhds_unique hF_seq tendsto_const_nhds
    have hx₁_lt_b : x₁ < b := by
      rcases eq_or_lt_of_le hx₁_le_b with heq | hlt
      · rw [heq] at hFx₁_eq
        dsimp only [F] at hFx₁_eq
        linarith [hFb_pos, hFx₁_eq]
      · exact hlt
    have hF_pos_right : ∀ x ∈ Ioo x₁ b, 0 < F x := by
      intro x hx
      by_contra hle
      push_neg at hle
      have hFx0 : F x = 0 := le_antisymm hle (hF_nn x)
      have hxZ : x ∈ Z := ⟨⟨lt_trans hx₁_pos hx.1, hx.2⟩, hFx0⟩
      have hle' : x ≤ x₁ := le_csSup hZ_bdd hxZ
      linarith [hx.1, hle']
    obtain ⟨c, hc⟩ := hode_on x₁ (le_of_lt hx₁_pos) hx₁_lt_b hF_pos_right
    -- Take limit as x → x₁⁺ along x₁ + (b - x₁) / (k + 2)
    have hseq : Filter.Tendsto (fun k : ℕ => x₁ + (b - x₁) / ((k : ℝ) + 2)) Filter.atTop (𝓝 x₁) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (b - x₁) / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := x₁)).add h1
    have hmem_Ioo : ∀ k : ℕ, x₁ + (b - x₁) / ((k : ℝ) + 2) ∈ Ioo x₁ b := fun k => by
      have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_pos : 0 < (b - x₁) / ((k : ℝ) + 2) := div_pos (by linarith) (by linarith)
      have hdiv_lt : (b - x₁) / ((k : ℝ) + 2) < b - x₁ := by
        rw [div_lt_iff₀ (by linarith)]; nlinarith
      exact ⟨by linarith, by linarith⟩
    have hF_lim : Filter.Tendsto (fun k : ℕ => F (x₁ + (b - x₁) / ((k : ℝ) + 2))) Filter.atTop (𝓝 (F x₁)) :=
      (hF_cont x₁ ⟨le_of_lt hx₁_pos, le_of_lt hx₁_lt_b⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Filter.Eventually.of_forall fun k => ⟨le_of_lt (lt_trans hx₁_pos (hmem_Ioo k).1), le_of_lt (hmem_Ioo k).2⟩))
    have hlhs : Filter.Tendsto (fun k : ℕ =>
        F (x₁ + (b - x₁) / ((k : ℝ) + 2)) * (1 - c * (x₁ + (b - x₁) / ((k : ℝ) + 2))))
        Filter.atTop (𝓝 (F x₁ * (1 - c * x₁))) :=
      hF_lim.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hseq))
    have hrhs : Filter.Tendsto (fun k : ℕ => a * (x₁ + (b - x₁) / ((k : ℝ) + 2)))
        Filter.atTop (𝓝 (a * x₁)) := tendsto_const_nhds.mul hseq
    have heq_seq : (fun k : ℕ => F (x₁ + (b - x₁) / ((k : ℝ) + 2)) * (1 - c * (x₁ + (b - x₁) / ((k : ℝ) + 2)))) =
        fun k : ℕ => a * (x₁ + (b - x₁) / ((k : ℝ) + 2)) :=
      funext fun k => hc _ (hmem_Ioo k)
    rw [heq_seq] at hlhs
    have hlim_eq : F x₁ * (1 - c * x₁) = a * x₁ := tendsto_nhds_unique hlhs hrhs
    rw [hFx₁_eq, zero_mul] at hlim_eq
    nlinarith [mul_pos ha hx₁_pos]
  -- Apply hode_on on (0, b)
  obtain ⟨c, hc⟩ := hode_on 0 le_rfl hb hF_all_pos
  -- Extend F x * (1 - c * x) = a * x to x = b by continuity
  have hcb : F b * (1 - c * b) = a * b := by
    have hseq : Filter.Tendsto (fun k : ℕ => b - b / ((k : ℝ) + 2)) Filter.atTop (𝓝 b) := by
      have h1 : Filter.Tendsto (fun k : ℕ => b / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := b)).sub h1
    have hmem_Ioo : ∀ k : ℕ, b - b / ((k : ℝ) + 2) ∈ Ioo 0 b := fun k => by
      have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_pos : 0 < b / ((k : ℝ) + 2) := div_pos hb (by linarith)
      have hdiv_lt : b / ((k : ℝ) + 2) < b := by rw [div_lt_iff₀ (by linarith)]; nlinarith
      exact ⟨by linarith, by linarith⟩
    have hF_lim : Filter.Tendsto (fun k : ℕ => F (b - b / ((k : ℝ) + 2))) Filter.atTop (𝓝 (F b)) :=
      (hF_cont b ⟨le_of_lt hb, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Filter.Eventually.of_forall fun k => ⟨le_of_lt (hmem_Ioo k).1, le_of_lt (hmem_Ioo k).2⟩))
    have hlhs : Filter.Tendsto (fun k : ℕ => F (b - b / ((k : ℝ) + 2)) * (1 - c * (b - b / ((k : ℝ) + 2))))
        Filter.atTop (𝓝 (F b * (1 - c * b))) :=
      hF_lim.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hseq))
    have hrhs : Filter.Tendsto (fun k : ℕ => a * (b - b / ((k : ℝ) + 2)))
        Filter.atTop (𝓝 (a * b)) := tendsto_const_nhds.mul hseq
    have heq_seq : (fun k : ℕ => F (b - b / ((k : ℝ) + 2)) * (1 - c * (b - b / ((k : ℝ) + 2)))) =
        fun k : ℕ => a * (b - b / ((k : ℝ) + 2)) :=
      funext fun k => hc _ (hmem_Ioo k)
    rw [heq_seq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  refine ⟨c, fun x hx => ?_⟩
  have hFx_eq : F x * (1 - c * x) = a * x := by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact hcb
    · exact hc x ⟨hx.1, hlt⟩
  have hFx_pos : 0 < F x := by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact hFb_pos
    · exact hF_all_pos x ⟨hx.1, hlt⟩
  have hcx_pos : 0 < 1 - c * x := by nlinarith [mul_pos ha hx.1]
  have hFx_div : F x = a * x / (1 - c * x) := eq_div_of_mul_eq (ne_of_gt hcx_pos) hFx_eq
  refine ⟨hcx_pos, hFx_div, ?_⟩
  rw [hf_from_F x hx, hFx_div]
  field_simp [ne_of_gt ha, ne_of_gt hx.1, ne_of_gt hcx_pos]

private lemma forward_general {f : ℝ → ℝ} {I : Set ℝ}
    (hI_open : ∀ x ∈ I, 0 < x)
    (hI_down : ∀ x ∈ I, ∀ y : ℝ, 0 < y → y ≤ x → y ∈ I)
    (hI_nonempty : ∃ e > 0, Ioo 0 e ⊆ I)
    (hf_nn : 0 ≤ f)
    (hP : ∀ x ∈ I, (⨍ t in Ico (0 : ℝ) x, f t) = √(f 0 * f x)) :
    ∃ g ∈ putnam_1962_a2_solution, EqOn f g ({0} ∪ I) := by
  by_cases hf0 : f 0 = 0
  · obtain ⟨e, he, he_sub⟩ := hI_nonempty
    refine ⟨f, Or.inr (Or.inr (Or.inr ⟨e, he, hf0, hf_nn, fun x hx => ?_⟩)), eqOn_refl f _⟩
    rw [hP x (he_sub hx), hf0, zero_mul, Real.sqrt_zero]
  · set a := f 0
    have ha : 0 < a := lt_of_le_of_ne (hf_nn 0) (Ne.symm hf0)
    let F : ℝ → ℝ := fun x => ∫ t in Ico (0 : ℝ) x, f t
    have hF_nn : ∀ x, 0 ≤ F x := fun x =>
      MeasureTheory.setIntegral_nonneg measurableSet_Ico (fun t _ => hf_nn t)
    have hf_from_F : ∀ x ∈ I, f x = F x ^ 2 / (a * x ^ 2) := by
      intro x hx
      have hx_pos := hI_open x hx
      have h1 := hP x hx
      rw [setAverage_Ico_eq f hx_pos] at h1
      have hsq : (F x / x) ^ 2 = a * f x := by
        rw [h1, Real.sq_sqrt (mul_nonneg (le_of_lt ha) (hf_nn x))]
      field_simp [ne_of_gt hx_pos, ne_of_gt ha] at hsq ⊢
      linarith
    by_cases hall0 : ∀ x ∈ I, F x = 0
    · let g : ℝ → ℝ := fun x => if x = 0 then a else 0
      refine ⟨g, Or.inr (Or.inr (Or.inl ⟨fun x => by simp only [g]; split_ifs; exact le_of_lt ha; exact le_rfl,
        fun x hx => by simp only [g, if_neg (ne_of_gt hx)]⟩)), ?_⟩
      intro x hx
      rcases hx with rfl | hxI
      · simp [g, a]
      · have hx_pos := hI_open x hxI
        rw [hf_from_F x hxI, hall0 x hxI]
        simp [g, ne_of_gt hx_pos]
    · push_neg at hall0
      obtain ⟨x₀, hx₀I, hFx₀_ne⟩ := hall0
      have hFx₀_pos : 0 < F x₀ := lt_of_le_of_ne (hF_nn x₀) (Ne.symm hFx₀_ne)
      let S : Set ℝ := {x ∈ I | IntegrableOn f (Ico 0 x) volume}
      have hx₀S : x₀ ∈ S := by
        refine ⟨hx₀I, ?_⟩
        by_contra hnot
        have h0 : F x₀ = 0 := MeasureTheory.integral_undef hnot
        linarith
      have hS_down : ∀ x ∈ S, ∀ y : ℝ, 0 < y → y ≤ x → y ∈ S := fun x hx y hy hyx =>
        ⟨hI_down x hx.1 y hy hyx, hx.2.mono_set (Ico_subset_Ico_right hyx)⟩
      obtain ⟨c, hc₀⟩ := classify_on_integrable hf_nn ha (hI_open x₀ hx₀I) hx₀S.2
        (fun x hx => hP x (hI_down x₀ hx₀I x hx.1 hx.2)) hFx₀_pos
      have hS_form : ∀ b ∈ S, 0 < 1 - c * b ∧ f b = a / (1 - c * b) ^ 2 := by
        intro b hbS
        set m := max b x₀
        have hmS : m ∈ S := by
          rcases le_total b x₀ with h | h
          · simp only [m, max_eq_right h]; exact hx₀S
          · simp only [m, max_eq_left h]; exact hbS
        have hFm_pos : 0 < F m := by
          have hint_x₀ : IntegrableOn f (Ico 0 x₀) volume := hx₀S.2
          have hint_rest : IntegrableOn f (Ico x₀ m) volume :=
            hmS.2.mono_set (Ico_subset_Ico (le_of_lt (hI_open x₀ hx₀I)) le_rfl)
          have hsplit : F m = F x₀ + ∫ t in Ico x₀ m, f t := by
            simp only [F]
            rw [← MeasureTheory.setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico hint_x₀ hint_rest,
              Ico_union_Ico_eq_Ico (le_of_lt (hI_open x₀ hx₀I)) (le_max_right b x₀)]
          have hnn : 0 ≤ ∫ t in Ico x₀ m, f t :=
            MeasureTheory.setIntegral_nonneg measurableSet_Ico (fun t _ => hf_nn t)
          linarith
        obtain ⟨c', hc'⟩ := classify_on_integrable hf_nn ha (hI_open m hmS.1) hmS.2
          (fun x hx => hP x (hI_down m hmS.1 x hx.1 hx.2)) hFm_pos
        have hcc' : c' = c := by
          have h1 := (hc' x₀ ⟨hI_open x₀ hx₀I, le_max_right b x₀⟩).2.1
          have h2 := (hc₀ x₀ ⟨hI_open x₀ hx₀I, le_rfl⟩).2.1
          have h1_pos := (hc' x₀ ⟨hI_open x₀ hx₀I, le_max_right b x₀⟩).1
          have h2_pos := (hc₀ x₀ ⟨hI_open x₀ hx₀I, le_rfl⟩).1
          have heq : a * x₀ / (1 - c' * x₀) = a * x₀ / (1 - c * x₀) := h1.symm.trans h2
          have hax : a * x₀ ≠ 0 := ne_of_gt (mul_pos ha (hI_open x₀ hx₀I))
          have hden : 1 - c' * x₀ = 1 - c * x₀ := by
            have hmul := (div_eq_div_iff (ne_of_gt h1_pos) (ne_of_gt h2_pos)).mp heq
            exact mul_left_cancel₀ hax hmul.symm
          exact mul_right_cancel₀ (ne_of_gt (hI_open x₀ hx₀I)) (by linarith)
        have hb_res := hc' b ⟨hI_open b hbS.1, le_max_left b x₀⟩
        rw [hcc'] at hb_res
        exact ⟨hb_res.1, hb_res.2.2⟩
      by_cases hSI : ∀ x ∈ I, x ∈ S
      · refine ⟨fun x => a / (1 - c * x) ^ 2, Or.inl ⟨a, c, le_of_lt ha, rfl⟩, ?_⟩
        intro x hx
        rcases hx with rfl | hxI
        · simp [a]
        · exact (hS_form x (hSI x hxI)).2
      · push_neg at hSI
        obtain ⟨y, hyI, hyS⟩ := hSI
        have hS_ne : S.Nonempty := ⟨x₀, hx₀S⟩
        have hS_bdd : BddAbove S := ⟨y, fun x hxS => by
          by_contra hgt
          push_neg at hgt
          exact hyS (hS_down x hxS y (hI_open y hyI) (le_of_lt hgt))⟩
        set L := sSup S
        have hL_pos : 0 < L := lt_of_lt_of_le (hI_open x₀ hx₀I) (le_csSup hS_bdd hx₀S)
        have hL_le_y : L ≤ y := csSup_le hS_ne (fun x hxS => by
          by_contra hgt; push_neg at hgt
          exact hyS (hS_down x hxS y (hI_open y hyI) (le_of_lt hgt)))
        have hIoo_sub_S : Ioo 0 L ⊆ S := by
          intro x hx
          obtain ⟨b, hbS, hxb⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hx.2
          exact hS_down b hbS x hx.1 (le_of_lt hxb)
        have houtside_zero : ∀ x ∈ I, x ∉ S → f x = 0 := by
          intro x hxI hxS
          have hnot_int : ¬IntegrableOn f (Ico 0 x) volume := fun h => hxS ⟨hxI, h⟩
          have hFx0 : F x = 0 := MeasureTheory.integral_undef hnot_int
          rw [hf_from_F x hxI, hFx0]
          simp
        have hcL_nonneg : 0 ≤ 1 - c * L := by
          by_contra hneg
          push_neg at hneg
          have hc_pos : 0 < c := by nlinarith
          have h1c_lt : 1 / c < L := (div_lt_iff₀ hc_pos).mpr (by linarith)
          have hmid_pos : 0 < (1 / c + L) / 2 := by positivity
          have hmid_lt : (1 / c + L) / 2 < L := by linarith
          have hmidS : (1 / c + L) / 2 ∈ S := hIoo_sub_S ⟨hmid_pos, hmid_lt⟩
          have hpos := (hS_form _ hmidS).1
          have hmul : c * ((1 / c + L) / 2) = (1 + c * L) / 2 := by field_simp [ne_of_gt hc_pos]
          linarith
        have hcL_zero : 1 - c * L = 0 := by
          by_contra hne
          have hcL_pos : 0 < 1 - c * L := lt_of_le_of_ne hcL_nonneg (Ne.symm hne)
          -- Then f is continuous/bounded on (0, L) and 0 on (L, y), so IntegrableOn f (Ico 0 y), contradiction!
          have hint_left : IntegrableOn f (Ioo 0 L) volume := by
            have hcont : ContinuousOn (fun t : ℝ => a / (1 - c * t) ^ 2) (Icc 0 L) := by
              refine continuousOn_const.div
                ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2) ?_
              intro t ht
              have hpos : 0 < 1 - c * t := by
                by_cases hc : 0 ≤ c
                · nlinarith [ht.1, ht.2]
                · nlinarith [ht.1, ht.2]
              exact pow_ne_zero 2 (ne_of_gt hpos)
            have hint_rat : IntegrableOn (fun t : ℝ => a / (1 - c * t) ^ 2) (Ioo 0 L) volume :=
              (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
            exact hint_rat.congr_fun (fun t ht => ((hS_form t (hIoo_sub_S ht)).2).symm) measurableSet_Ioo
          have hint_right : IntegrableOn f (Ioo L y) volume := by
            have h0 : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioo L y) volume := integrableOn_zero
            refine h0.congr_fun (fun t ht => ?_) measurableSet_Ioo
            have htI : t ∈ I := hI_down y hyI t (lt_trans hL_pos ht.1) (le_of_lt ht.2)
            have htnotS : t ∉ S := fun htS => not_le_of_gt ht.1 (le_csSup hS_bdd htS)
            exact (houtside_zero t htI htnotS).symm
          have hsub : Ico (0 : ℝ) y ⊆ Ioo 0 L ∪ Ioo L y ∪ {0} ∪ {L} := by
            intro t ht
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · exact Or.inl (Or.inr (mem_singleton 0))
            · rcases lt_trichotomy t L with hlt | rfl | hgt
              · exact Or.inl (Or.inl (Or.inl ⟨ht0, hlt⟩))
              · exact Or.inr (mem_singleton L)
              · exact Or.inl (Or.inl (Or.inr ⟨hgt, ht.2⟩))
          have hint_y : IntegrableOn f (Ico 0 y) volume :=
            (((hint_left.union hint_right).union
              (integrableOn_singleton (μ := volume) (f := f) (x := 0) (hx := by simp))).union
              (integrableOn_singleton (μ := volume) (f := f) (x := L) (hx := by simp))).mono_set hsub
          exact hyS ⟨hyI, hint_y⟩
        have hc_pos : 0 < c := by nlinarith
        have hL_eq : L = 1 / c := eq_div_of_mul_eq (ne_of_gt hc_pos) (by linarith)
        refine ⟨fun x => if x < 1 / c then a / (1 - c * x) ^ 2 else 0,
          Or.inr (Or.inl ⟨a, c, le_of_lt ha, hc_pos, rfl⟩), ?_⟩
        intro x hx
        rcases hx with rfl | hxI
        · have h0lt : (0 : ℝ) < 1 / c := div_pos zero_lt_one hc_pos
          dsimp only
          rw [if_pos h0lt]
          simp [a]
        · by_cases hxlt : x < 1 / c
          · simp only [if_pos hxlt]
            rw [← hL_eq] at hxlt
            exact (hS_form x (hIoo_sub_S ⟨hI_open x hxI, hxlt⟩)).2
          · simp only [if_neg hxlt]
            have hxnotS : x ∉ S := by
              intro hxS
              have hpos := (hS_form x hxS).1
              have hle : 1 / c ≤ x := not_lt.mp hxlt
              have h1 : 1 ≤ x * c := (div_le_iff₀ hc_pos).mp hle
              linarith
            exact houtside_zero x hxI hxnotS

theorem putnam_1962_a2 (P : Set ℝ → (ℝ → ℝ) → Prop)
    (P_def : ∀ s f, P s f ↔ 0 ≤ f ∧ ∀ x ∈ s, ⨍ t in Ico 0 x, f t = √(f 0 * f x)) :
    (∀ f,
      (P (Ioi 0) f → ∃ g ∈ putnam_1962_a2_solution, EqOn f g (Ici 0)) ∧
      (∀ e > 0, P (Ioo 0 e) f → ∃ g ∈ putnam_1962_a2_solution, EqOn f g (Ico 0 e))) ∧
    ∀ f ∈ putnam_1962_a2_solution, P (Ioi 0) f ∨ (∃ e > 0, P (Ioo 0 e) f) := by
  constructor
  · intro f
    constructor
    · intro hf
      rw [P_def] at hf
      have hres := forward_general (f := f) (I := Ioi 0) (fun x hx => hx)
        (fun _ _ y hy _ => hy) ⟨1, zero_lt_one, fun x hx => hx.1⟩ hf.1 hf.2
      obtain ⟨g, hg_sol, hg_eq⟩ := hres
      refine ⟨g, hg_sol, ?_⟩
      have hset : ({0} ∪ Ioi (0 : ℝ)) = Ici 0 := by
        ext x; simp only [mem_union, mem_singleton_iff, mem_Ioi, mem_Ici]
        exact ⟨by rintro (rfl | h); exact le_rfl; exact le_of_lt h,
               fun h => (eq_or_lt_of_le h).imp Eq.symm id⟩
      rwa [hset] at hg_eq
    · intro e he hf
      rw [P_def] at hf
      have hres := forward_general (f := f) (I := Ioo 0 e) (fun x hx => hx.1)
        (fun x hx y hy hyx => ⟨hy, lt_of_le_of_lt hyx hx.2⟩) ⟨e, he, subset_rfl⟩ hf.1 hf.2
      obtain ⟨g, hg_sol, hg_eq⟩ := hres
      refine ⟨g, hg_sol, ?_⟩
      have hset : ({0} ∪ Ioo (0 : ℝ) e) = Ico 0 e := by
        ext x; simp only [mem_union, mem_singleton_iff, mem_Ioo, mem_Ico]
        exact ⟨by rintro (rfl | ⟨h1, h2⟩); exact ⟨le_rfl, he⟩; exact ⟨le_of_lt h1, h2⟩,
               fun ⟨h1, h2⟩ => (eq_or_lt_of_le h1).imp Eq.symm (fun h => ⟨h, h2⟩)⟩
      rwa [hset] at hg_eq
  · intro f hf
    rcases hf with ⟨a, c, ha, rfl⟩ | ⟨a, c, ha, hc, rfl⟩ | ⟨hf_nn, hf_zero⟩ | ⟨e, he, hf0, hf_nn, havg0⟩
    · by_cases hc : c ≤ 0
      · left
        rw [P_def]
        refine ⟨fun x => by positivity, fun x hx => ?_⟩
        have hcx : 0 < 1 - c * x := by nlinarith [mem_Ioi.mp hx]
        rw [avg_rat_eq hx hcx]
        simp only [mul_zero, sub_zero, one_pow, div_one]
        have hsq : a * (a / (1 - c * x) ^ 2) = (a / (1 - c * x)) ^ 2 := by
          field_simp [ne_of_gt hcx]
        rw [hsq, Real.sqrt_sq (div_nonneg ha (le_of_lt hcx))]
      · push_neg at hc
        right
        refine ⟨1 / c, div_pos zero_lt_one hc, ?_⟩
        rw [P_def]
        refine ⟨fun x => by positivity, fun x hx => ?_⟩
        have hcx : 0 < 1 - c * x := by
          have := (lt_div_iff₀ hc).mp hx.2
          linarith
        rw [avg_rat_eq hx.1 hcx]
        simp only [mul_zero, sub_zero, one_pow, div_one]
        have hsq : a * (a / (1 - c * x) ^ 2) = (a / (1 - c * x)) ^ 2 := by
          field_simp [ne_of_gt hcx]
        rw [hsq, Real.sqrt_sq (div_nonneg ha (le_of_lt hcx))]
    · right
      refine ⟨1 / c, div_pos zero_lt_one hc, ?_⟩
      rw [P_def]
      refine ⟨fun x => by dsimp only; split_ifs; positivity; exact le_rfl, fun x hx => ?_⟩
      have hcx : 0 < 1 - c * x := by
        have := (lt_div_iff₀ hc).mp hx.2
        linarith
      have h0lt : (0 : ℝ) < 1 / c := div_pos zero_lt_one hc
      have hcongr : (⨍ t in Ico (0 : ℝ) x, if t < 1 / c then a / (1 - c * t) ^ 2 else 0) =
          ⨍ t in Ico (0 : ℝ) x, a / (1 - c * t) ^ 2 := by
        rw [setAverage_Ico_eq _ hx.1, setAverage_Ico_eq _ hx.1]
        congr 1
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
        rw [if_pos (lt_trans ht.2 hx.2)]
      rw [hcongr, avg_rat_eq hx.1 hcx, if_pos h0lt, if_pos hx.2]
      simp only [mul_zero, sub_zero, one_pow, div_one]
      have hsq : a * (a / (1 - c * x) ^ 2) = (a / (1 - c * x)) ^ 2 := by
        field_simp [ne_of_gt hcx]
      rw [hsq, Real.sqrt_sq (div_nonneg ha (le_of_lt hcx))]
    · left
      rw [P_def]
      refine ⟨hf_nn, fun x hx => ?_⟩
      rw [hf_zero x hx, mul_zero, Real.sqrt_zero, setAverage_Ico_eq f hx,
        integral_Ico_eq_intervalIntegral f (le_of_lt hx),
        intervalIntegral.integral_of_le (le_of_lt hx)]
      have h0 : (∫ t in Ioc (0 : ℝ) x, f t) = 0 := by
        rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero]
        intro t ht
        exact hf_zero t ht.1
      rw [h0, zero_div]
    · right
      refine ⟨e, he, ?_⟩
      rw [P_def]
      refine ⟨hf_nn, fun x hx => ?_⟩
      rw [havg0 x hx, hf0, zero_mul, Real.sqrt_zero]
