import Mathlib

open Nat Set Topology Filter
noncomputable abbrev putnam_1963_a3_solution : (ℝ → ℝ) → ℕ → ℝ → ℝ → ℝ := fun (f : ℝ → ℝ) (n : ℕ) (x : ℝ) (t : ℝ) ↦ (x - t) ^ (n - 1) * (f t) / ((n - 1)! * t ^ n)

private lemma contDiffAt_deriv_iter {k i : ℕ} {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ k g x) (hi : i ≤ k) : ContDiffAt ℝ (k - i : ℕ) (deriv^[i] g) x := by
  induction i generalizing k g with
  | zero => simpa using hg
  | succ i ih =>
    have hk1 : 1 ≤ k := by omega
    obtain ⟨U, hU_nhds, hU_open, hU_cd⟩ : ∃ U, U ∈ 𝓝 x ∧ IsOpen U ∧ ContDiffOn ℝ k g U := by
      obtain ⟨U, hU_nhds, hU_cd⟩ := hg.contDiffOn le_rfl (by simp)
      obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU_nhds
      exact ⟨V, hV_open.mem_nhds hxV, hV_open, hU_cd.mono hVU⟩
    have hderiv_cd : ContDiffOn ℝ (k - 1 : ℕ) (deriv g) U := by
      have hk_eq : (k : WithTop ℕ∞) = ((k - 1 : ℕ) : WithTop ℕ∞) + 1 := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this]
        push_cast
        rfl
      rw [hk_eq] at hU_cd
      exact hU_cd.deriv_of_isOpen hU_open (by simp)
    have hderiv_at : ContDiffAt ℝ (k - 1 : ℕ) (deriv g) x := hderiv_cd.contDiffAt hU_nhds
    have hstep := ih hderiv_at (by omega : i ≤ k - 1)
    have heq : k - 1 - i = k - (i + 1) := by omega
    rw [heq] at hstep
    simpa [Function.iterate_succ] using hstep

private lemma deriv_iter_add {m : ℕ} {g₁ g₂ : ℝ → ℝ} {x : ℝ}
    (h1 : ContDiffAt ℝ m g₁ x) (h2 : ContDiffAt ℝ m g₂ x) :
    deriv^[m] (fun t => g₁ t + g₂ t) x = deriv^[m] g₁ x + deriv^[m] g₂ x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    obtain ⟨U, hU_nhds, hU_open, hU1, hU2⟩ :
        ∃ U, U ∈ 𝓝 x ∧ IsOpen U ∧ ContDiffOn ℝ (m + 1 : ℕ) g₁ U ∧ ContDiffOn ℝ (m + 1 : ℕ) g₂ U := by
      obtain ⟨U₁, hU₁, hc₁⟩ := h1.contDiffOn le_rfl (by simp)
      obtain ⟨U₂, hU₂, hc₂⟩ := h2.contDiffOn le_rfl (by simp)
      obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
      exact ⟨V, hV_open.mem_nhds hxV, hV_open,
        hc₁.mono (fun t ht => (hVU ht).1), hc₂.mono (fun t ht => (hVU ht).2)⟩
    have heq : deriv^[m] (fun t => g₁ t + g₂ t) =ᶠ[𝓝 x] fun t => deriv^[m] g₁ t + deriv^[m] g₂ t := by
      filter_upwards [hU_nhds] with t ht
      have ht1 : ContDiffAt ℝ m g₁ t :=
        (hU1.contDiffAt (hU_open.mem_nhds ht)).of_le (by exact_mod_cast Nat.le_succ m)
      have ht2 : ContDiffAt ℝ m g₂ t :=
        (hU2.contDiffAt (hU_open.mem_nhds ht)).of_le (by exact_mod_cast Nat.le_succ m)
      exact ih ht1 ht2
    rw [Function.iterate_succ_apply', heq.deriv_eq]
    have hd1 : DifferentiableAt ℝ (deriv^[m] g₁) x := by
      have hcd := contDiffAt_deriv_iter h1 (Nat.le_succ m)
      have : (m + 1 - m : ℕ) = 1 := by omega
      rw [this] at hcd
      exact hcd.differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (deriv^[m] g₂) x := by
      have hcd := contDiffAt_deriv_iter h2 (Nat.le_succ m)
      have : (m + 1 - m : ℕ) = 1 := by omega
      rw [this] at hcd
      exact hcd.differentiableAt (by simp)
    rw [deriv_fun_add hd1 hd2, Function.iterate_succ_apply', Function.iterate_succ_apply']

private lemma deriv_iter_const_mul {m : ℕ} (c : ℝ) {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ m g x) :
    deriv^[m] (fun t => c * g t) x = c * deriv^[m] g x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    obtain ⟨U, hU_nhds, hU_open, hU⟩ :
        ∃ U, U ∈ 𝓝 x ∧ IsOpen U ∧ ContDiffOn ℝ (m + 1 : ℕ) g U := by
      obtain ⟨U₁, hU₁, hc₁⟩ := hg.contDiffOn le_rfl (by simp)
      obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU₁
      exact ⟨V, hV_open.mem_nhds hxV, hV_open, hc₁.mono hVU⟩
    have heq : deriv^[m] (fun t => c * g t) =ᶠ[𝓝 x] fun t => c * deriv^[m] g t := by
      filter_upwards [hU_nhds] with t ht
      have htt : ContDiffAt ℝ m g t :=
        (hU.contDiffAt (hU_open.mem_nhds ht)).of_le (by exact_mod_cast Nat.le_succ m)
      exact ih htt
    rw [Function.iterate_succ_apply', heq.deriv_eq, deriv_const_mul_field, Function.iterate_succ_apply']

private lemma deriv_iter_mul_id {m : ℕ} {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ (m + 1 : ℕ) g x) :
    deriv^[m] (fun t => t * deriv g t) x = x * deriv^[m + 1] g x + (m : ℝ) * deriv^[m] g x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    obtain ⟨U, hU_nhds, hU_open, hU⟩ :
        ∃ U, U ∈ 𝓝 x ∧ IsOpen U ∧ ContDiffOn ℝ (m + 2 : ℕ) g U := by
      obtain ⟨U₁, hU₁, hc₁⟩ := hg.contDiffOn le_rfl (by simp)
      obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU₁
      exact ⟨V, hV_open.mem_nhds hxV, hV_open, hc₁.mono hVU⟩
    have heq : deriv^[m] (fun t => t * deriv g t) =ᶠ[𝓝 x]
        fun t => t * deriv^[m + 1] g t + (m : ℝ) * deriv^[m] g t := by
      filter_upwards [hU_nhds] with t ht
      have htt : ContDiffAt ℝ (m + 1 : ℕ) g t :=
        (hU.contDiffAt (hU_open.mem_nhds ht)).of_le (by exact_mod_cast Nat.le_succ (m + 1))
      exact ih htt
    rw [Function.iterate_succ_apply', heq.deriv_eq]
    have hd1 : DifferentiableAt ℝ (deriv^[m + 1] g) x := by
      have hcd := contDiffAt_deriv_iter hg (by omega : m + 1 ≤ m + 2)
      have : (m + 2 - (m + 1) : ℕ) = 1 := by omega
      rw [this] at hcd
      exact hcd.differentiableAt (by simp)
    have hd0 : DifferentiableAt ℝ (deriv^[m] g) x := by
      have hcd := contDiffAt_deriv_iter hg (by omega : m ≤ m + 2)
      have : (m + 2 - m : ℕ) = 2 := by omega
      rw [this] at hcd
      exact hcd.differentiableAt (by simp)
    have h1 : HasDerivAt (fun t => t * deriv^[m + 1] g t)
        (1 * deriv^[m + 1] g x + x * deriv (deriv^[m + 1] g) x) x :=
      (hasDerivAt_id x).mul hd1.hasDerivAt
    have h2 : HasDerivAt (fun t => (m : ℝ) * deriv^[m] g t) ((m : ℝ) * deriv (deriv^[m] g) x) x :=
      hd0.hasDerivAt.const_mul (m : ℝ)
    rw [(h1.fun_add h2).deriv]
    have hstep1 : deriv (deriv^[m + 1] g) x = deriv^[m + 2] g x :=
      (Function.iterate_succ_apply' deriv (m + 1) g ▸ rfl)
    have hstep0 : deriv (deriv^[m] g) x = deriv^[m + 1] g x :=
      (Function.iterate_succ_apply' deriv m g ▸ rfl)
    rw [hstep1, hstep0]
    push_cast
    ring

private lemma P_eq_pow_mul_deriv_iter
    (P : ℕ → (ℝ → ℝ) → (ℝ → ℝ))
    (hP : P 0 = id ∧ ∀ i y, P (i + 1) y = P i (fun x ↦ x * deriv y x - i * y x)) :
    ∀ (k : ℕ) (g : ℝ → ℝ) (x : ℝ), ContDiffAt ℝ k g x → P k g x = x ^ k * deriv^[k] g x := by
  intro k
  induction k with
  | zero =>
    intro g x _
    rw [hP.1]
    simp
  | succ k ih =>
    intro g x hg
    rw [hP.2]
    have hdg : ContDiffAt ℝ k (deriv g) x := by
      have h := contDiffAt_deriv_iter hg (by omega : 1 ≤ k + 1)
      have heq : k + 1 - 1 = k := by omega
      rw [heq] at h
      simpa using h
    have hg_k : ContDiffAt ℝ k g x := hg.of_le (by exact_mod_cast Nat.le_succ k)
    have hsub : ContDiffAt ℝ k (fun t => t * deriv g t - (k : ℝ) * g t) x :=
      (contDiffAt_id.mul hdg).sub (contDiffAt_const.mul hg_k)
    rw [ih _ x hsub]
    have hfun : (fun t => t * deriv g t - (k : ℝ) * g t) =
        fun t => t * deriv g t + (-(k : ℝ)) * g t := by
      funext t; ring
    have h1 : ContDiffAt ℝ k (fun t => t * deriv g t) x := contDiffAt_id.mul hdg
    have h2 : ContDiffAt ℝ k (fun t => (-(k : ℝ)) * g t) x := contDiffAt_const.mul hg_k
    rw [hfun, deriv_iter_add h1 h2, deriv_iter_mul_id hg, deriv_iter_const_mul (-(k : ℝ)) hg_k]
    ring

private lemma integral_hasDerivWithinAt_Ici {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 1))
    {x : ℝ} (hx : x ∈ Ici (1 : ℝ)) :
    HasDerivWithinAt (fun u => ∫ t in (1 : ℝ)..u, g t) (g x) (Ici 1) x := by
  have hint : IntervalIntegrable g MeasureTheory.volume 1 x :=
    (hg.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hx
  have hmeas : StronglyMeasurableAtFilter g (𝓝[Ici 1] x) MeasureTheory.volume :=
    hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici x
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hgt
  · have hmeas' : StronglyMeasurableAtFilter g (𝓝[>] (1 : ℝ)) MeasureTheory.volume := by
      rcases hmeas with ⟨s, hs, hsm⟩
      exact ⟨s, nhdsWithin_mono 1 Set.Ioi_subset_Ici_self hs, hsm⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas'
      ((hg 1 hx).mono Set.Ioi_subset_Ici_self)
  · have hnhds : Ici (1 : ℝ) ∈ 𝓝 x := Ici_mem_nhds hgt
    rw [nhdsWithin_eq_nhds.mpr hnhds] at hmeas
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas (hg.continuousAt hnhds)).hasDerivWithinAt

private noncomputable def repInt (h : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..x, (x - t) ^ m / (m ! : ℝ) * h t

private lemma repInt_one (h : ℝ → ℝ) (m : ℕ) : repInt h m 1 = 0 := by
  simp [repInt]

private lemma repInt_hasDerivWithinAt_zero {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 1))
    {x : ℝ} (hx : x ∈ Ici (1 : ℝ)) :
    HasDerivWithinAt (repInt h 0) (h x) (Ici 1) x := by
  have heq : repInt h 0 = fun u => ∫ t in (1 : ℝ)..u, h t := by
    funext u; simp [repInt]
  rw [heq]
  exact integral_hasDerivWithinAt_Ici hh hx

private lemma repInt_hasDerivWithinAt_succ {h : ℝ → ℝ} (hh : ContinuousOn h (Ici 1))
    (m : ℕ) {x : ℝ} (hx : x ∈ Ici (1 : ℝ)) :
    HasDerivWithinAt (repInt h (m + 1)) (repInt h m x) (Ici 1) x := by
  -- Expand (u - t)^(m + 1) = ∑_{k=0}^{m+1} choose (m+1) k * u^k * (-t)^(m+1-k)
  let c : ℕ → ℝ → ℝ := fun k t => (((m + 1).choose k : ℝ) / ((m + 1)! : ℝ)) * ((-t) ^ (m + 1 - k) * h t)
  have hc_cont : ∀ k, ContinuousOn (c k) (Ici 1) := fun k =>
    continuousOn_const.mul ((continuousOn_id.neg.pow _).mul hh)
  have hdecomp : ∀ u ∈ Ici (1 : ℝ),
      repInt h (m + 1) u = ∑ k ∈ Finset.range (m + 2), u ^ k * (∫ t in (1 : ℝ)..u, c k t) := by
    intro u hu
    have hpt : ∀ t, (u - t) ^ (m + 1) / ((m + 1)! : ℝ) * h t =
        ∑ k ∈ Finset.range (m + 2), u ^ k * c k t := by
      intro t
      have hbin : (u - t) ^ (m + 1) =
          ∑ k ∈ Finset.range (m + 2), u ^ k * (-t) ^ (m + 1 - k) * ((m + 1).choose k : ℝ) := by
        rw [sub_eq_add_neg, add_pow]
      rw [hbin, Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp only [c]
      ring
    simp only [repInt, hpt]
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul]
    · intro k _
      have hc : ContinuousOn (fun t => u ^ k * c k t) (Ici 1) :=
        continuousOn_const.mul (hc_cont k)
      exact (hc.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hu
  have hterm : ∀ k ∈ Finset.range (m + 2),
      HasDerivWithinAt (fun u => u ^ k * (∫ t in (1 : ℝ)..u, c k t))
        ((k : ℝ) * x ^ (k - 1) * (∫ t in (1 : ℝ)..x, c k t) + x ^ k * c k x) (Ici 1) x := by
    intro k _
    have h1 : HasDerivWithinAt (fun u : ℝ => u ^ k) ((k : ℝ) * x ^ (k - 1)) (Ici 1) x :=
      (hasDerivAt_pow k x).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun u => ∫ t in (1 : ℝ)..u, c k t) (c k x) (Ici 1) x :=
      integral_hasDerivWithinAt_Ici (hc_cont k) hx
    exact h1.mul h2
  have hsum_deriv : HasDerivWithinAt
      (fun u => ∑ k ∈ Finset.range (m + 2), u ^ k * (∫ t in (1 : ℝ)..u, c k t))
      (∑ k ∈ Finset.range (m + 2), ((k : ℝ) * x ^ (k - 1) * (∫ t in (1 : ℝ)..x, c k t) + x ^ k * c k x))
      (Ici 1) x := HasDerivWithinAt.fun_sum hterm
  have hsum_eq :
      ∑ k ∈ Finset.range (m + 2), ((k : ℝ) * x ^ (k - 1) * (∫ t in (1 : ℝ)..x, c k t) + x ^ k * c k x) =
      repInt h m x := by
    rw [Finset.sum_add_distrib]
    have hsecond : ∑ k ∈ Finset.range (m + 2), x ^ k * c k x = 0 := by
      have hpt : ∑ k ∈ Finset.range (m + 2), x ^ k * c k x =
          (x - x) ^ (m + 1) / ((m + 1)! : ℝ) * h x := by
        have hbin : (x - x) ^ (m + 1) =
            ∑ k ∈ Finset.range (m + 2), x ^ k * (-x) ^ (m + 1 - k) * ((m + 1).choose k : ℝ) := by
          rw [sub_eq_add_neg, add_pow]
        rw [hbin, Finset.sum_div, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        simp only [c]; ring
      rw [hpt, sub_self, zero_pow (Nat.succ_ne_zero m), zero_div, zero_mul]
    rw [hsecond, add_zero]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hcomb : ∀ k ∈ Finset.range (m + 1),
        ((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1) * (∫ t in (1 : ℝ)..x, c (k + 1) t) =
        ∫ t in (1 : ℝ)..x, x ^ k * (-t) ^ (m - k) * ((m.choose k : ℝ) / (m ! : ℝ)) * h t := by
      intro k _
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [c]
      have hchoose : (((m + 1).choose (k + 1) * (k + 1) : ℕ) : ℝ) = (((m + 1) * m.choose k : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
      have hfac : (((m + 1)! : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; rfl
      have hfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hexp : m + 1 - (k + 1) = m - k := by omega
      have hsub1 : k + 1 - 1 = k := by omega
      rw [hexp, hsub1, hfac]
      push_cast at hchoose ⊢
      field_simp [hfac_ne, hm1_ne]
      linear_combination (x ^ k * (-t) ^ (m - k) * h t) * hchoose
    rw [Finset.sum_congr rfl hcomb]
    rw [← intervalIntegral.integral_finset_sum]
    · apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      have hbin : (x - t) ^ m =
          ∑ k ∈ Finset.range (m + 1), x ^ k * (-t) ^ (m - k) * (m.choose k : ℝ) := by
        rw [sub_eq_add_neg, add_pow]
      rw [hbin, Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    · intro k _
      have hc : ContinuousOn (fun t => x ^ k * (-t) ^ (m - k) * ((m.choose k : ℝ) / (m ! : ℝ)) * h t) (Ici 1) :=
        ((continuousOn_const.mul (continuousOn_id.neg.pow _)).mul continuousOn_const).mul hh
      exact (hc.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hx
  rw [hsum_eq] at hsum_deriv
  exact hsum_deriv.congr hdecomp (hdecomp x hx)

theorem putnam_1963_a3 (P : ℕ → (ℝ → ℝ) → (ℝ → ℝ))
    (hP : P 0 = id ∧ ∀ i y, P (i + 1) y = P i (fun x ↦ x * deriv y x - i * y x))
    (n : ℕ)
    (hn : 0 < n)
    (f y : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 1))
    (hy : ContDiffOn ℝ n y (Ici 1))
    (hy1 : ContDiffAt ℝ n y 1) :
    (∀ i < n, deriv^[i] y 1 = 0) ∧ (Ici 1).EqOn (P n y) f ↔
    ∀ x ≥ 1, y x = ∫ t in (1 : ℝ)..x, putnam_1963_a3_solution f n x t := by
  have hy_at : ∀ x ∈ Ici (1 : ℝ), ContDiffAt ℝ n y x := by
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hgt
    · exact hy1
    · exact hy.contDiffAt (Ici_mem_nhds hgt)
  let h : ℝ → ℝ := fun t => f t / t ^ n
  have hh_cont : ContinuousOn h (Ici 1) := by
    apply hf.div (continuousOn_id.pow n)
    intro t ht
    have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht
    exact ne_of_gt (pow_pos ht_pos n)
  have hsol_eq : ∀ x : ℝ, ∫ t in (1 : ℝ)..x, putnam_1963_a3_solution f n x t = repInt h (n - 1) x := by
    intro x
    apply intervalIntegral.integral_congr
    intro t _
    simp only [putnam_1963_a3_solution, h]
    ring
  have hP_eq : ∀ x ∈ Ici (1 : ℝ), P n y x = x ^ n * deriv^[n] y x :=
    fun x hx => P_eq_pow_mul_deriv_iter P hP n y x (hy_at x hx)
  have hy_deriv_within : ∀ i < n, ∀ x ∈ Ici (1 : ℝ),
      HasDerivWithinAt (deriv^[i] y) (deriv^[i + 1] y x) (Ici 1) x := by
    intro i hi x hx
    have hcd := contDiffAt_deriv_iter (hy_at x hx) (le_of_lt hi)
    have h1 : ((n - i : ℕ) : WithTop ℕ∞) ≠ 0 := by
      exact_mod_cast (by omega : n - i ≠ 0)
    have hdiff : DifferentiableAt ℝ (deriv^[i] y) x := hcd.differentiableAt h1
    have hda : HasDerivAt (deriv^[i] y) (deriv^[i + 1] y x) x := by
      rw [Function.iterate_succ_apply']
      exact hdiff.hasDerivAt
    exact hda.hasDerivWithinAt
  constructor
  · rintro ⟨hinit, hPeq⟩
    have hdn : ∀ x ∈ Ici (1 : ℝ), deriv^[n] y x = h x := by
      intro x hx
      have h1 : x ^ n * deriv^[n] y x = f x := by
        rw [← hP_eq x hx]
        exact hPeq hx
      have hxn_ne : x ^ n ≠ 0 := ne_of_gt (pow_pos (lt_of_lt_of_le zero_lt_one hx) n)
      simp only [h]
      exact eq_div_of_mul_eq hxn_ne (by linarith)
    -- Prove by induction on k (1 ≤ k ≤ n) that ∀ x ≥ 1, deriv^[n - k] y x = repInt h (k - 1) x
    have hdown : ∀ k, 1 ≤ k → k ≤ n → ∀ x ∈ Ici (1 : ℝ), deriv^[n - k] y x = repInt h (k - 1) x := by
      intro k hk1
      induction k, hk1 using Nat.le_induction with
      | base =>
        intro _ x hx
        let diff : ℝ → ℝ := fun u => deriv^[n - 1] y u - repInt h 0 u
        have hdiff_deriv : ∀ u ∈ Ici (1 : ℝ), HasDerivWithinAt diff 0 (Ici 1) u := by
          intro u hu
          have h1 := hy_deriv_within (n - 1) (by omega) u hu
          have h2 := repInt_hasDerivWithinAt_zero hh_cont hu
          have hsub := h1.sub h2
          have hnm : n - 1 + 1 = n := by omega
          rw [hnm, hdn u hu, sub_self] at hsub
          exact hsub
        have hdiff_const : diff x = diff 1 :=
          (convex_Ici (1 : ℝ)).is_const_of_fderivWithin_eq_zero
            (fun u hu => (hdiff_deriv u hu).differentiableWithinAt)
            (fun u hu => by
              rw [(hdiff_deriv u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 1 u hu)]
              simp)
            hx Set.self_mem_Ici
        have hdiff1 : diff 1 = 0 := by
          simp only [diff, hinit (n - 1) (by omega), repInt_one, sub_self]
        simp only [diff] at hdiff_const
        linarith
      | succ k hk1 ih =>
        intro hkn x hx
        have hih := ih (by omega)
        let diff : ℝ → ℝ := fun u => deriv^[n - (k + 1)] y u - repInt h k u
        have hdiff_deriv : ∀ u ∈ Ici (1 : ℝ), HasDerivWithinAt diff 0 (Ici 1) u := by
          intro u hu
          have h1 := hy_deriv_within (n - (k + 1)) (by omega) u hu
          have h2 : HasDerivWithinAt (repInt h k) (repInt h (k - 1) u) (Ici 1) u := by
            have hk_eq : repInt h k = repInt h ((k - 1) + 1) := by congr 1; omega
            rw [hk_eq]
            exact repInt_hasDerivWithinAt_succ hh_cont (k - 1) hu
          have hsub := h1.sub h2
          have hidx : n - (k + 1) + 1 = n - k := by omega
          rw [hidx, hih u hu, sub_self] at hsub
          exact hsub
        have hdiff_const : diff x = diff 1 :=
          (convex_Ici (1 : ℝ)).is_const_of_fderivWithin_eq_zero
            (fun u hu => (hdiff_deriv u hu).differentiableWithinAt)
            (fun u hu => by
              rw [(hdiff_deriv u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 1 u hu)]
              simp)
            hx Set.self_mem_Ici
        have hdiff1 : diff 1 = 0 := by
          simp only [diff, hinit (n - (k + 1)) (by omega), repInt_one, sub_self]
        simp only [diff] at hdiff_const
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub]
        linarith
    intro x hx
    rw [hsol_eq x]
    have h0 := hdown n hn le_rfl x hx
    rw [Nat.sub_self] at h0
    simpa using h0
  · intro hy_eq
    have hup : ∀ i < n, ∀ x ∈ Ici (1 : ℝ), deriv^[i] y x = repInt h (n - 1 - i) x := by
      intro i
      induction i with
      | zero =>
        intro _ x hx
        simpa [hsol_eq x] using hy_eq x hx
      | succ i ih =>
        intro hi x hx
        have hih := ih (by omega)
        have h1 := hy_deriv_within i (by omega) x hx
        have h2 : HasDerivWithinAt (repInt h (n - 1 - i)) (repInt h (n - 1 - (i + 1)) x) (Ici 1) x := by
          have heq : repInt h (n - 1 - i) = repInt h ((n - 1 - (i + 1)) + 1) := by congr 1; omega
          rw [heq]
          exact repInt_hasDerivWithinAt_succ hh_cont (n - 1 - (i + 1)) hx
        have h1' : HasDerivWithinAt (deriv^[i] y) (repInt h (n - 1 - (i + 1)) x) (Ici 1) x :=
          h2.congr hih (hih x hx)
        exact (h1.derivWithin (uniqueDiffOn_Ici 1 x hx)).symm.trans
          (h1'.derivWithin (uniqueDiffOn_Ici 1 x hx))
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [hup i hi 1 Set.self_mem_Ici, repInt_one]
    · intro x hx
      have hlast : ∀ u ∈ Ici (1 : ℝ), deriv^[n - 1] y u = repInt h 0 u := by
        intro u hu
        have := hup (n - 1) (by omega) u hu
        rwa [Nat.sub_self] at this
      have h1 := hy_deriv_within (n - 1) (by omega) x hx
      have h2 := repInt_hasDerivWithinAt_zero hh_cont hx
      have h1' : HasDerivWithinAt (deriv^[n - 1] y) (h x) (Ici 1) x :=
        h2.congr hlast (hlast x hx)
      have hdn : deriv^[n] y x = h x := by
        have hnm : n - 1 + 1 = n := by omega
        rw [← hnm]
        exact (h1.derivWithin (uniqueDiffOn_Ici 1 x hx)).symm.trans
          (h1'.derivWithin (uniqueDiffOn_Ici 1 x hx))
      rw [hP_eq x hx, hdn]
      simp only [h]
      have hxn_ne : x ^ n ≠ 0 := ne_of_gt (pow_pos (lt_of_lt_of_le zero_lt_one hx) n)
      exact mul_div_cancel₀ (f x) hxn_ne
