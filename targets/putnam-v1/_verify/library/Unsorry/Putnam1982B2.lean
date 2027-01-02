import Mathlib

open Set Function Filter Topology Polynomial Real
noncomputable abbrev putnam_1982_b2_solution : Polynomial ℝ := C Real.pi * (2*X - 1)^2

private lemma summable_exp_neg_sq_nat : Summable (fun k : ℕ => Real.exp (-((k : ℝ) ^ 2))) := by
  have hgeo : Summable (fun k : ℕ => (Real.exp (-1)) ^ k) :=
    summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _))
      (by rw [Real.exp_lt_one_iff]; norm_num)
  refine Summable.of_nonneg_of_le (fun k => le_of_lt (Real.exp_pos _)) (fun k => ?_) hgeo
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
      nlinarith
  linarith

private def natEquivInt : ℕ ≃ ℤ where
  toFun n := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n / 2 + 1 : ℕ) : ℤ))
  invFun m := if 0 ≤ m then 2 * m.toNat else 2 * (-m - 1).toNat + 1
  left_inv n := by
    by_cases h : n % 2 = 0
    · simp only [h, ite_true]
      have hnn : (0 : ℤ) ≤ ((n / 2 : ℕ) : ℤ) := Nat.cast_nonneg _
      simp only [hnn, ite_true, Int.toNat_natCast]
      omega
    · simp only [h, ite_false]
      have hneg : ¬ (0 : ℤ) ≤ -(((n / 2 + 1 : ℕ) : ℤ)) := by omega
      simp only [hneg, ite_false]
      have heq : (- -(((n / 2 + 1 : ℕ) : ℤ)) - 1).toNat = n / 2 := by omega
      rw [heq]
      omega
  right_inv m := by
    by_cases hm : 0 ≤ m
    · simp only [hm, ite_true]
      have heven : (2 * m.toNat) % 2 = 0 := by omega
      simp only [heven, ite_true]
      omega
    · simp only [hm, ite_false]
      have hodd : ¬ (2 * (-m - 1).toNat + 1) % 2 = 0 := by omega
      simp only [hodd, ite_false]
      omega

private lemma hasSum_exp_neg_sq_int :
    HasSum (fun m : ℤ => Real.exp (-((m : ℝ) ^ 2)))
      (2 * (∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2))) - 1) := by
  have hnat := summable_exp_neg_sq_nat
  let f : ℕ → ℝ := fun k => Real.exp (-((k : ℝ) ^ 2))
  let b : ℕ → ℝ := fun n => Real.exp (-((natEquivInt n : ℤ) : ℝ) ^ 2)
  have hb_even : ∀ k : ℕ, b (2 * k) = f k := by
    intro k
    dsimp only [b, f, natEquivInt]
    have h1 : (2 * k) % 2 = 0 := by omega
    simp [h1]
  have hb_odd : ∀ k : ℕ, b (2 * k + 1) = f (k + 1) := by
    intro k
    dsimp only [b, f, natEquivInt]
    have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp only [Equiv.coe_fn_mk, h1, ite_false, h2]
    push_cast
    ring_nf
  have hsum_even : ∀ N : ℕ, ∑ n ∈ Finset.range (2 * N), b n =
      (∑ k ∈ Finset.range N, f k) + (∑ k ∈ Finset.range N, f (k + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, hb_even N, hb_odd N,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have hlim_nat : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, f k) atTop (𝓝 (∑' k : ℕ, f k)) :=
    hnat.hasSum.tendsto_sum_nat
  have hlim_succ : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, f (k + 1)) atTop
      (𝓝 ((∑' k : ℕ, f k) - 1)) := by
    have heq : ∀ N : ℕ, ∑ k ∈ Finset.range N, f (k + 1) =
        (∑ k ∈ Finset.range (N + 1), f k) - 1 := by
      intro N
      rw [Finset.sum_range_succ' f N]
      have hf0 : f 0 = 1 := by simp [f]
      linarith
    simp_rw [heq]
    exact (hlim_nat.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
  have hlim_even : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), b n) atTop
      (𝓝 (2 * (∑' k : ℕ, f k) - 1)) := by
    simp_rw [hsum_even]
    have h := hlim_nat.add hlim_succ
    convert h using 2
    ring
  have hdiv2 : Tendsto (fun M : ℕ => M / 2) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro a
    refine ⟨2 * a, fun M hM => by omega⟩
  have hlim_all : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, b n) atTop
      (𝓝 (2 * (∑' k : ℕ, f k) - 1)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (hlim_even.comp hdiv2) (hlim_even.comp ((tendsto_add_atTop_nat 1).comp hdiv2)) ?_ ?_
    · intro M
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : 2 * (M / 2) ≤ M))
        (fun n _ _ => le_of_lt (Real.exp_pos _))
    · intro M
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : M ≤ 2 * (M / 2 + 1)))
        (fun n _ _ => le_of_lt (Real.exp_pos _))
  have hhas_nat : HasSum b (2 * (∑' k : ℕ, f k) - 1) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n => le_of_lt (Real.exp_pos _)) _).mpr hlim_all
  exact (natEquivInt.hasSum_iff).mp hhas_nat

private lemma summable_exp_neg_sq_int : Summable (fun m : ℤ => Real.exp (-((m : ℝ) ^ 2))) :=
  hasSum_exp_neg_sq_int.summable

private lemma tsum_exp_neg_sq_int :
    (∑' m : ℤ, Real.exp (-((m : ℝ) ^ 2))) = 2 * (∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2))) - 1 :=
  hasSum_exp_neg_sq_int.tsum_eq

private lemma lintegral_radial_exp (R : ℝ) (hR : 0 ≤ R) :
    ∫⁻ r in Ioi R, ENNReal.ofReal (r * Real.exp (-r ^ 2)) =
    ENNReal.ofReal (Real.exp (-R ^ 2) / 2) := by
  have hderiv : ∀ r ∈ Ici R, HasDerivAt (fun t : ℝ => -Real.exp (-t ^ 2) / 2)
      (r * Real.exp (-r ^ 2)) r := by
    intro r _
    have hd1 : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * r) r := by
      have h := (hasDerivAt_pow 2 r).neg
      convert h using 1
      ring
    have hd2 := (Real.hasDerivAt_exp (-r ^ 2)).comp r hd1
    have hd3 := (hd2.neg).div_const 2
    convert hd3 using 1
    ring
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-t ^ 2) / 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    have hexp : Tendsto (fun t : ℝ => Real.exp (-t ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
    simpa using (hexp.neg).div_const 2
  have hnn : ∀ r ∈ Ioi R, 0 ≤ r * Real.exp (-r ^ 2) := fun r hr =>
    mul_nonneg (le_trans hR (le_of_lt hr)) (le_of_lt (Real.exp_pos _))
  have hint : MeasureTheory.IntegrableOn (fun r : ℝ => r * Real.exp (-r ^ 2)) (Ioi R) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  have hboch : ∫ r in Ioi R, r * Real.exp (-r ^ 2) = Real.exp (-R ^ 2) / 2 := by
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim
    linarith
  rw [← hboch, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi hnn)]

private lemma lintegral_disk_complement (R2 : ℝ) (hR2 : 0 ≤ R2) :
    ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal (if R2 ≤ p.1 ^ 2 + p.2 ^ 2 then Real.exp (-p.1 ^ 2 - p.2 ^ 2) else 0) =
    ENNReal.ofReal (Real.pi * Real.exp (-R2)) := by
  rw [← lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod]
  · simp only [polarCoord_symm_apply]
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r •
            ENNReal.ofReal (if R2 ≤ (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 then
              Real.exp (-(r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2) else 0) =
        ENNReal.ofReal (2 * Real.pi) *
          (if Real.sqrt R2 < r then ENNReal.ofReal (r * Real.exp (-r ^ 2)) else
            if r = Real.sqrt R2 then ENNReal.ofReal (r * Real.exp (-r ^ 2)) else 0) := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hpyth : ∀ θ : ℝ, (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        intro θ
        calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = r ^ 2 := mul_one _
      have hneg_pyth : ∀ θ : ℝ, -(r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2 = -r ^ 2 := by
        intro θ; linarith [hpyth θ]
      have hcond : R2 ≤ r ^ 2 ↔ Real.sqrt R2 ≤ r := by
        constructor
        · intro h
          rw [← Real.sqrt_sq (le_of_lt hr_pos)]
          exact Real.sqrt_le_sqrt h
        · intro h
          have h1 := mul_self_le_mul_self (Real.sqrt_nonneg R2) h
          rwa [Real.mul_self_sqrt hR2, ← sq] at h1
      have hfun : ∀ θ : ℝ,
          ENNReal.ofReal r •
            ENNReal.ofReal (if R2 ≤ (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 then
              Real.exp (-(r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2) else 0) =
          if Real.sqrt R2 < r then ENNReal.ofReal (r * Real.exp (-r ^ 2)) else
            if r = Real.sqrt R2 then ENNReal.ofReal (r * Real.exp (-r ^ 2)) else 0 := by
        intro θ
        rw [hpyth θ, hneg_pyth θ, smul_eq_mul]
        simp only [hcond]
        rcases lt_trichotomy (Real.sqrt R2) r with hlt | heq | hgt
        · simp [le_of_lt hlt, hlt, ← ENNReal.ofReal_mul (le_of_lt hr_pos)]
        · simp [heq, ← ENNReal.ofReal_mul (le_of_lt hr_pos)]
        · have hnotle : ¬ Real.sqrt R2 ≤ r := not_le.mpr hgt
          have hnotlt : ¬ Real.sqrt R2 < r := not_lt.mpr (le_of_lt hgt)
          have hne : r ≠ Real.sqrt R2 := ne_of_lt hgt
          simp [hnotle, hnotlt, hne]
      simp_rw [hfun]
      rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo]
      have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
      rw [h2pi, mul_comm]
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hinner,
      MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hae : (fun r : ℝ =>
        if Real.sqrt R2 < r then ENNReal.ofReal (r * Real.exp (-r ^ 2)) else
          if r = Real.sqrt R2 then ENNReal.ofReal (r * Real.exp (-r ^ 2)) else 0) =ᵐ[
        MeasureTheory.volume.restrict (Ioi (0 : ℝ))]
      (Ioi (Real.sqrt R2)).indicator (fun r : ℝ => ENNReal.ofReal (r * Real.exp (-r ^ 2))) := by
      have hnull : MeasureTheory.volume ({Real.sqrt R2} : Set ℝ) = 0 := Real.volume_singleton
      have hae_ne : ∀ᵐ r : ℝ ∂MeasureTheory.volume.restrict (Ioi (0 : ℝ)), r ≠ Real.sqrt R2 := by
        rw [MeasureTheory.ae_iff]
        have hsub : {r : ℝ | ¬ r ≠ Real.sqrt R2} ⊆ {Real.sqrt R2} := fun r hr => by simpa using hr
        exact le_antisymm ((MeasureTheory.measure_mono hsub).trans
          ((MeasureTheory.Measure.restrict_apply_le _ _).trans (le_of_eq hnull))) bot_le
      filter_upwards [hae_ne] with r hr
      by_cases hlt : Real.sqrt R2 < r
      · simp [hlt]
      · simp [hlt, hr]
    rw [MeasureTheory.lintegral_congr_ae hae,
      MeasureTheory.lintegral_indicator measurableSet_Ioi,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioi]
    have hinter : Ioi (Real.sqrt R2) ∩ Ioi (0 : ℝ) = Ioi (Real.sqrt R2) :=
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (Real.sqrt_nonneg R2))
    rw [hinter, lintegral_radial_exp (Real.sqrt R2) (Real.sqrt_nonneg R2),
      Real.sq_sqrt hR2, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
    congr 1
    ring
  · refine Measurable.aemeasurable ?_
    have h1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1) := by fun_prop
    have hset : MeasurableSet {p : ℝ × ℝ |
        R2 ≤ (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2} :=
      measurableSet_le measurable_const (by fun_prop)
    have h2 : Measurable (fun p : ℝ × ℝ =>
        if R2 ≤ (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 then
          Real.exp (-(polarCoord.symm p).1 ^ 2 - (polarCoord.symm p).2 ^ 2) else 0) :=
      Measurable.ite hset (by fun_prop) measurable_const
    simpa only [smul_eq_mul] using h1.mul (ENNReal.measurable_ofReal.comp h2)

theorem putnam_1982_b2 (A : ℝ × ℝ → ℕ)
(g I : ℝ)
(hA : A = fun (x, y) => {(m, n) : ℤ × ℤ | m^2 + n^2 ≤ x^2 + y^2}.ncard)
(hg : g = ∑' k : ℕ, Real.exp (-k^2))
(hI : I = ∫ y : ℝ, ∫ x : ℝ, A (x, y) * Real.exp (-x^2 - y^2))
: I = putnam_1982_b2_solution.eval g := by
  subst hA hg hI
  have hrhs : putnam_1982_b2_solution.eval (∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2))) =
      Real.pi * (2 * (∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2))) - 1) ^ 2 := by
    simp [putnam_1982_b2_solution]
  rw [hrhs]
  let F : ℝ × ℝ → ℝ := fun p =>
    ({(m, n) : ℤ × ℤ | (m : ℝ) ^ 2 + (n : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2}.ncard : ℝ) *
    Real.exp (-p.1 ^ 2 - p.2 ^ 2)
  let term : ℤ × ℤ → ℝ × ℝ → ℝ := fun mn p =>
    if (mn.1 : ℝ) ^ 2 + (mn.2 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 then
      Real.exp (-p.1 ^ 2 - p.2 ^ 2) else 0
  have hF_eq_tsum : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (F p) = ∑' mn : ℤ × ℤ, ENNReal.ofReal (term mn p) := by
    intro p
    let S : Set (ℤ × ℤ) := {mn : ℤ × ℤ | (mn.1 : ℝ) ^ 2 + (mn.2 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2}
    have hS_fin : S.Finite := by
      let B : ℤ := ⌈p.1 ^ 2 + p.2 ^ 2⌉ + 1
      refine ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)).subset ?_
      rintro ⟨m, n⟩ hmn
      have hm2 : (m : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
        have := hmn; dsimp only [S, Set.mem_setOf_eq] at this; nlinarith [sq_nonneg (n : ℝ)]
      have hn2 : (n : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
        have := hmn; dsimp only [S, Set.mem_setOf_eq] at this; nlinarith [sq_nonneg (m : ℝ)]
      have hB : p.1 ^ 2 + p.2 ^ 2 < (B : ℝ) := by
        dsimp only [B]; push_cast; linarith [Int.le_ceil (p.1 ^ 2 + p.2 ^ 2)]
      have hm_le : |m| ≤ B := by
        have h1 : |(m : ℝ)| ≤ (B : ℝ) := by
          have : (m : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by
            have hB1 : (1 : ℝ) ≤ (B : ℝ) := by
              dsimp only [B]; push_cast; linarith [Int.le_ceil (p.1 ^ 2 + p.2 ^ 2),
                sq_nonneg p.1, sq_nonneg p.2]
            nlinarith
          rw [← sq_abs] at this
          nlinarith [abs_nonneg (m : ℝ)]
        exact_mod_cast h1
      have hn_le : |n| ≤ B := by
        have h1 : |(n : ℝ)| ≤ (B : ℝ) := by
          have : (n : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by
            have hB1 : (1 : ℝ) ≤ (B : ℝ) := by
              dsimp only [B]; push_cast; linarith [Int.le_ceil (p.1 ^ 2 + p.2 ^ 2),
                sq_nonneg p.1, sq_nonneg p.2]
            nlinarith
          rw [← sq_abs] at this
          nlinarith [abs_nonneg (n : ℝ)]
        exact_mod_cast h1
      exact ⟨abs_le.mp hm_le, abs_le.mp hn_le⟩
    have htsum_fin : ∑' mn : ℤ × ℤ, ENNReal.ofReal (term mn p) =
        ∑ mn ∈ hS_fin.toFinset, ENNReal.ofReal (term mn p) := by
      refine tsum_eq_sum fun mn hmn => ?_
      have hnot : mn ∉ S := fun h => hmn (hS_fin.mem_toFinset.mpr h)
      dsimp only [term, S, Set.mem_setOf_eq] at hnot ⊢
      simp [hnot]
    rw [htsum_fin]
    have hval : ∀ mn ∈ hS_fin.toFinset,
        ENNReal.ofReal (term mn p) = ENNReal.ofReal (Real.exp (-p.1 ^ 2 - p.2 ^ 2)) := by
      intro mn hmn
      have hm : mn ∈ S := hS_fin.mem_toFinset.mp hmn
      dsimp only [term, S, Set.mem_setOf_eq] at hm ⊢
      simp [hm]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    have hcard : S.ncard = hS_fin.toFinset.card := by
      rw [← Set.ncard_coe_finset, hS_fin.coe_toFinset]
    dsimp only [F]
    rw [show {(m, n) : ℤ × ℤ | (m : ℝ) ^ 2 + (n : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2} = S by rfl,
      hcard, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hterm_meas : ∀ mn : ℤ × ℤ, Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (term mn p)) := by
    intro mn
    have hset : MeasurableSet {p : ℝ × ℝ | (mn.1 : ℝ) ^ 2 + (mn.2 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2} :=
      measurableSet_le measurable_const (by fun_prop)
    exact ENNReal.measurable_ofReal.comp (Measurable.ite hset (by fun_prop) measurable_const)
  have hF_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (F p)) := by
    have : (fun p : ℝ × ℝ => ENNReal.ofReal (F p)) =
        fun p => ∑' mn : ℤ × ℤ, ENNReal.ofReal (term mn p) := funext hF_eq_tsum
    rw [this]
    exact Measurable.ennreal_tsum hterm_meas
  have hlintegral_val : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (F p) =
      ENNReal.ofReal (Real.pi * (2 * (∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2))) - 1) ^ 2) := by
    have heq : (fun p : ℝ × ℝ => ENNReal.ofReal (F p)) =
        fun p => ∑' mn : ℤ × ℤ, ENNReal.ofReal (term mn p) := funext hF_eq_tsum
    rw [heq, MeasureTheory.lintegral_tsum (fun mn => (hterm_meas mn).aemeasurable)]
    have hterm_int : ∀ mn : ℤ × ℤ,
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (term mn p) =
        ENNReal.ofReal (Real.pi * Real.exp (-((mn.1 : ℝ) ^ 2 + (mn.2 : ℝ) ^ 2))) := fun mn =>
      lintegral_disk_complement ((mn.1 : ℝ) ^ 2 + (mn.2 : ℝ) ^ 2) (by positivity)
    simp_rw [hterm_int]
    have hfact : ∀ mn : ℤ × ℤ,
        ENNReal.ofReal (Real.pi * Real.exp (-((mn.1 : ℝ) ^ 2 + (mn.2 : ℝ) ^ 2))) =
        ENNReal.ofReal Real.pi *
          (ENNReal.ofReal (Real.exp (-((mn.1 : ℝ) ^ 2))) *
            ENNReal.ofReal (Real.exp (-((mn.2 : ℝ) ^ 2)))) := by
      intro mn
      rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
        ← ENNReal.ofReal_mul (le_of_lt Real.pi_pos), ← Real.exp_add]
      congr 1; congr 1; congr 1
      ring
    simp_rw [hfact]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    have htsum_ofReal : (∑' m : ℤ, ENNReal.ofReal (Real.exp (-((m : ℝ) ^ 2)))) =
        ENNReal.ofReal (∑' m : ℤ, Real.exp (-((m : ℝ) ^ 2))) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun m => le_of_lt (Real.exp_pos _))
        summable_exp_neg_sq_int).symm
    rw [htsum_ofReal, tsum_exp_neg_sq_int]
    have hnn : 0 ≤ 2 * (∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2))) - 1 := by
      rw [← tsum_exp_neg_sq_int]
      exact tsum_nonneg fun m => le_of_lt (Real.exp_pos _)
    rw [← ENNReal.ofReal_mul hnn, ← ENNReal.ofReal_mul (le_of_lt Real.pi_pos), sq]
  have hF_nn : ∀ p : ℝ × ℝ, 0 ≤ F p := fun p =>
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))
  have hF_int : MeasureTheory.Integrable F (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) := by
    have hmeas_F : Measurable F := by
      have : F = fun p => (ENNReal.ofReal (F p)).toReal := by
        ext p; exact (ENNReal.toReal_ofReal (hF_nn p)).symm
      rw [this]
      exact ENNReal.measurable_toReal.comp hF_meas
    refine ⟨hmeas_F.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hF_nn),
      hlintegral_val]
    exact ENNReal.ofReal_lt_top
  have hprod_eq : ∫ p : ℝ × ℝ, F p =
      Real.pi * (2 * (∑' k : ℕ, Real.exp (-((k : ℝ) ^ 2))) - 1) ^ 2 := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF_nn)
      hF_int.aestronglyMeasurable, hlintegral_val,
      ENNReal.toReal_ofReal (by positivity)]
  have hswap : (∫ y : ℝ, ∫ x : ℝ, F (x, y)) = ∫ p : ℝ × ℝ, F p := by
    have hF_int' : MeasureTheory.Integrable F
        (MeasureTheory.volume.prod MeasureTheory.volume) := by
      rwa [← MeasureTheory.Measure.volume_eq_prod]
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod_symm F hF_int']
  simpa only [F] using hswap.trans hprod_eq
