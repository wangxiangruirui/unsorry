import Mathlib

open Topology Filter Nat Function Polynomial
noncomputable abbrev putnam_1992_b3_solution : ℝ := 4 + Real.pi

theorem putnam_1992_b3 (a : (Fin 2 → ℝ) → (ℕ → ℝ))
  (ha : ∀ p, (a p) 0 = p 0 ∧ (∀ n, (a p) (n + 1) = (((a p) n) ^ 2 + (p 1) ^ 2) / 2)) :
  putnam_1992_b3_solution = (MeasureTheory.volume {p | ∃ L, Tendsto (a p) atTop (𝓝 L)}).toReal := by
  let S : Set (Fin 2 → ℝ) := {p | |p 1| ≤ 1 ∧ |p 0| ≤ 1 + Real.sqrt (1 - (p 1) ^ 2)}
  have hS_eq : {p : Fin 2 → ℝ | ∃ L, Tendsto (a p) atTop (𝓝 L)} = S := by
    ext p
    simp only [Set.mem_setOf_eq, S]
    set x := p 0
    set y := p 1
    have ha0 : a p 0 = x := (ha p).1
    have hasucc : ∀ n, a p (n + 1) = ((a p n) ^ 2 + y ^ 2) / 2 := (ha p).2
    constructor
    · rintro ⟨L, hL⟩
      have hL_succ : Tendsto (fun n => a p (n + 1)) atTop (𝓝 L) :=
        hL.comp (tendsto_add_atTop_nat 1)
      have hL_rhs : Tendsto (fun n => ((a p n) ^ 2 + y ^ 2) / 2) atTop (𝓝 ((L ^ 2 + y ^ 2) / 2)) :=
        ((hL.pow 2).add tendsto_const_nhds).div_const 2
      have hfun : (fun n => a p (n + 1)) = fun n => ((a p n) ^ 2 + y ^ 2) / 2 := funext hasucc
      rw [hfun] at hL_succ
      have hfix : L = (L ^ 2 + y ^ 2) / 2 := tendsto_nhds_unique hL_succ hL_rhs
      have hy2_le : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (L - 1)]
      have hy_abs : |y| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]
        exact hy2_le
      refine ⟨hy_abs, ?_⟩
      set s := Real.sqrt (1 - y ^ 2)
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
      set α := 1 - s
      set β := 1 + s
      by_contra hgt
      push_neg at hgt
      have hx2_gt : β ^ 2 < x ^ 2 := by
        have hβ_nn : 0 ≤ β := by dsimp only [β]; linarith
        have h1 : β < |x| := hgt
        have h2 : β ^ 2 < |x| ^ 2 := by nlinarith
        rwa [sq_abs] at h2
      have hu1_gt : β < a p 1 := by
        rw [hasucc 0, ha0]
        have hβ_fix : (β ^ 2 + y ^ 2) / 2 = β := by dsimp only [β]; linarith [hs_sq]
        linarith
      have hα_le_β : α ≤ β := by dsimp only [α, β]; linarith
      set δ := (a p 1 - α) * (a p 1 - β) / 2
      have hδ_pos : 0 < δ := by
        dsimp only [δ]
        have : 0 < (a p 1 - α) * (a p 1 - β) := mul_pos (by linarith) (by linarith)
        linarith
      have hgrow : ∀ k : ℕ, a p 1 + (k : ℝ) * δ ≤ a p (k + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [hasucc (k + 1), Nat.cast_succ]
          have hge1 : a p 1 ≤ a p (k + 1) := by
            have : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hδ_pos)
            linarith
          have hdiff : ((a p (k + 1)) ^ 2 + y ^ 2) / 2 - a p (k + 1) =
              (a p (k + 1) - α) * (a p (k + 1) - β) / 2 := by
            dsimp only [α, β]; linarith [hs_sq]
          have hstep : δ ≤ (a p (k + 1) - α) * (a p (k + 1) - β) / 2 := by
            dsimp only [δ]
            have : (a p 1 - α) * (a p 1 - β) ≤ (a p (k + 1) - α) * (a p (k + 1) - β) :=
              mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
            linarith
          linarith
      have hev : ∀ᶠ n in atTop, a p n < L + 1 := hL.eventually (Iio_mem_nhds (by linarith))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      obtain ⟨k, hk⟩ := exists_nat_gt (max ((L + 1 - a p 1) / δ) (N : ℝ))
      have hkN : N ≤ k + 1 := by
        have : (N : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
        have : N < k := by exact_mod_cast this
        omega
      have hlt := hN (k + 1) hkN
      have hge := hgrow k
      have hk_gt : (L + 1 - a p 1) / δ < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
      have hmul : L + 1 - a p 1 < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk_gt
      linarith
    · rintro ⟨hy_abs, hx_abs⟩
      have hy2_le : y ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg y]
      set s := Real.sqrt (1 - y ^ 2)
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
      set α := 1 - s
      set β := 1 + s
      have hα_nn : 0 ≤ α := by
        dsimp only [α]
        have : s ≤ 1 := by nlinarith [sq_nonneg y]
        linarith
      have hα_le_β : α ≤ β := by dsimp only [α, β]; linarith
      have hα_fix : (α ^ 2 + y ^ 2) / 2 = α := by dsimp only [α]; linarith [hs_sq]
      have hβ_fix : (β ^ 2 + y ^ 2) / 2 = β := by dsimp only [β]; linarith [hs_sq]
      have hstep_diff : ∀ t : ℝ, (t ^ 2 + y ^ 2) / 2 - t = (t - α) * (t - β) / 2 := fun t => by
        dsimp only [α, β]; linarith [hs_sq]
      have hu1_nn : 0 ≤ a p 1 := by rw [hasucc 0]; positivity
      have hu1_le_β : a p 1 ≤ β := by
        rw [hasucc 0, ha0]
        have hx2 : x ^ 2 ≤ β ^ 2 := by
          rw [← sq_abs]
          have hβ_nn : 0 ≤ β := by dsimp only [β]; linarith
          nlinarith [abs_nonneg x]
        linarith
      rcases le_total (a p 1) α with h1α | hα1
      · have hinv : ∀ k : ℕ, 0 ≤ a p (k + 1) ∧ a p (k + 1) ≤ α := by
          intro k
          induction k with
          | zero => exact ⟨hu1_nn, h1α⟩
          | succ k ih =>
            rw [hasucc (k + 1)]
            refine ⟨by positivity, ?_⟩
            have hsq : (a p (k + 1)) ^ 2 ≤ α ^ 2 := by nlinarith [ih.1, ih.2]
            linarith
        have hmono : Monotone (fun k : ℕ => a p (k + 1)) := by
          refine monotone_nat_of_le_succ fun k => ?_
          rw [hasucc (k + 1)]
          have h1 := (hinv k).2
          have hdiff := hstep_diff (a p (k + 1))
          have hprod : 0 ≤ (a p (k + 1) - α) * (a p (k + 1) - β) :=
            mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          linarith
        have hbdd : BddAbove (Set.range (fun k : ℕ => a p (k + 1))) :=
          ⟨α, by rintro _ ⟨k, rfl⟩; exact (hinv k).2⟩
        refine ⟨⨆ k : ℕ, a p (k + 1), ?_⟩
        exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciSup hmono hbdd)
      · have hinv : ∀ k : ℕ, α ≤ a p (k + 1) ∧ a p (k + 1) ≤ β := by
          intro k
          induction k with
          | zero => exact ⟨hα1, hu1_le_β⟩
          | succ k ih =>
            rw [hasucc (k + 1)]
            have hsq1 : α ^ 2 ≤ (a p (k + 1)) ^ 2 := by nlinarith [ih.1, hα_nn]
            have hsq2 : (a p (k + 1)) ^ 2 ≤ β ^ 2 := by nlinarith [ih.1, ih.2, hα_nn]
            exact ⟨by linarith, by linarith⟩
        have hanti : Antitone (fun k : ℕ => a p (k + 1)) := by
          refine antitone_nat_of_succ_le fun k => ?_
          rw [hasucc (k + 1)]
          have h1 := (hinv k).1
          have h2 := (hinv k).2
          have hdiff := hstep_diff (a p (k + 1))
          have hprod : (a p (k + 1) - α) * (a p (k + 1) - β) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          linarith
        have hbdd : BddBelow (Set.range (fun k : ℕ => a p (k + 1))) :=
          ⟨α, by rintro _ ⟨k, rfl⟩; exact (hinv k).1⟩
        refine ⟨⨅ k : ℕ, a p (k + 1), ?_⟩
        exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf hanti hbdd)
  rw [hS_eq]
  -- Compute volume S via MeasurableEquiv.finTwoArrow and Tonelli's theorem
  let Sprod : Set (ℝ × ℝ) := {q | |q.2| ≤ 1 ∧ |q.1| ≤ 1 + Real.sqrt (1 - q.2 ^ 2)}
  have hS_pre : S = (@MeasurableEquiv.finTwoArrow ℝ _) ⁻¹' Sprod := by
    ext p; rfl
  have hSprod_meas : MeasurableSet Sprod := by
    have h1 : MeasurableSet {q : ℝ × ℝ | |q.2| ≤ 1} :=
      measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const
    have h2 : MeasurableSet {q : ℝ × ℝ | |q.1| ≤ 1 + Real.sqrt (1 - q.2 ^ 2)} :=
      measurableSet_le (continuous_abs.comp continuous_fst).measurable
        (continuous_const.add (Real.continuous_sqrt.comp
          (continuous_const.sub (continuous_snd.pow 2)))).measurable
    exact h1.inter h2
  have hvol_eq : MeasureTheory.volume S = MeasureTheory.volume Sprod := by
    rw [hS_pre]
    exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).measure_preimage hSprod_meas.nullMeasurableSet
  rw [hvol_eq]
  have hvol_prod : MeasureTheory.volume Sprod = ENNReal.ofReal (4 + Real.pi) := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply_symm hSprod_meas]
    have hslice : ∀ y : ℝ,
        MeasureTheory.volume ((fun x : ℝ => (x, y)) ⁻¹' Sprod) =
          if y ∈ Set.Icc (-1 : ℝ) 1 then ENNReal.ofReal (2 + 2 * Real.sqrt (1 - y ^ 2)) else 0 := by
      intro y
      by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
      · rw [if_pos hy]
        have hset : ((fun x : ℝ => (x, y)) ⁻¹' Sprod) =
            Set.Icc (-(1 + Real.sqrt (1 - y ^ 2))) (1 + Real.sqrt (1 - y ^ 2)) := by
          ext x
          simp only [Set.mem_preimage, Sprod, Set.mem_setOf_eq, Set.mem_Icc, abs_le]
          exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
        rw [hset, Real.volume_Icc]
        congr 1; ring
      · rw [if_neg hy]
        have hnot : ¬|y| ≤ 1 := fun h => hy (abs_le.mp h)
        have hset : ((fun x : ℝ => (x, y)) ⁻¹' Sprod) = ∅ := by
          ext x; simp only [Set.mem_preimage, Sprod, Set.mem_setOf_eq, hnot, false_and, Set.mem_empty_iff_false]
        rw [hset, MeasureTheory.measure_empty]
    simp_rw [hslice]
    have hind : (fun y : ℝ => if y ∈ Set.Icc (-1 : ℝ) 1 then ENNReal.ofReal (2 + 2 * Real.sqrt (1 - y ^ 2)) else 0) =
        Set.indicator (Set.Icc (-1 : ℝ) 1) (fun y => ENNReal.ofReal (2 + 2 * Real.sqrt (1 - y ^ 2))) := by
      funext y; simp [Set.indicator]
    rw [hind, MeasureTheory.lintegral_indicator measurableSet_Icc]
    have hcont : ContinuousOn (fun y : ℝ => 2 + 2 * Real.sqrt (1 - y ^ 2)) (Set.Icc (-1 : ℝ) 1) :=
      (continuous_const.add (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))))).continuousOn
    have hint : MeasureTheory.IntegrableOn (fun y : ℝ => 2 + 2 * Real.sqrt (1 - y ^ 2))
        (Set.Icc (-1 : ℝ) 1) MeasureTheory.volume := hcont.integrableOn_Icc
    have hnn : ∀ y : ℝ, 0 ≤ 2 + 2 * Real.sqrt (1 - y ^ 2) := fun y => by
      linarith [Real.sqrt_nonneg (1 - y ^ 2)]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
    congr 1
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcont_sq : Continuous (fun y : ℝ => Real.sqrt (1 - y ^ 2)) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
    rw [intervalIntegral.integral_add intervalIntegrable_const
        ((continuous_const.mul hcont_sq).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_sqrt_one_sub_sq, smul_eq_mul]
    ring
  rw [hvol_prod, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
