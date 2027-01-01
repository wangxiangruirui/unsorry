import Mathlib

open Matrix Filter Topology Set Nat
abbrev putnam_1969_a1_solution : Set (Set ℝ) := {{x} | x : ℝ} ∪ {Set.Ici x | x : ℝ} ∪ {Set.Iic x | x : ℝ} ∪ {Set.Iio x | x : ℝ} ∪ {Set.Ioi x | x : ℝ} ∪ {Set.univ}

private lemma putnam_1969_a1_bounded_poly_const (p : Polynomial ℝ) (M : ℝ)
    (hbd : ∀ t : ℝ, |p.eval t| ≤ M) : ∀ t : ℝ, p.eval t = p.eval 0 := by
  by_cases hdeg : p.natDegree = 0
  · intro t
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    simp
  · exfalso
    have hpos : 0 < p.degree := by
      have hp0 : p ≠ 0 := by
        intro h; subst h; exact hdeg rfl
      rw [Polynomial.degree_eq_natDegree hp0]
      exact_mod_cast Nat.pos_of_ne_zero hdeg
    rcases le_or_gt 0 p.leadingCoeff with hlc | hlc
    · have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p hpos hlc
      obtain ⟨t, ht⟩ := (Filter.tendsto_atTop.mp htend (M + 1)).exists
      have := (abs_le.mp (hbd t)).2
      linarith
    · have htend := Polynomial.tendsto_atBot_of_leadingCoeff_nonpos p hpos hlc.le
      obtain ⟨t, ht⟩ := (Filter.tendsto_atBot.mp htend (-(M + 1))).exists
      have := (abs_le.mp (hbd t)).1
      linarith

theorem putnam_1969_a1 : {{z : ℝ | ∃ x : Fin 2 → ℝ, MvPolynomial.eval x f = z} | f : MvPolynomial (Fin 2) ℝ} = putnam_1969_a1_solution := by
  ext R
  simp only [Set.mem_setOf_eq, putnam_1969_a1_solution, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, rfl⟩
    have hcont : Continuous (fun x : Fin 2 → ℝ => MvPolynomial.eval x f) := by
      induction f using MvPolynomial.induction_on with
      | C a =>
        simpa [MvPolynomial.eval_C] using continuous_const
      | add p q hp hq =>
        simpa [map_add] using hp.add hq
      | mul_X p i hp =>
        simpa [map_mul, MvPolynomial.eval_X] using hp.mul (continuous_apply i)
    let S : Set ℝ := {z : ℝ | ∃ x : Fin 2 → ℝ, MvPolynomial.eval x f = z}
    have hS_range : S = Set.range (fun x : Fin 2 → ℝ => MvPolynomial.eval x f) := rfl
    have hconn : IsPreconnected S := by
      rw [hS_range, ← Set.image_univ]
      exact isPreconnected_univ.image _ hcont.continuousOn
    have hord : S.OrdConnected := hconn.ordConnected
    have hne : S.Nonempty := ⟨MvPolynomial.eval 0 f, 0, rfl⟩
    by_cases hbb : BddBelow S
    · by_cases hba : BddAbove S
      · left; left; left; left; left
        obtain ⟨lo, hlo⟩ := hbb
        obtain ⟨hi, hhi⟩ := hba
        let M : ℝ := max |lo| |hi|
        have hbd : ∀ x : Fin 2 → ℝ, |MvPolynomial.eval x f| ≤ M := by
          intro x
          have hmem : MvPolynomial.eval x f ∈ S := ⟨x, rfl⟩
          have h1 : lo ≤ MvPolynomial.eval x f := hlo hmem
          have h2 : MvPolynomial.eval x f ≤ hi := hhi hmem
          rw [abs_le]
          constructor
          · calc -M ≤ -|lo| := neg_le_neg (le_max_left _ _)
              _ ≤ lo := neg_abs_le lo
              _ ≤ MvPolynomial.eval x f := h1
          · calc MvPolynomial.eval x f ≤ hi := h2
              _ ≤ |hi| := le_abs_self hi
              _ ≤ M := le_max_right _ _
        have heval_aeval : ∀ (g : MvPolynomial (Fin 2) ℝ) (v : Fin 2 → Polynomial ℝ) (t : ℝ),
            (MvPolynomial.aeval v g).eval t = MvPolynomial.eval (fun i => (v i).eval t) g := by
          intro g v t
          induction g using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
          | mul_X p i hp => rw [map_mul, map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
        have hconst : ∀ x : Fin 2 → ℝ, MvPolynomial.eval x f = MvPolynomial.eval 0 f := by
          intro x
          let p1 : Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (x 1)] f
          have hp1 : ∀ t : ℝ, p1.eval t = MvPolynomial.eval ![t, x 1] f := by
            intro t
            rw [heval_aeval f ![Polynomial.X, Polynomial.C (x 1)] t]
            exact congrArg (fun v => MvPolynomial.eval v f) (funext fun i => by fin_cases i <;> simp)
          have hstep1 : MvPolynomial.eval ![x 0, x 1] f = MvPolynomial.eval ![0, x 1] f := by
            rw [← hp1 (x 0), ← hp1 0]
            exact putnam_1969_a1_bounded_poly_const p1 M (fun t => by rw [hp1 t]; exact hbd _) (x 0)
          let p2 : Polynomial ℝ := MvPolynomial.aeval ![0, Polynomial.X] f
          have hp2 : ∀ t : ℝ, p2.eval t = MvPolynomial.eval ![0, t] f := by
            intro t
            rw [heval_aeval f ![0, Polynomial.X] t]
            exact congrArg (fun v => MvPolynomial.eval v f) (funext fun i => by fin_cases i <;> simp)
          have hstep2 : MvPolynomial.eval ![0, x 1] f = MvPolynomial.eval ![0, 0] f := by
            rw [← hp2 (x 1), ← hp2 0]
            exact putnam_1969_a1_bounded_poly_const p2 M (fun t => by rw [hp2 t]; exact hbd _) (x 1)
          have hx_eq : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
          have h0_eq : (0 : Fin 2 → ℝ) = ![0, 0] := by ext i; fin_cases i <;> rfl
          rw [hx_eq, hstep1, hstep2, ← h0_eq]
        refine ⟨MvPolynomial.eval 0 f, ?_⟩
        ext z
        simp only [Set.mem_singleton_iff, Set.mem_setOf_eq]
        constructor
        · rintro rfl; exact ⟨0, rfl⟩
        · rintro ⟨x, rfl⟩; exact hconst x
      · let m := sInf S
        have hgt_mem : ∀ z : ℝ, m < z → z ∈ S := by
          intro z hz
          obtain ⟨a, haS, haz⟩ := exists_lt_of_csInf_lt hne hz
          have hnot_ub : ¬∀ y ∈ S, y ≤ z := fun h => hba ⟨z, h⟩
          push_neg at hnot_ub
          obtain ⟨b, hbS, hzb⟩ := hnot_ub
          exact hord.out haS hbS ⟨haz.le, hzb.le⟩
        by_cases hm : m ∈ S
        · left; left; left; left; right
          refine ⟨m, ?_⟩
          ext z
          simp only [Set.mem_Ici]
          constructor
          · intro hz
            rcases eq_or_lt_of_le hz with rfl | hlt
            · exact hm
            · exact hgt_mem z hlt
          · intro hz
            exact csInf_le hbb hz
        · left; right
          refine ⟨m, ?_⟩
          ext z
          simp only [Set.mem_Ioi]
          constructor
          · exact hgt_mem z
          · intro hz
            have hle : m ≤ z := csInf_le hbb hz
            exact lt_of_le_of_ne hle (fun heq => hm (heq ▸ hz))
    · by_cases hba : BddAbove S
      · let M := sSup S
        have hlt_mem : ∀ z : ℝ, z < M → z ∈ S := by
          intro z hz
          obtain ⟨b, hbS, hzb⟩ := exists_lt_of_lt_csSup hne hz
          have hnot_lb : ¬∀ y ∈ S, z ≤ y := fun h => hbb ⟨z, h⟩
          push_neg at hnot_lb
          obtain ⟨a, haS, haz⟩ := hnot_lb
          exact hord.out haS hbS ⟨haz.le, hzb.le⟩
        by_cases hM : M ∈ S
        · left; left; left; right
          refine ⟨M, ?_⟩
          ext z
          simp only [Set.mem_Iic]
          constructor
          · intro hz
            rcases eq_or_lt_of_le hz with rfl | hlt
            · exact hM
            · exact hlt_mem z hlt
          · intro hz
            exact le_csSup hba hz
        · left; left; right
          refine ⟨M, ?_⟩
          ext z
          simp only [Set.mem_Iio]
          constructor
          · exact hlt_mem z
          · intro hz
            have hle : z ≤ M := le_csSup hba hz
            exact lt_of_le_of_ne hle (fun heq => hM (heq ▸ hz))
      · right
        ext z
        simp only [Set.mem_univ, iff_true]
        have hnot_lb : ¬∀ y ∈ S, z ≤ y := fun h => hbb ⟨z, h⟩
        have hnot_ub : ¬∀ y ∈ S, y ≤ z := fun h => hba ⟨z, h⟩
        push_neg at hnot_lb hnot_ub
        obtain ⟨a, haS, haz⟩ := hnot_lb
        obtain ⟨b, hbS, hzb⟩ := hnot_ub
        exact hord.out haS hbS ⟨haz.le, hzb.le⟩
  · rintro (((((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩) | rfl)
    · refine ⟨MvPolynomial.C a, ?_⟩
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, MvPolynomial.eval_C]
      constructor
      · rintro ⟨_, rfl⟩; rfl
      · rintro rfl; exact ⟨0, rfl⟩
    · refine ⟨MvPolynomial.X 0 ^ 2 + MvPolynomial.C a, ?_⟩
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_Ici, map_add, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_C]
      constructor
      · rintro ⟨x, rfl⟩; linarith [sq_nonneg (x 0)]
      · intro hz
        refine ⟨![Real.sqrt (z - a), 0], ?_⟩
        simp only [Matrix.cons_val_zero, Real.sq_sqrt (sub_nonneg.mpr hz)]
        ring
    · refine ⟨-MvPolynomial.X 0 ^ 2 + MvPolynomial.C a, ?_⟩
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_Iic, map_add, map_neg, map_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_C]
      constructor
      · rintro ⟨x, rfl⟩; linarith [sq_nonneg (x 0)]
      · intro hz
        refine ⟨![Real.sqrt (a - z), 0], ?_⟩
        simp only [Matrix.cons_val_zero, Real.sq_sqrt (sub_nonneg.mpr hz)]
        ring
    · refine ⟨-((MvPolynomial.X 0 * MvPolynomial.X 1 - 1) ^ 2 + MvPolynomial.X 0 ^ 2) +
        MvPolynomial.C a, ?_⟩
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_Iio, map_add, map_neg, map_pow, map_sub, map_mul,
        map_one, MvPolynomial.eval_X, MvPolynomial.eval_C]
      constructor
      · rintro ⟨x, rfl⟩
        have hpos : 0 < (x 0 * x 1 - 1) ^ 2 + x 0 ^ 2 := by
          by_contra hle
          push_neg at hle
          have h1 : x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 * x 1 - 1), sq_nonneg (x 0)]
          have h2 : (x 0 * x 1 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 * x 1 - 1), sq_nonneg (x 0)]
          have hx0 : x 0 = 0 := sq_eq_zero_iff.mp h1
          rw [hx0, zero_mul, zero_sub] at h2
          norm_num at h2
        linarith
      · intro hz
        have hpos : 0 < a - z := by linarith
        let t := Real.sqrt (a - z)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr hpos
        refine ⟨![t, t⁻¹], ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv_cancel₀ ht_pos.ne', sub_self,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        have htsq : t ^ 2 = a - z := Real.sq_sqrt hpos.le
        linarith
    · refine ⟨(MvPolynomial.X 0 * MvPolynomial.X 1 - 1) ^ 2 + MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C a, ?_⟩
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_Ioi, map_add, map_pow, map_sub, map_mul, map_one,
        MvPolynomial.eval_X, MvPolynomial.eval_C]
      constructor
      · rintro ⟨x, rfl⟩
        have hpos : 0 < (x 0 * x 1 - 1) ^ 2 + x 0 ^ 2 := by
          by_contra hle
          push_neg at hle
          have h1 : x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 * x 1 - 1), sq_nonneg (x 0)]
          have h2 : (x 0 * x 1 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 * x 1 - 1), sq_nonneg (x 0)]
          have hx0 : x 0 = 0 := sq_eq_zero_iff.mp h1
          rw [hx0, zero_mul, zero_sub] at h2
          norm_num at h2
        linarith
      · intro hz
        have hpos : 0 < z - a := by linarith
        let t := Real.sqrt (z - a)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr hpos
        refine ⟨![t, t⁻¹], ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv_cancel₀ ht_pos.ne', sub_self,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        have htsq : t ^ 2 = z - a := Real.sq_sqrt hpos.le
        linarith
    · refine ⟨MvPolynomial.X 0, ?_⟩
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, MvPolynomial.eval_X]
      exact ⟨![z, 0], rfl⟩
