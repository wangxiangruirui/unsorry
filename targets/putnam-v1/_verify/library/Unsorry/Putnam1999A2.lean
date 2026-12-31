import Mathlib

private lemma poly_lim_nonneg (g : Polynomial ℝ) (r : ℝ)
    (hg : ∀ x > r, 0 ≤ g.eval x) : 0 ≤ g.eval r := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := r)) (-g.eval r) (by linarith)
  have hdist : dist (r + δ / 2) r < δ := by
    rw [Real.dist_eq, show r + δ / 2 - r = δ / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have hval := hball hdist
  rw [Real.dist_eq] at hval
  have hge := hg (r + δ / 2) (by linarith)
  have habs := (abs_lt.mp hval).2
  linarith

private lemma poly_lim_nonpos (g : Polynomial ℝ) (r : ℝ)
    (hg : ∀ x < r, g.eval x ≤ 0) : g.eval r ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := r)) (g.eval r) (by linarith)
  have hdist : dist (r - δ / 2) r < δ := by
    rw [Real.dist_eq, show r - δ / 2 - r = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hval := hball hdist
  rw [Real.dist_eq] at hval
  have hle := hg (r - δ / 2) (by linarith)
  have habs := (abs_lt.mp hval).1
  linarith

private lemma quad_degree_eq_two (a b : ℝ) :
    ((Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)).degree = 2 := by
  set Q : Polynomial ℝ := (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)
  have hQ_exp : Q = Polynomial.X ^ 2 + Polynomial.C (-2 * a) * Polynomial.X +
      Polynomial.C (a ^ 2 + b ^ 2) := by
    dsimp only [Q]
    rw [sub_sq]
    simp only [map_add, map_mul, map_neg, map_ofNat, map_pow]
    ring
  have hQ2 : Q.coeff 2 = 1 := by
    rw [hQ_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> first | tauto | omega | ring
  have hQ_gt : ∀ m : ℕ, 2 < m → Q.coeff m = 0 := by
    intro m hm
    rw [hQ_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> first | tauto | omega | ring
  apply le_antisymm
  · rw [Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    exact hQ_gt m (by exact_mod_cast hm)
  · exact Polynomial.le_degree_of_ne_zero (by rw [hQ2]; norm_num)

private lemma poly_eq_linear_of_degree_lt_two (R : Polynomial ℝ) (hR_deg : R.degree < 2) :
    R = Polynomial.C (R.coeff 1) * Polynomial.X + Polynomial.C (R.coeff 0) := by
  ext k
  rcases k with _ | _ | k
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C]
    split_ifs <;> first | tauto | omega | ring
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C]
    split_ifs <;> first | tauto | omega | ring
  · have hk0 : R.coeff (k + 2) = 0 := by
      apply Polynomial.coeff_eq_zero_of_degree_lt
      exact lt_of_lt_of_le hR_deg (by exact_mod_cast (show 2 ≤ k + 2 by omega))
    rw [hk0]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C]
    split_ifs <;> first | tauto | omega | ring

private lemma poly_quad_factor_of_no_real_root (q : Polynomial ℝ)
    (hq0 : q ≠ 0) (hdeg0 : q.natDegree ≠ 0) (hq : ∀ x, q.eval x ≥ 0)
    (hroot : ∀ r : ℝ, q.eval r ≠ 0) :
    ∃ (a b : ℝ) (s : Polynomial ℝ),
      q = ((Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)) * s ∧
      s.natDegree < q.natDegree ∧
      ∀ x, s.eval x ≥ 0 := by
  have hdeg_pos : 0 < (q.map (algebraMap ℝ ℂ)).degree := by
    rw [Polynomial.degree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ))]
    rw [Polynomial.degree_eq_natDegree hq0]
    exact_mod_cast Nat.pos_of_ne_zero hdeg0
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
  set a : ℝ := z.re
  set b : ℝ := z.im
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hz_eq : z = algebraMap ℝ ℂ a := by
      rw [← Complex.re_add_im z]
      change (a : ℂ) + (b : ℂ) * Complex.I = (a : ℂ)
      rw [hb0]
      simp
    have hroot_a : q.eval a = 0 := by
      have hz' : q.eval₂ (algebraMap ℝ ℂ) z = 0 := by
        rwa [Polynomial.IsRoot.def, Polynomial.eval_map] at hz
      have hhom := Polynomial.hom_eval₂ q (RingHom.id ℝ) (algebraMap ℝ ℂ) a
      rw [RingHom.comp_id, Polynomial.eval₂_id] at hhom
      rw [hz_eq, ← hhom] at hz'
      exact RingHom.injective (algebraMap ℝ ℂ) (by simpa using hz')
    exact hroot a hroot_a
  let Q : Polynomial ℝ := (Polynomial.X - Polynomial.C a) ^ 2 + Polynomial.C (b ^ 2)
  have hQ_deg : Q.degree = 2 := quad_degree_eq_two a b
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.degree_zero] at hQ_deg
    exact absurd hQ_deg (by decide)
  have hQ_natDeg : Q.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hQ_deg
  set s : Polynomial ℝ := q / Q
  set R : Polynomial ℝ := q % Q
  have hdiv : Q * s + R = q := EuclideanDomain.div_add_mod q Q
  have hR_deg : R.degree < 2 := by
    rw [← hQ_deg]
    exact Polynomial.degree_mod_lt q hQ_ne
  have hR_eq : R = Polynomial.C (R.coeff 1) * Polynomial.X + Polynomial.C (R.coeff 0) :=
    poly_eq_linear_of_degree_lt_two R hR_deg
  have hQ_eval_z : Q.eval₂ (algebraMap ℝ ℂ) z = 0 := by
    dsimp only [Q]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hz_sub : z - algebraMap ℝ ℂ a = (b : ℂ) * Complex.I := by
      have := Complex.re_add_im z
      change (a : ℂ) + (b : ℂ) * Complex.I = z at this
      change z - (a : ℂ) = (b : ℂ) * Complex.I
      linear_combination -this
    rw [hz_sub]
    change ((b : ℂ) * Complex.I) ^ 2 + ((b ^ 2 : ℝ) : ℂ) = 0
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  have hR_eval_z : R.eval₂ (algebraMap ℝ ℂ) z = 0 := by
    have hq_z : q.eval₂ (algebraMap ℝ ℂ) z = 0 := by
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map] at hz
    have h := congrArg (Polynomial.eval₂ (algebraMap ℝ ℂ) z) hdiv
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hQ_eval_z, zero_mul, zero_add,
      hq_z] at h
    exact h
  have hR_lin : (R.coeff 1 : ℂ) * z + (R.coeff 0 : ℂ) = 0 := by
    rw [hR_eq] at hR_eval_z
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X] using hR_eval_z
  have hR1 : R.coeff 1 = 0 := by
    have him := congrArg Complex.im hR_lin
    simp at him
    exact him.resolve_right hb_ne
  have hR0 : R.coeff 0 = 0 := by
    have hre := congrArg Complex.re hR_lin
    simp [hR1] at hre
    exact hre
  have hR_zero : R = 0 := by
    rw [hR_eq, hR1, hR0]
    simp
  have hqs : q = Q * s := by
    rw [← hdiv, hR_zero, add_zero]
  have hs_ne : s ≠ 0 := by
    intro hs0
    rw [hs0, mul_zero] at hqs
    exact hq0 hqs
  have hs_deg : s.natDegree < q.natDegree := by
    have hnd : q.natDegree = Q.natDegree + s.natDegree := by
      rw [hqs, Polynomial.natDegree_mul hQ_ne hs_ne]
    omega
  have hs_nonneg : ∀ x, s.eval x ≥ 0 := by
    intro x
    have hx := hq x
    rw [hqs, Polynomial.eval_mul] at hx
    have hQx : 0 < Q.eval x := by
      dsimp only [Q]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb_ne
      have hxa : 0 ≤ (x - a) ^ 2 := sq_nonneg (x - a)
      linarith
    nlinarith
  exact ⟨a, b, s, hqs, hs_deg, hs_nonneg⟩

private lemma poly_eq_sum_two_sq : ∀ d : ℕ, ∀ q : Polynomial ℝ,
    q.natDegree ≤ d → (∀ x, q.eval x ≥ 0) → ∃ u v : Polynomial ℝ, q = u ^ 2 + v ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro q hdeg hq
    by_cases hq0 : q = 0
    · exact ⟨0, 0, by rw [hq0]; ring⟩
    · by_cases hdeg0 : q.natDegree = 0
      · have hC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : 0 ≤ q.coeff 0 := by
          have := hq 0
          rw [hC, Polynomial.eval_C] at this
          exact this
        refine ⟨Polynomial.C (Real.sqrt (q.coeff 0)), 0, ?_⟩
        rw [zero_pow (by norm_num : 2 ≠ 0), add_zero, ← map_pow, Real.sq_sqrt hc0, ← hC]
      · by_cases hroot : ∃ r : ℝ, q.eval r = 0
        · rcases hroot with ⟨r, hr⟩
          have hdvd1 : Polynomial.X - Polynomial.C r ∣ q :=
            Polynomial.dvd_iff_isRoot.mpr hr
          rcases hdvd1 with ⟨q₁, hq1⟩
          have hq1_root : q₁.eval r = 0 := by
            have hge : 0 ≤ q₁.eval r := poly_lim_nonneg q₁ r fun x hx => by
              have := hq x
              rw [hq1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C] at this
              nlinarith
            have hle : q₁.eval r ≤ 0 := poly_lim_nonpos q₁ r fun x hx => by
              have := hq x
              rw [hq1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                Polynomial.eval_C] at this
              nlinarith
            linarith
          have hdvd2 : Polynomial.X - Polynomial.C r ∣ q₁ :=
            Polynomial.dvd_iff_isRoot.mpr hq1_root
          rcases hdvd2 with ⟨s, hs⟩
          have hqs : q = (Polynomial.X - Polynomial.C r) ^ 2 * s := by
            rw [hq1, hs]
            ring
          have hs_ne : s ≠ 0 := by
            intro hs0
            rw [hs0, mul_zero] at hqs
            exact hq0 hqs
          have hsq_ne : (Polynomial.X - Polynomial.C r) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r)
          have hs_deg : s.natDegree < d := by
            have hnd : q.natDegree = ((Polynomial.X - Polynomial.C r) ^ 2).natDegree + s.natDegree := by
              rw [hqs, Polynomial.natDegree_mul hsq_ne hs_ne]
            have hnd2 : ((Polynomial.X - Polynomial.C r) ^ 2).natDegree = 2 := by
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
            omega
          have hs_nonneg : ∀ x, s.eval x ≥ 0 := by
            intro x
            by_cases hxr : x = r
            · rw [hxr]
              exact poly_lim_nonneg s r fun t ht => by
                have := hq t
                rw [hqs, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                  Polynomial.eval_X, Polynomial.eval_C] at this
                have hpos : 0 < (t - r) ^ 2 := sq_pos_of_pos (by linarith)
                nlinarith
            · have := hq x
              rw [hqs, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
                Polynomial.eval_X, Polynomial.eval_C] at this
              have hpos : 0 < (x - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxr)
              nlinarith
          obtain ⟨u, v, huv⟩ := ih s.natDegree hs_deg s le_rfl hs_nonneg
          refine ⟨(Polynomial.X - Polynomial.C r) * u, (Polynomial.X - Polynomial.C r) * v, ?_⟩
          rw [hqs, huv]
          ring
        · push_neg at hroot
          obtain ⟨a, b, s, hqs, hs_deg, hs_nonneg⟩ :=
            poly_quad_factor_of_no_real_root q hq0 hdeg0 hq hroot
          obtain ⟨u, v, huv⟩ := ih s.natDegree (lt_of_lt_of_le hs_deg hdeg) s le_rfl hs_nonneg
          refine ⟨(Polynomial.X - Polynomial.C a) * u - Polynomial.C b * v,
              (Polynomial.X - Polynomial.C a) * v + Polynomial.C b * u, ?_⟩
          rw [hqs, huv, map_pow]
          ring

theorem putnam_1999_a2 (p : Polynomial ℝ)
(hp : ∀ x, p.eval x ≥ 0)
: ∃ᵉ (k) (f : Fin k → Polynomial ℝ),
    k > 0 ∧
    ∀ x : ℝ, p.eval x = ∑ j : Fin k, ((f j).eval x) ^ 2 := by
  obtain ⟨u, v, hp_eq⟩ := poly_eq_sum_two_sq p.natDegree p le_rfl hp
  refine ⟨2, fun j => if j = 0 then u else v, by norm_num, fun x => ?_⟩
  rw [Fin.sum_univ_two]
  simp [hp_eq]
