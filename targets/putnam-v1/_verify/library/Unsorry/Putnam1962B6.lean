import Mathlib

open Real

private lemma exp_I_injOn_Ico : Set.InjOn (fun x : ℝ => Complex.exp (Complex.I * x)) (Set.Ico 0 (2 * π)) := by
  intro x hx y hy hxy
  rw [Complex.exp_eq_exp_iff_exists_int] at hxy
  obtain ⟨k, hk⟩ := hxy
  have hre : x = y + k * (2 * π) := by
    have hmul : Complex.I * (x : ℂ) = Complex.I * ((y + k * (2 * π) : ℝ) : ℂ) := by
      push_cast
      linear_combination hk
    have hceq : (x : ℂ) = ((y + k * (2 * π) : ℝ) : ℂ) := mul_left_cancel₀ Complex.I_ne_zero hmul
    exact_mod_cast hceq
  have hpi : 0 < 2 * π := by positivity
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [hx.1, hy.2]
    · have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith [hx.2, hy.1]
  rw [hk0] at hre
  simpa using hre

private lemma sum_multiset_count_le_card {α : Type*} [DecidableEq α]
    (s : Finset α) (m : Multiset α) : ∑ a ∈ s, m.count a ≤ m.card := by
  induction s using Finset.induction_on generalizing m with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsub : Multiset.replicate (m.count a) a ≤ m := Multiset.le_iff_count.mpr fun b => by
      by_cases hba : b = a
      · subst hba; simp
      · simp [Multiset.count_replicate, Ne.symm hba]
    obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hsub
    have hcard : m.card = m.count a + r.card := by
      conv_lhs => rw [hr]
      rw [Multiset.card_add, Multiset.card_replicate]
    rw [hcard]
    have hrcount : ∀ b ∈ s, m.count b = r.count b := by
      intro b hb
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      rw [hr, Multiset.count_add, Multiset.count_replicate, if_neg hba.symm, zero_add]
    rw [Finset.sum_congr rfl hrcount]
    exact Nat.add_le_add_left (ih r) _

private noncomputable def trigToPoly (m : ℕ) (c d : ℕ → ℝ) : Polynomial ℂ :=
  ∑ k ∈ Finset.Icc 0 m,
    (Polynomial.C ((d k : ℂ) - Complex.I * (c k : ℂ)) * Polynomial.X ^ (m + k) +
     Polynomial.C ((d k : ℂ) + Complex.I * (c k : ℂ)) * Polynomial.X ^ (m - k))

private lemma natDegree_sum_le_bound {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (N : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ N) : (∑ i ∈ s, f i).natDegree ≤ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma trigToPoly_natDegree_le (m : ℕ) (c d : ℕ → ℝ) :
    (trigToPoly m c d).natDegree ≤ 2 * m := by
  unfold trigToPoly
  refine natDegree_sum_le_bound _ _ _ fun k hk => ?_
  have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_; omega
  · refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) ?_; omega

private lemma trigToPoly_eval (m : ℕ) (c d : ℕ → ℝ) (x : ℝ) :
    (trigToPoly m c d).eval (Complex.exp (Complex.I * x)) =
      2 * Complex.exp (Complex.I * m * x) *
        ((∑ k ∈ Finset.Icc 0 m, (c k * Real.sin (k * x) + d k * Real.cos (k * x)) : ℝ) : ℂ) := by
  simp only [trigToPoly, Polynomial.eval_finset_sum, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : ((m + k : ℕ) : ℂ) * (Complex.I * x) = Complex.I * m * x + Complex.I * ((k : ℂ) * (x : ℂ)) := by
    push_cast; ring
  have h2 : ((m - k : ℕ) : ℂ) * (Complex.I * x) = Complex.I * m * x - Complex.I * ((k : ℂ) * (x : ℂ)) := by
    rw [Nat.cast_sub hkm]; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_sub]
  have h1' : (k : ℂ) * (x : ℂ) * Complex.I = Complex.I * ((k : ℂ) * (x : ℂ)) := by ring
  have h2' : -((k : ℂ) * (x : ℂ)) * Complex.I = -(Complex.I * ((k : ℂ) * (x : ℂ))) := by ring
  have hcos : Complex.cos ((k : ℂ) * (x : ℂ)) =
      (Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ))) + Complex.exp (-(Complex.I * ((k : ℂ) * (x : ℂ))))) / 2 := by
    rw [Complex.cos, h1', h2']
  have hsin : Complex.sin ((k : ℂ) * (x : ℂ)) =
      -(Complex.I * (Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ))) - Complex.exp (-(Complex.I * ((k : ℂ) * (x : ℂ)))))) / 2 := by
    rw [Complex.sin, h1', h2']
    ring
  have hexp_inv : (Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ))))⁻¹ = Complex.exp (-(Complex.I * ((k : ℂ) * (x : ℂ)))) :=
    (Complex.exp_neg _).symm
  rw [div_eq_mul_inv, hexp_inv]
  push_cast
  rw [hcos, hsin]
  ring

private lemma trigPoly_zero_of_roots (m : ℕ) (c d : ℕ → ℝ)
    (g : ℝ → ℝ) (hg : g = fun x => ∑ k ∈ Finset.Icc 0 m, (c k * Real.sin (k * x) + d k * Real.cos (k * x)))
    (S₁ S₂ : Finset ℝ) (hdisj : Disjoint S₁ S₂)
    (hS1_sub : (S₁ : Set ℝ) ⊆ Set.Ico 0 (2 * π))
    (hS2_sub : (S₂ : Set ℝ) ⊆ Set.Ico 0 (2 * π))
    (hS1 : ∀ x ∈ S₁, g x = 0)
    (hS2 : ∀ x ∈ S₂, g x = 0 ∧ deriv g x = 0)
    (hcard : 2 * m < S₁.card + 2 * S₂.card) :
    ∀ x : ℝ, g x = 0 := by
  let P := trigToPoly m c d
  have hP0 : P = 0 := by
    by_contra hPne
    let z : ℝ → ℂ := fun x => Complex.exp (Complex.I * x)
    have hz_inj : Set.InjOn z (S₁ ∪ S₂ : Set ℝ) :=
      exp_I_injOn_Ico.mono (Set.union_subset hS1_sub hS2_sub)
    have hdisj_img : Disjoint (S₁.image z) (S₂.image z) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hw1
      obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hw2
      have hx12 : x₁ = x₂ := hz_inj (Or.inl hx₁) (Or.inr hx₂) heq.symm
      exact Finset.disjoint_left.mp hdisj hx₁ (hx12 ▸ hx₂)
    have hcard1 : (S₁.image z).card = S₁.card :=
      Finset.card_image_of_injOn (hz_inj.mono Set.subset_union_left)
    have hcard2 : (S₂.image z).card = S₂.card :=
      Finset.card_image_of_injOn (hz_inj.mono Set.subset_union_right)
    have hroot1 : ∀ w ∈ S₁.image z, 1 ≤ P.roots.count w := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      rw [Polynomial.count_roots]
      have hev : P.eval (z x) = 0 := by
        have h := trigToPoly_eval m c d x
        have hgx : g x = 0 := hS1 x hx
        rw [hg] at hgx
        simp [P, z, h, hgx]
      exact (Polynomial.rootMultiplicity_pos hPne).mpr hev
    have hroot2 : ∀ w ∈ S₂.image z, 2 ≤ P.roots.count w := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      rw [Polynomial.count_roots]
      have hgx : g x = 0 := (hS2 x hx).1
      have hdgx : deriv g x = 0 := (hS2 x hx).2
      have hev : P.eval (z x) = 0 := by
        have h := trigToPoly_eval m c d x
        rw [hg] at hgx
        simp [P, z, h, hgx]
      have hderiv_ev : (Polynomial.derivative P).eval (z x) = 0 := by
        have hfun : (fun t : ℝ => P.eval (z t)) =
            fun t : ℝ => 2 * Complex.exp (Complex.I * m * t) * (g t : ℂ) := by
          funext t
          rw [hg]
          exact trigToPoly_eval m c d t
        have hdz : HasDerivAt z (Complex.I * z x) x := by
          have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I x := by
            simpa using Complex.ofRealCLM.hasDerivAt.const_mul Complex.I
          have h2 := (Complex.hasDerivAt_exp (Complex.I * x)).comp x h1
          convert h2 using 1; ring
        have hlhs : HasDerivAt (fun t : ℝ => P.eval (z t))
            ((Polynomial.derivative P).eval (z x) * (Complex.I * z x)) x :=
          (P.hasDerivAt (z x)).comp x hdz
        have hdg_real : HasDerivAt g (deriv g x) x := by
          have hdiff : Differentiable ℝ g := by
            rw [hg]
            refine Differentiable.fun_sum fun k _ => ?_
            exact ((differentiable_const _).mul (Real.differentiable_sin.comp
              ((differentiable_const _).mul differentiable_id))).add
              ((differentiable_const _).mul (Real.differentiable_cos.comp
              ((differentiable_const _).mul differentiable_id)))
          exact (hdiff x).hasDerivAt
        have hdg_c : HasDerivAt (fun t : ℝ => (g t : ℂ)) ((deriv g x : ℝ) : ℂ) x :=
          hdg_real.ofReal_comp
        have hexp_m : HasDerivAt (fun t : ℝ => 2 * Complex.exp (Complex.I * m * t))
            (2 * (Complex.exp (Complex.I * m * x) * (Complex.I * m))) x := by
          have h1 : HasDerivAt (fun t : ℝ => Complex.I * m * (t : ℂ)) (Complex.I * m) x := by
            simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * m)
          exact ((Complex.hasDerivAt_exp (Complex.I * m * x)).comp x h1).const_mul 2
        have hrhs : HasDerivAt (fun t : ℝ => 2 * Complex.exp (Complex.I * m * t) * (g t : ℂ)) 0 x := by
          have hprod := hexp_m.mul hdg_c
          convert hprod using 1
          rw [hgx, hdgx]
          simp
        rw [hfun] at hlhs
        have heq := hlhs.unique hrhs
        have hne : Complex.I * z x ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
        exact (mul_eq_zero.mp heq).resolve_right hne
      rw [Polynomial.le_rootMultiplicity_iff hPne]
      obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hev
      have hderiv_P : Polynomial.derivative P = Q + (Polynomial.X - Polynomial.C (z x)) * Polynomial.derivative Q := by
        rw [hPQ, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul]
      have hQ0 : Q.eval (z x) = 0 := by
        have h := congr_arg (Polynomial.eval (z x)) hderiv_P
        simp [hderiv_ev] at h
        exact h.symm
      obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
      refine ⟨R, ?_⟩
      rw [hPQ, hQR]
      ring
    have hsum_le : ∑ w ∈ S₁.image z ∪ S₂.image z, P.roots.count w ≤ 2 * m :=
      le_trans (sum_multiset_count_le_card _ P.roots)
        (le_trans (Polynomial.card_roots' P) (trigToPoly_natDegree_le m c d))
    have hsum_ge : S₁.card + 2 * S₂.card ≤ ∑ w ∈ S₁.image z ∪ S₂.image z, P.roots.count w := by
      rw [Finset.sum_union hdisj_img]
      have h1 : S₁.card ≤ ∑ w ∈ S₁.image z, P.roots.count w := by
        calc S₁.card = ∑ _w ∈ S₁.image z, 1 := by simp [hcard1]
          _ ≤ ∑ w ∈ S₁.image z, P.roots.count w := Finset.sum_le_sum hroot1
      have h2 : 2 * S₂.card ≤ ∑ w ∈ S₂.image z, P.roots.count w := by
        calc 2 * S₂.card = ∑ _w ∈ S₂.image z, 2 := by simp [hcard2, mul_comm]
          _ ≤ ∑ w ∈ S₂.image z, P.roots.count w := Finset.sum_le_sum hroot2
      omega
    omega
  intro x
  have hev := trigToPoly_eval m c d x
  rw [show trigToPoly m c d = P from rfl, hP0, Polynomial.eval_zero] at hev
  have hne : (2 : ℂ) * Complex.exp (Complex.I * m * x) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  have hc0 : ((∑ k ∈ Finset.Icc 0 m, (c k * Real.sin (k * x) + d k * Real.cos (k * x)) : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hev.symm).resolve_left hne
  rw [hg]
  exact_mod_cast hc0

private lemma exists_phase (A B : ℝ) :
    ∃ α : ℝ, B = Real.sqrt (A ^ 2 + B ^ 2) * Real.cos α ∧
             A = -Real.sqrt (A ^ 2 + B ^ 2) * Real.sin α := by
  set R := Real.sqrt (A ^ 2 + B ^ 2)
  by_cases hR : R = 0
  · refine ⟨0, ?_, ?_⟩
    · have hsq : A ^ 2 + B ^ 2 = 0 := by
        have := Real.sq_sqrt (by positivity : 0 ≤ A ^ 2 + B ^ 2)
        nlinarith [hR]
      have hB0 : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
      simp [hB0, hR]
    · have hsq : A ^ 2 + B ^ 2 = 0 := by
        have := Real.sq_sqrt (by positivity : 0 ≤ A ^ 2 + B ^ 2)
        nlinarith [hR]
      have hA0 : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
      simp [hA0, hR]
  · have hR_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR)
    let z : ℂ := ((B : ℂ) + Complex.I * ((-A : ℝ) : ℂ))
    have hz_norm : ‖z‖ = R := by
      have hsq : ‖z‖ ^ 2 = A ^ 2 + B ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [z]
        ring
      have hRsq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith [norm_nonneg z, hR_pos]
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz_norm; exact hR hz_norm.symm
    refine ⟨Complex.arg z, ?_, ?_⟩
    · rw [Complex.cos_arg hz_ne, hz_norm]
      have hre : z.re = B := by simp [z]
      rw [hre, mul_div_cancel₀ _ hR]
    · rw [Complex.sin_arg, hz_norm]
      have him : z.im = -A := by simp [z]
      rw [him, neg_mul, mul_div_cancel₀ _ hR, neg_neg]

private lemma putnam_1962_b6_case_lt {n : ℕ} (hn_pos : 0 < n) (a b : ℕ → ℝ) (xs : Set ℝ)
    (f : ℝ → ℝ) (R α : ℝ)
    (hxs : xs.ncard = 2 * n ∧ xs ⊆ Set.Ico 0 (2 * π))
    (hfxs : ∀ x ∈ xs, |f x| = 1)
    (hf_per : ∀ x : ℝ, f (x + 2 * π) = f x)
    (hf_diff : Differentiable ℝ f)
    (hderiv_eq : deriv f = fun x =>
      ∑ k ∈ Finset.Icc 0 n, ((-(k : ℝ) * b k) * Real.sin (k * x) + ((k : ℝ) * a k) * Real.cos (k * x)))
    (hderiv_nz : ¬∀ x : ℝ, deriv f x = 0)
    (hderiv_zero_of_abs_one : ∀ x : ℝ, |f x| = 1 → deriv f x = 0)
    (hR_nonneg : 0 ≤ R) (hR_lt : R < 1)
    (hf_sub_R : (fun x => f x - R * Real.cos (n * x + α)) =
      fun x => ∑ k ∈ Finset.Icc 0 (n - 1), (a k * Real.sin (k * x) + b k * Real.cos (k * x))) :
    False := by
  let wrap : ℝ → ℝ := fun r => if r < 2 * π then r else r - 2 * π
  have hxs_fin : xs.Finite := Set.finite_of_ncard_ne_zero (by omega)
  let xsF : Finset ℝ := hxs_fin.toFinset
  have hxsF_card : xsF.card = 2 * n := by
    rw [← Set.ncard_eq_toFinset_card xs hxs_fin]; exact hxs.1
  have hxsF_mem : ∀ x, x ∈ xsF ↔ x ∈ xs := fun x => hxs_fin.mem_toFinset
  have hderiv_no_other : ∀ t ∈ Set.Ico 0 (2 * π), deriv f t = 0 → t ∈ xsF := by
    intro t ht hdt
    by_contra hnot
    have hall0 : ∀ x, deriv f x = 0 :=
      trigPoly_zero_of_roots n (fun k => -(k : ℝ) * b k) (fun k => (k : ℝ) * a k)
        (deriv f) hderiv_eq (insert t xsF) ∅ (Finset.disjoint_empty_right _)
        (by
          intro u hu
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, hxsF_mem] at hu
          rcases hu with rfl | hu
          · exact ht
          · exact hxs.2 hu)
        (by simp)
        (by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hdt
          · exact hderiv_zero_of_abs_one u (hfxs u ((hxsF_mem u).mp hu)))
        (by simp)
        (by rw [Finset.card_insert_of_notMem hnot, hxsF_card]; simp)
    exact hderiv_nz hall0
  let emb : Fin (2 * n) ↪o ℝ := xsF.orderEmbOfFin hxsF_card
  let xseq : ℕ → ℝ := fun j =>
    if h : j < 2 * n then emb ⟨j, h⟩ else emb ⟨0, by omega⟩ + 2 * π
  have hxseq_mem : ∀ j (hj : j < 2 * n), xseq j ∈ xsF := fun j hj => by
    simp only [xseq, dif_pos hj]
    exact Finset.orderEmbOfFin_mem xsF hxsF_card ⟨j, hj⟩
  have hxseq_lt : ∀ j < 2 * n, xseq j < xseq (j + 1) := by
    intro j hj
    by_cases h1 : j + 1 < 2 * n
    · simp only [xseq, dif_pos hj, dif_pos h1]
      exact emb.strictMono (show (⟨j, hj⟩ : Fin (2 * n)) < ⟨j + 1, h1⟩ from Nat.lt_succ_self j)
    · simp only [xseq, dif_pos hj, dif_neg h1]
      have hm1 := hxs.2 ((hxsF_mem _).mp (Finset.orderEmbOfFin_mem xsF hxsF_card ⟨j, hj⟩))
      have hm0 := hxs.2 ((hxsF_mem _).mp (Finset.orderEmbOfFin_mem xsF hxsF_card ⟨0, by omega⟩))
      linarith [hm1.2, hm0.1]
  have hf_alt : ∀ j < 2 * n, f (xseq j) ≠ f (xseq (j + 1)) := by
    intro j hj heq
    have hlt : xseq j < xseq (j + 1) := hxseq_lt j hj
    obtain ⟨c, hc_mem, hdc⟩ := exists_deriv_eq_zero hlt hf_diff.continuous.continuousOn heq
    by_cases h1 : j + 1 < 2 * n
    · have hc_in : c ∈ Set.Ico 0 (2 * π) := by
        have hm1 := hxs.2 ((hxsF_mem _).mp (hxseq_mem j hj))
        have hm2 := hxs.2 ((hxsF_mem _).mp (hxseq_mem (j + 1) h1))
        exact ⟨le_trans hm1.1 (le_of_lt hc_mem.1), lt_trans hc_mem.2 hm2.2⟩
      have hc_xs : c ∈ xsF := hderiv_no_other c hc_in hdc
      obtain ⟨k, hk⟩ : ∃ k : Fin (2 * n), emb k = c := by
        have hmem : c ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact hc_xs
        exact hmem
      simp only [xseq, dif_pos hj, dif_pos h1] at hc_mem
      rw [← hk] at hc_mem
      have hlt1 : (⟨j, hj⟩ : Fin (2 * n)) < k := emb.lt_iff_lt.mp hc_mem.1
      have hlt2 : k < (⟨j + 1, h1⟩ : Fin (2 * n)) := emb.lt_iff_lt.mp hc_mem.2
      change j < k.val at hlt1
      change k.val < j + 1 at hlt2
      omega
    · simp only [xseq, dif_pos hj, dif_neg h1] at hc_mem
      have hderiv_per : deriv f (c - 2 * π) = 0 := by
        have hshift : (fun t => f (t + 2 * π)) = f := funext hf_per
        have hc' : (c - 2 * π) + 2 * π = c := sub_add_cancel c (2 * π)
        have hd0 : HasDerivAt f (deriv f c) ((c - 2 * π) + 2 * π) := by
          rw [hc']; exact (hf_diff c).hasDerivAt
        have hd1 : HasDerivAt (fun t => f (t + 2 * π)) (deriv f c) (c - 2 * π) := by
          simpa using hd0.comp (c - 2 * π) ((hasDerivAt_id (c - 2 * π)).add_const (2 * π))
        rw [hshift] at hd1
        rw [hd1.deriv, hdc]
      by_cases hc2pi : c < 2 * π
      · have hc_in : c ∈ Set.Ico 0 (2 * π) := by
          have hm1 := hxs.2 ((hxsF_mem _).mp (hxseq_mem j hj))
          simp only [xseq, dif_pos hj] at hm1
          exact ⟨le_trans hm1.1 (le_of_lt hc_mem.1), hc2pi⟩
        have hc_xs : c ∈ xsF := hderiv_no_other c hc_in hdc
        obtain ⟨k, hk⟩ : ∃ k : Fin (2 * n), emb k = c := by
          have hmem : c ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hc_xs
          exact hmem
        rw [← hk] at hc_mem
        have hlt1 : (⟨j, hj⟩ : Fin (2 * n)) < k := emb.lt_iff_lt.mp hc_mem.1
        change j < k.val at hlt1
        have := k.isLt
        omega
      · have hc_in : c - 2 * π ∈ Set.Ico 0 (2 * π) := by
          have hm0 := hxs.2 ((hxsF_mem _).mp (Finset.orderEmbOfFin_mem xsF hxsF_card ⟨0, by omega⟩))
          exact ⟨by linarith, by linarith [hc_mem.2, hm0.2]⟩
        have hc_xs : c - 2 * π ∈ xsF := hderiv_no_other (c - 2 * π) hc_in hderiv_per
        obtain ⟨k, hk⟩ : ∃ k : Fin (2 * n), emb k = c - 2 * π := by
          have hmem : c - 2 * π ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hc_xs
          exact hmem
        have hlt2 : emb k < emb ⟨0, by omega⟩ := by rw [hk]; linarith [hc_mem.2]
        have : k < ⟨0, by omega⟩ := emb.lt_iff_lt.mp hlt2
        change k.val < 0 at this
        omega
  let g : ℝ → ℝ := fun x => f x - R * Real.cos (n * x + α)
  have hg_cont : Continuous g :=
    hf_diff.continuous.sub (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const)))
  have hg_per : ∀ x, g (x + 2 * π) = g x := by
    intro x
    simp only [g, hf_per]
    have harg : (n : ℝ) * (x + 2 * π) + α = ((n : ℝ) * x + α) + (n : ℤ) * (2 * π) := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hg_root_exists : ∀ j : Fin (2 * n), ∃ r ∈ Set.Ioo (xseq j.val) (xseq (j.val + 1)), g r = 0 := by
    intro j
    have hfx1 : |f (xseq j.val)| = 1 := hfxs _ ((hxsF_mem _).mp (hxseq_mem j.val j.isLt))
    have hfx2 : |f (xseq (j.val + 1))| = 1 := by
      by_cases h1 : j.val + 1 < 2 * n
      · exact hfxs _ ((hxsF_mem _).mp (hxseq_mem (j.val + 1) h1))
      · simp only [xseq, dif_neg h1, hf_per]
        exact hfxs _ ((hxsF_mem _).mp (Finset.orderEmbOfFin_mem xsF hxsF_card ⟨0, by omega⟩))
    have hne := hf_alt j.val j.isLt
    have hlt := hxseq_lt j.val j.isLt
    have hcos_bd : ∀ t, |R * Real.cos (n * t + α)| ≤ R := fun t => by
      rw [abs_mul, abs_of_nonneg hR_nonneg]
      exact mul_le_of_le_one_right hR_nonneg (Real.abs_cos_le_one _)
    rcases eq_or_eq_neg_of_abs_eq hfx1 with hf1' | hf1'
    · have hf2' : f (xseq (j.val + 1)) = -1 := by
        rcases eq_or_eq_neg_of_abs_eq hfx2 with h | h
        · exact absurd (hf1'.trans h.symm) hne
        · exact h
      have hg1 : 0 < g (xseq j.val) := by
        have := (abs_le.mp (hcos_bd (xseq j.val))).2
        simp only [g, hf1']; linarith
      have hg2 : g (xseq (j.val + 1)) < 0 := by
        have := (abs_le.mp (hcos_bd (xseq (j.val + 1)))).1
        simp only [g, hf2']; linarith
      exact intermediate_value_Ioo' (le_of_lt hlt) hg_cont.continuousOn ⟨hg2, hg1⟩
    · have hf2' : f (xseq (j.val + 1)) = 1 := by
        rcases eq_or_eq_neg_of_abs_eq hfx2 with h | h
        · exact h
        · exact absurd (hf1'.trans h.symm) hne
      have hg1 : g (xseq j.val) < 0 := by
        have := (abs_le.mp (hcos_bd (xseq j.val))).1
        simp only [g, hf1']; linarith
      have hg2 : 0 < g (xseq (j.val + 1)) := by
        have := (abs_le.mp (hcos_bd (xseq (j.val + 1)))).2
        simp only [g, hf2']; linarith
      exact intermediate_value_Ioo (le_of_lt hlt) hg_cont.continuousOn ⟨hg1, hg2⟩
  choose r hr_mem hr_zero using hg_root_exists
  let rw_fn : Fin (2 * n) → ℝ := fun j => wrap (r j)
  have hrw_in : ∀ j : Fin (2 * n), rw_fn j ∈ Set.Ico 0 (2 * π) := by
    intro j
    have hm := hr_mem j
    by_cases hlt : r j < 2 * π
    · simp only [rw_fn, wrap, if_pos hlt]
      have hm0 := hxs.2 ((hxsF_mem _).mp (hxseq_mem j.val j.isLt))
      exact ⟨le_trans hm0.1 (le_of_lt hm.1), hlt⟩
    · simp only [rw_fn, wrap, if_neg hlt]
      have hj_last : ¬(j.val + 1 < 2 * n) := by
        intro h1
        have hm2 := hxs.2 ((hxsF_mem _).mp (hxseq_mem (j.val + 1) h1))
        exact hlt (lt_trans hm.2 hm2.2)
      simp only [xseq, dif_neg hj_last] at hm
      have hm0 := hxs.2 ((hxsF_mem _).mp (Finset.orderEmbOfFin_mem xsF hxsF_card ⟨0, by omega⟩))
      exact ⟨by linarith, by linarith [hm.2, hm0.2]⟩
  have hrw_zero : ∀ j : Fin (2 * n), g (rw_fn j) = 0 := by
    intro j
    by_cases hlt : r j < 2 * π
    · simp only [rw_fn, wrap, if_pos hlt, hr_zero j]
    · simp only [rw_fn, wrap, if_neg hlt]
      have := hg_per (r j - 2 * π)
      rw [sub_add_cancel] at this
      rw [← this, hr_zero j]
  have hrw_inj : Function.Injective rw_fn := by
    have haux : ∀ (j₁ j₂ : Fin (2 * n)), j₁.val < j₂.val → rw_fn j₁ = rw_fn j₂ → False := by
      intro j₁ j₂ hlt heq
      have h1_lt : j₁.val + 1 < 2 * n := by omega
      have hr1_lt : r j₁ < 2 * π := by
        have hm2 := hxs.2 ((hxsF_mem _).mp (hxseq_mem (j₁.val + 1) h1_lt))
        exact lt_trans (hr_mem j₁).2 hm2.2
      have hwr1 : rw_fn j₁ = r j₁ := by simp [rw_fn, wrap, if_pos hr1_lt]
      by_cases hr2_lt : r j₂ < 2 * π
      · have hwr2 : rw_fn j₂ = r j₂ := by simp [rw_fn, wrap, if_pos hr2_lt]
        rw [hwr1, hwr2] at heq
        have hle : xseq (j₁.val + 1) ≤ xseq j₂.val := by
          simp only [xseq, dif_pos h1_lt, dif_pos j₂.isLt]
          exact emb.monotone (show (⟨j₁.val + 1, h1_lt⟩ : Fin (2 * n)) ≤ j₂ from hlt)
        linarith [(hr_mem j₁).2, (hr_mem j₂).1]
      · have hwr2 : rw_fn j₂ = r j₂ - 2 * π := by simp [rw_fn, wrap, if_neg hr2_lt]
        have hj2_last : ¬(j₂.val + 1 < 2 * n) := by
          intro h2
          have hm2 := hxs.2 ((hxsF_mem _).mp (hxseq_mem (j₂.val + 1) h2))
          exact hr2_lt (lt_trans (hr_mem j₂).2 hm2.2)
        have hr2_ub : r j₂ - 2 * π < emb ⟨0, by omega⟩ := by
          have := (hr_mem j₂).2
          simp only [xseq, dif_neg hj2_last] at this
          linarith
        have h0_le : emb ⟨0, by omega⟩ ≤ xseq j₁.val := by
          simp only [xseq, dif_pos j₁.isLt]
          exact emb.monotone (Nat.zero_le _)
        rw [hwr1, hwr2] at heq
        linarith [(hr_mem j₁).1]
    intro j₁ j₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact haux j₁ j₂ hlt heq
    · exact haux j₂ j₁ hlt heq.symm
  have hg0 : ∀ x, g x = 0 :=
    trigPoly_zero_of_roots (n - 1) a b g hf_sub_R
      (Finset.univ.image rw_fn) ∅ (Finset.disjoint_empty_right _)
      (by intro u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu); exact hrw_in j)
      (by simp)
      (by intro u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact hrw_zero j)
      (by simp)
      (by rw [Finset.card_image_of_injective _ hrw_inj, Finset.card_fin]; simp; omega)
  have h0 := hg0 (xseq 0)
  have hfx0 : |f (xseq 0)| = 1 := hfxs _ ((hxsF_mem _).mp (hxseq_mem 0 (by omega)))
  have hfx0' : f (xseq 0) = R * Real.cos (n * xseq 0 + α) := by simp only [g] at h0; linarith
  have hle : |f (xseq 0)| ≤ R := by
    rw [hfx0', abs_mul, abs_of_nonneg hR_nonneg]
    exact mul_le_of_le_one_right hR_nonneg (Real.abs_cos_le_one _)
  linarith

private lemma putnam_1962_b6_case_eq {n : ℕ} (hn_pos : 0 < n) (a b : ℕ → ℝ) (f : ℝ → ℝ)
    (α θ : ℝ) (k₀ : ℤ) (y : ℕ → ℝ)
    (hy_def : y = fun j : ℕ => (θ + (j : ℝ) * π) / (n : ℝ))
    (hy_in : ∀ j < 2 * n, y j ∈ Set.Ico 0 (2 * π))
    (hy_strict : ∀ j, y j < y (j + 1))
    (hy_2n : y (2 * n) = y 0 + 2 * π)
    (hcos_y : ∀ j : ℕ, Real.cos ((n : ℝ) * y j + α) = (-1 : ℝ) ^ (j - k₀ : ℤ))
    (hsin_y : ∀ j : ℕ, Real.sin ((n : ℝ) * y j + α) = 0)
    (hf_per : ∀ x : ℝ, f (x + 2 * π) = f x)
    (hf_bound : ∀ x : ℝ, |f x| ≤ 1)
    (hf_diff : Differentiable ℝ f)
    (hderiv_zero_of_abs_one : ∀ x : ℝ, |f x| = 1 → deriv f x = 0)
    (hf_sub_1 : (fun x => f x - Real.cos (n * x + α)) =
      fun x => ∑ k ∈ Finset.Icc 0 (n - 1), (a k * Real.sin (k * x) + b k * Real.cos (k * x))) :
    f = fun x : ℝ => Real.cos (n * x + α) := by
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let wrap : ℝ → ℝ := fun r => if r < 2 * π then r else r - 2 * π
  let g : ℝ → ℝ := fun x => f x - Real.cos (n * x + α)
  have hg_cont : Continuous g :=
    hf_diff.continuous.sub (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))
  have hg_per : ∀ x, g (x + 2 * π) = g x := by
    intro x
    simp only [g, hf_per]
    have harg : (n : ℝ) * (x + 2 * π) + α = ((n : ℝ) * x + α) + (n : ℤ) * (2 * π) := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hg_sign : ∀ j : ℕ, (Real.cos ((n : ℝ) * y j + α) = 1 → g (y j) ≤ 0) ∧
                          (Real.cos ((n : ℝ) * y j + α) = -1 → 0 ≤ g (y j)) := by
    intro j
    constructor
    · intro hc; simp only [g, hc]; linarith [(abs_le.mp (hf_bound (y j))).2]
    · intro hc; simp only [g, hc]; linarith [(abs_le.mp (hf_bound (y j))).1]
  have hg_deriv_at_y : ∀ j : ℕ, g (y j) = 0 → deriv g (y j) = 0 := by
    intro j hgy
    have hcos_abs : |Real.cos ((n : ℝ) * y j + α)| = 1 := by
      rw [hcos_y j]; simp
    have hfy_abs : |f (y j)| = 1 := by
      have : f (y j) = Real.cos ((n : ℝ) * y j + α) := by simp only [g] at hgy; linarith
      rw [this, hcos_abs]
    have hdf : deriv f (y j) = 0 := hderiv_zero_of_abs_one (y j) hfy_abs
    have hdcos : HasDerivAt (fun t => Real.cos ((n : ℝ) * t + α))
        (-Real.sin ((n : ℝ) * y j + α) * (n : ℝ)) (y j) := by
      have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) * t + α) (n : ℝ) (y j) := by
        simpa using ((hasDerivAt_id (y j)).const_mul (n : ℝ)).add_const α
      exact (Real.hasDerivAt_cos _).comp (y j) h1
    have hdg : HasDerivAt g (deriv f (y j) - (-Real.sin ((n : ℝ) * y j + α) * (n : ℝ))) (y j) :=
      (hf_diff (y j)).hasDerivAt.sub hdcos
    rw [hdg.deriv, hdf, hsin_y j]
    ring
  classical
  let J₂ : Finset (Fin (2 * n)) := Finset.univ.filter (fun j => g (y j.val) = 0)
  let J₁ : Finset (Fin (2 * n)) := Finset.univ.filter (fun j => g (y j.val) ≠ 0 ∧ g (y (j.val + 1)) ≠ 0)
  have hroot_J1 : ∀ j : Fin (2 * n), j ∈ J₁ → ∃ r ∈ Set.Ioo (y j.val) (y (j.val + 1)), g r = 0 := by
    intro j hj
    have hne1 : g (y j.val) ≠ 0 := (Finset.mem_filter.mp hj).2.1
    have hne2 : g (y (j.val + 1)) ≠ 0 := (Finset.mem_filter.mp hj).2.2
    have hcos1 := hcos_y j.val
    have hcos2 : Real.cos ((n : ℝ) * y (j.val + 1) + α) = -Real.cos ((n : ℝ) * y j.val + α) := by
      rw [hcos_y (j.val + 1), hcos_y j.val]
      have heq : ((j.val + 1 : ℕ) : ℤ) - k₀ = ((j.val : ℤ) - k₀) + 1 := by omega
      rw [heq, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      ring
    have hpm : Real.cos ((n : ℝ) * y j.val + α) = 1 ∨ Real.cos ((n : ℝ) * y j.val + α) = -1 := by
      rw [hcos1]
      have hsq : ((-1 : ℝ) ^ ((j.val : ℤ) - k₀)) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
        norm_num
      exact sq_eq_one_iff.mp hsq
    have hlt := hy_strict j.val
    rcases hpm with hc1 | hc1
    · have hc2 : Real.cos ((n : ℝ) * y (j.val + 1) + α) = -1 := by rw [hcos2, hc1]
      have hg1 : g (y j.val) < 0 := lt_of_le_of_ne ((hg_sign j.val).1 hc1) hne1
      have hg2 : 0 < g (y (j.val + 1)) := lt_of_le_of_ne ((hg_sign (j.val + 1)).2 hc2) hne2.symm
      exact intermediate_value_Ioo (le_of_lt hlt) hg_cont.continuousOn ⟨hg1, hg2⟩
    · have hc2 : Real.cos ((n : ℝ) * y (j.val + 1) + α) = 1 := by rw [hcos2, hc1]; norm_num
      have hg1 : 0 < g (y j.val) := lt_of_le_of_ne ((hg_sign j.val).2 hc1) hne1.symm
      have hg2 : g (y (j.val + 1)) < 0 := lt_of_le_of_ne ((hg_sign (j.val + 1)).1 hc2) hne2
      exact intermediate_value_Ioo' (le_of_lt hlt) hg_cont.continuousOn ⟨hg2, hg1⟩
  let r_choice : Fin (2 * n) → ℝ := fun j =>
    if hj : j ∈ J₁ then Classical.choose (hroot_J1 j hj) else 0
  have hr_spec : ∀ j (hj : j ∈ J₁), r_choice j ∈ Set.Ioo (y j.val) (y (j.val + 1)) ∧ g (r_choice j) = 0 := by
    intro j hj
    simp only [r_choice, dif_pos hj]
    exact Classical.choose_spec (hroot_J1 j hj)
  let rw_fn : Fin (2 * n) → ℝ := fun j => wrap (r_choice j)
  let S₁ : Finset ℝ := J₁.image rw_fn
  let S₂ : Finset ℝ := J₂.image (fun j => y j.val)
  have hy_inj : Function.Injective (fun j : Fin (2 * n) => y j.val) := by
    intro j₁ j₂ heq
    rw [hy_def] at heq
    dsimp only at heq
    have h1 : θ + (j₁.val : ℝ) * π = θ + (j₂.val : ℝ) * π := (div_left_inj' (ne_of_gt hn_rpos)).mp heq
    have h2 : (j₁.val : ℝ) = j₂.val := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    exact Fin.ext (by exact_mod_cast h2)
  have hy_mono : ∀ i j : ℕ, i ≤ j → y i ≤ y j := by
    intro i j hij
    rw [hy_def]
    dsimp only
    rw [div_le_div_iff_of_pos_right hn_rpos]
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    nlinarith [Real.pi_pos]
  have hS2_card : S₂.card = J₂.card := Finset.card_image_of_injective _ hy_inj
  have hrw_in : ∀ j ∈ J₁, rw_fn j ∈ Set.Ico 0 (2 * π) := by
    intro j hj
    have hm := (hr_spec j hj).1
    by_cases hlt : r_choice j < 2 * π
    · simp only [rw_fn, wrap, if_pos hlt]
      exact ⟨le_trans (hy_in j.val j.isLt).1 (le_of_lt hm.1), hlt⟩
    · simp only [rw_fn, wrap, if_neg hlt]
      have hj_last : j.val + 1 = 2 * n := by
        by_contra hne
        have h1 : j.val + 1 < 2 * n := by omega
        exact hlt (lt_trans hm.2 (hy_in (j.val + 1) h1).2)
      have h2 : r_choice j < y 0 + 2 * π := by rw [← hy_2n, ← hj_last]; exact hm.2
      exact ⟨by linarith, by linarith [(hy_in 0 (by omega)).2]⟩
  have hrw_inj : Set.InjOn rw_fn (J₁ : Set (Fin (2 * n))) := by
    have haux : ∀ (j₁ j₂ : Fin (2 * n)), j₁ ∈ J₁ → j₂ ∈ J₁ → j₁.val < j₂.val → rw_fn j₁ = rw_fn j₂ → False := by
      intro j₁ j₂ hj₁ hj₂ hlt heq
      have h1_lt : j₁.val + 1 < 2 * n := by omega
      have hr1_lt : r_choice j₁ < 2 * π := lt_trans (hr_spec j₁ hj₁).1.2 (hy_in (j₁.val + 1) h1_lt).2
      have hwr1 : rw_fn j₁ = r_choice j₁ := by simp [rw_fn, wrap, if_pos hr1_lt]
      by_cases hr2_lt : r_choice j₂ < 2 * π
      · have hwr2 : rw_fn j₂ = r_choice j₂ := by simp [rw_fn, wrap, if_pos hr2_lt]
        rw [hwr1, hwr2] at heq
        have hle : y (j₁.val + 1) ≤ y j₂.val := hy_mono _ _ hlt
        linarith [(hr_spec j₁ hj₁).1.2, (hr_spec j₂ hj₂).1.1]
      · have hwr2 : rw_fn j₂ = r_choice j₂ - 2 * π := by simp [rw_fn, wrap, if_neg hr2_lt]
        have hj2_last : j₂.val + 1 = 2 * n := by
          by_contra hne2
          have h2 : j₂.val + 1 < 2 * n := by omega
          exact hr2_lt (lt_trans (hr_spec j₂ hj₂).1.2 (hy_in (j₂.val + 1) h2).2)
        have hr2_ub : r_choice j₂ - 2 * π < y 0 := by
          have := (hr_spec j₂ hj₂).1.2
          rw [hj2_last, hy_2n] at this; linarith
        have h0_le : y 0 ≤ y j₁.val := hy_mono 0 j₁.val (Nat.zero_le _)
        rw [hwr1, hwr2] at heq
        linarith [(hr_spec j₁ hj₁).1.1]
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact haux j₁ j₂ hj₁ hj₂ hlt heq
    · exact haux j₂ j₁ hj₂ hj₁ hlt heq.symm
  have hS1_card : S₁.card = J₁.card := Finset.card_image_of_injOn hrw_inj
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hw2
    have hm := (hr_spec j₁ hj₁).1
    by_cases hlt : r_choice j₁ < 2 * π
    · simp only [rw_fn, wrap, if_pos hlt] at heq
      rw [← heq] at hm
      have hlt1 : (j₁.val : ℝ) < (j₂.val : ℝ) := by
        have := hm.1; rw [hy_def] at this; dsimp only at this
        rw [div_lt_div_iff_of_pos_right hn_rpos] at this
        nlinarith [Real.pi_pos]
      have hlt2 : (j₂.val : ℝ) < ((j₁.val + 1 : ℕ) : ℝ) := by
        have := hm.2; rw [hy_def] at this; dsimp only at this
        rw [div_lt_div_iff_of_pos_right hn_rpos] at this
        nlinarith [Real.pi_pos]
      have h1 : j₁.val < j₂.val := by exact_mod_cast hlt1
      have h2 : j₂.val < j₁.val + 1 := by exact_mod_cast hlt2
      omega
    · simp only [rw_fn, wrap, if_neg hlt] at heq
      have hj1_last : j₁.val + 1 = 2 * n := by
        by_contra hne1
        have h1 : j₁.val + 1 < 2 * n := by omega
        exact hlt (lt_trans hm.2 (hy_in (j₁.val + 1) h1).2)
      have hub : y j₂.val < y 0 := by
        have := hm.2; rw [hj1_last, hy_2n] at this; linarith
      have hge : y 0 ≤ y j₂.val := hy_mono 0 j₂.val (Nat.zero_le _)
      linarith
  have hcount : 2 * n ≤ J₁.card + 2 * J₂.card := by
    let shift : Fin (2 * n) ≃ Fin (2 * n) :=
      { toFun := fun j => ⟨(j.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
        invFun := fun j => ⟨(j.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
        left_inv := fun j => Fin.ext (by
          dsimp only
          by_cases h : j.val + 1 < 2 * n
          · rw [Nat.mod_eq_of_lt h]
            have : j.val + 1 + 2 * n - 1 = j.val + 2 * n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          · have hj : j.val = 2 * n - 1 := by omega
            rw [hj]
            have : 2 * n - 1 + 1 = 2 * n := by omega
            rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)])
        right_inv := fun j => Fin.ext (by
          dsimp only
          by_cases h : j.val = 0
          · rw [h, zero_add]
            have hm : (2 * n - 1) % (2 * n) = 2 * n - 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm]
            have h1 : 2 * n - 1 + 1 = 2 * n := by omega
            rw [h1, Nat.mod_self]
          · have hlt : j.val + 2 * n - 1 = (j.val - 1) + 2 * n := by omega
            rw [hlt, Nat.add_mod_right]
            have hm : (j.val - 1) % (2 * n) = j.val - 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm]
            have h1 : j.val - 1 + 1 = j.val := by omega
            rw [h1, Nat.mod_eq_of_lt j.isLt]) }
    have hshift_g : ∀ j : Fin (2 * n), g (y (shift j).val) = g (y (j.val + 1)) := by
      intro j
      by_cases h : j.val + 1 < 2 * n
      · simp only [shift, Equiv.coe_fn_mk, Nat.mod_eq_of_lt h]
      · have hj : j.val + 1 = 2 * n := by omega
        simp only [shift, Equiv.coe_fn_mk, hj, Nat.mod_self, hy_2n, hg_per]
    let J₂' : Finset (Fin (2 * n)) := Finset.univ.filter (fun j => g (y (j.val + 1)) = 0)
    have hJ2'_card : J₂'.card = J₂.card := by
      refine Finset.card_bij (fun j _ => shift j) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, by rw [hshift_g j]; exact hj.2⟩
      · intro j₁ _ j₂ _ heq; exact shift.injective heq
      · intro k hk
        refine ⟨shift.symm k, ?_, shift.apply_symm_apply k⟩
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hshift_g (shift.symm k), shift.apply_symm_apply]
        exact hk.2
    have hcov : (Finset.univ : Finset (Fin (2 * n))) ⊆ J₁ ∪ J₂ ∪ J₂' := by
      intro j _
      simp only [Finset.mem_union, J₁, J₂, J₂', Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : g (y j.val) = 0
      · exact Or.inl (Or.inr h1)
      · by_cases h2 : g (y (j.val + 1)) = 0
        · exact Or.inr h2
        · exact Or.inl (Or.inl ⟨h1, h2⟩)
    have hle := Finset.card_le_card hcov
    rw [Finset.card_fin] at hle
    have hu1 := Finset.card_union_le (J₁ ∪ J₂) J₂'
    have hu2 := Finset.card_union_le J₁ J₂
    omega
  have hg0 : ∀ x, g x = 0 :=
    trigPoly_zero_of_roots (n - 1) a b g hf_sub_1 S₁ S₂ hdisj
      (by intro u hu; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu); exact hrw_in j hj)
      (by intro u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu); exact hy_in j.val j.isLt)
      (by
        intro u hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
        by_cases hlt : r_choice j < 2 * π
        · simp only [rw_fn, wrap, if_pos hlt]; exact (hr_spec j hj).2
        · simp only [rw_fn, wrap, if_neg hlt]
          have := hg_per (r_choice j - 2 * π); rw [sub_add_cancel] at this
          rw [← this]; exact (hr_spec j hj).2)
      (by
        intro u hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
        have h0 : g (y j.val) = 0 := (Finset.mem_filter.mp hj).2
        exact ⟨h0, hg_deriv_at_y j.val h0⟩)
      (by rw [hS1_card, hS2_card]; omega)
  funext x
  have h0 := hg0 x
  simp only [g] at h0
  linarith

private lemma putnam_1962_b6_case_gt {n : ℕ} (hn_pos : 0 < n) (a b : ℕ → ℝ) (f : ℝ → ℝ)
    (R α θ : ℝ) (k₀ : ℤ) (y : ℕ → ℝ)
    (hy_def : y = fun j : ℕ => (θ + (j : ℝ) * π) / (n : ℝ))
    (hy_in : ∀ j < 2 * n, y j ∈ Set.Ico 0 (2 * π))
    (hy_strict : ∀ j, y j < y (j + 1))
    (hy_2n : y (2 * n) = y 0 + 2 * π)
    (hcos_y : ∀ j : ℕ, Real.cos ((n : ℝ) * y j + α) = (-1 : ℝ) ^ (j - k₀ : ℤ))
    (hf_per : ∀ x : ℝ, f (x + 2 * π) = f x)
    (hf_bound : ∀ x : ℝ, |f x| ≤ 1)
    (hf_diff : Differentiable ℝ f)
    (hR_gt : 1 < R)
    (hf_sub_R : (fun x => f x - R * Real.cos (n * x + α)) =
      fun x => ∑ k ∈ Finset.Icc 0 (n - 1), (a k * Real.sin (k * x) + b k * Real.cos (k * x))) :
    False := by
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hR_pos : 0 < R := by linarith
  let wrap : ℝ → ℝ := fun r => if r < 2 * π then r else r - 2 * π
  have hy_mono : ∀ i j : ℕ, i ≤ j → y i ≤ y j := by
    intro i j hij
    rw [hy_def]; dsimp only
    rw [div_le_div_iff_of_pos_right hn_rpos]
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    nlinarith [Real.pi_pos]
  let h : ℝ → ℝ := fun x => f x / R - Real.cos (n * x + α)
  have hh_eq : h = fun x => ∑ k ∈ Finset.Icc 0 (n - 1), ((a k / R) * Real.sin (k * x) + (b k / R) * Real.cos (k * x)) := by
    funext x
    have hsub := congr_fun hf_sub_R x
    have hdiv : h x = (f x - R * Real.cos (n * x + α)) / R := by
      simp only [h]; field_simp [ne_of_gt hR_pos]
    rw [hdiv, hsub, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hh_cont : Continuous h :=
    (hf_diff.continuous.div_const R).sub (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))
  have hh_per : ∀ x, h (x + 2 * π) = h x := by
    intro x
    simp only [h, hf_per]
    have harg : (n : ℝ) * (x + 2 * π) + α = ((n : ℝ) * x + α) + (n : ℤ) * (2 * π) := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hh_root : ∀ j : Fin (2 * n), ∃ r ∈ Set.Ioo (y j.val) (y (j.val + 1)), h r = 0 := by
    intro j
    have hcos1 := hcos_y j.val
    have hcos2 : Real.cos ((n : ℝ) * y (j.val + 1) + α) = -Real.cos ((n : ℝ) * y j.val + α) := by
      rw [hcos_y (j.val + 1), hcos_y j.val]
      have heq : ((j.val + 1 : ℕ) : ℤ) - k₀ = ((j.val : ℤ) - k₀) + 1 := by omega
      rw [heq, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
    have hpm : Real.cos ((n : ℝ) * y j.val + α) = 1 ∨ Real.cos ((n : ℝ) * y j.val + α) = -1 := by
      rw [hcos1]
      have hsq : ((-1 : ℝ) ^ ((j.val : ℤ) - k₀)) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
        norm_num
      exact sq_eq_one_iff.mp hsq
    have hlt := hy_strict j.val
    have hbd : ∀ t, |f t / R| < 1 := fun t => by
      rw [abs_div, abs_of_pos hR_pos, div_lt_one hR_pos]
      exact lt_of_le_of_lt (hf_bound t) hR_gt
    rcases hpm with hc1 | hc1
    · have hc2 : Real.cos ((n : ℝ) * y (j.val + 1) + α) = -1 := by rw [hcos2, hc1]
      have hh1 : h (y j.val) < 0 := by
        simp only [h, hc1]; linarith [(abs_lt.mp (hbd (y j.val))).2]
      have hh2 : 0 < h (y (j.val + 1)) := by
        simp only [h, hc2]; linarith [(abs_lt.mp (hbd (y (j.val + 1)))).1]
      exact intermediate_value_Ioo (le_of_lt hlt) hh_cont.continuousOn ⟨hh1, hh2⟩
    · have hc2 : Real.cos ((n : ℝ) * y (j.val + 1) + α) = 1 := by rw [hcos2, hc1]; norm_num
      have hh1 : 0 < h (y j.val) := by
        simp only [h, hc1]; linarith [(abs_lt.mp (hbd (y j.val))).1]
      have hh2 : h (y (j.val + 1)) < 0 := by
        simp only [h, hc2]; linarith [(abs_lt.mp (hbd (y (j.val + 1)))).2]
      exact intermediate_value_Ioo' (le_of_lt hlt) hh_cont.continuousOn ⟨hh2, hh1⟩
  choose r hr_mem hr_zero using hh_root
  let rw_fn : Fin (2 * n) → ℝ := fun j => wrap (r j)
  have hrw_in : ∀ j : Fin (2 * n), rw_fn j ∈ Set.Ico 0 (2 * π) := by
    intro j
    have hm := hr_mem j
    by_cases hlt : r j < 2 * π
    · simp only [rw_fn, wrap, if_pos hlt]
      exact ⟨le_trans (hy_in j.val j.isLt).1 (le_of_lt hm.1), hlt⟩
    · simp only [rw_fn, wrap, if_neg hlt]
      have hj_last : j.val + 1 = 2 * n := by
        by_contra hne
        have h1 : j.val + 1 < 2 * n := by omega
        exact hlt (lt_trans hm.2 (hy_in (j.val + 1) h1).2)
      have h2 : r j < y 0 + 2 * π := by rw [← hy_2n, ← hj_last]; exact hm.2
      exact ⟨by linarith, by linarith [(hy_in 0 (by omega)).2]⟩
  have hrw_inj : Function.Injective rw_fn := by
    have haux : ∀ (j₁ j₂ : Fin (2 * n)), j₁.val < j₂.val → rw_fn j₁ = rw_fn j₂ → False := by
      intro j₁ j₂ hlt heq
      have h1_lt : j₁.val + 1 < 2 * n := by omega
      have hr1_lt : r j₁ < 2 * π := lt_trans (hr_mem j₁).2 (hy_in (j₁.val + 1) h1_lt).2
      have hwr1 : rw_fn j₁ = r j₁ := by simp [rw_fn, wrap, if_pos hr1_lt]
      by_cases hr2_lt : r j₂ < 2 * π
      · have hwr2 : rw_fn j₂ = r j₂ := by simp [rw_fn, wrap, if_pos hr2_lt]
        rw [hwr1, hwr2] at heq
        have hle : y (j₁.val + 1) ≤ y j₂.val := hy_mono _ _ hlt
        linarith [(hr_mem j₁).2, (hr_mem j₂).1]
      · have hwr2 : rw_fn j₂ = r j₂ - 2 * π := by simp [rw_fn, wrap, if_neg hr2_lt]
        have hj2_last : j₂.val + 1 = 2 * n := by
          by_contra hne2
          have h2 : j₂.val + 1 < 2 * n := by omega
          exact hr2_lt (lt_trans (hr_mem j₂).2 (hy_in (j₂.val + 1) h2).2)
        have hr2_ub : r j₂ - 2 * π < y 0 := by
          have := (hr_mem j₂).2; rw [hj2_last, hy_2n] at this; linarith
        have h0_le : y 0 ≤ y j₁.val := hy_mono 0 j₁.val (Nat.zero_le _)
        rw [hwr1, hwr2] at heq
        linarith [(hr_mem j₁).1]
    intro j₁ j₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact haux j₁ j₂ hlt heq
    · exact haux j₂ j₁ hlt heq.symm
  have hh0 : ∀ x, h x = 0 :=
    trigPoly_zero_of_roots (n - 1) (fun k => a k / R) (fun k => b k / R) h hh_eq
      (Finset.univ.image rw_fn) ∅ (Finset.disjoint_empty_right _)
      (by intro u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu); exact hrw_in j)
      (by simp)
      (by
        intro u hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        by_cases hlt : r j < 2 * π
        · simp only [rw_fn, wrap, if_pos hlt, hr_zero j]
        · simp only [rw_fn, wrap, if_neg hlt]
          have := hh_per (r j - 2 * π); rw [sub_add_cancel] at this
          rw [← this, hr_zero j])
      (by simp)
      (by rw [Finset.card_image_of_injective _ hrw_inj, Finset.card_fin]; simp; omega)
  have h0 := hh0 (y 0)
  simp only [h] at h0
  have hfy : |f (y 0)| = R := by
    have h1 : f (y 0) = R * Real.cos ((n : ℝ) * y 0 + α) := by
      have := sub_eq_zero.mp h0
      exact (div_eq_iff (ne_of_gt hR_pos)).mp this |>.trans (mul_comm _ _)
    rw [h1, abs_mul, abs_of_pos hR_pos, hcos_y 0]
    simp
  linarith [hf_bound (y 0)]

theorem putnam_1962_b6 (n : ℕ)
(a b : ℕ → ℝ)
(xs : Set ℝ)
(f : ℝ → ℝ)
(hf : f = fun x : ℝ => ∑ k ∈ Finset.Icc 0 n, ((a k) * Real.sin (k * x) + (b k) * Real.cos (k * x)))
(hf1 : ∀ x ∈ Set.Icc 0 (2 * π), |f x| ≤ 1)
(hxs : xs.ncard = 2 * n ∧ xs ⊆ Set.Ico 0 (2 * π))
(hfxs : ∀ x ∈ xs, |f x| = 1)
: (¬∃ c : ℝ, f = fun _ : ℝ => c) → ∃ a : ℝ, f = fun x : ℝ => Real.cos (n * x + a) := by
  intro hnotconst
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    apply hnotconst
    refine ⟨b 0, ?_⟩
    rw [hf]
    funext x
    simp
  have hf_per : ∀ x : ℝ, f (x + 2 * π) = f x := by
    intro x
    rw [hf]
    apply Finset.sum_congr rfl
    intro k _
    have h1 : (k : ℝ) * (x + 2 * π) = (k : ℝ) * x + (k : ℤ) * (2 * π) := by push_cast; ring
    rw [h1, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  have hf_per_int : ∀ (x : ℝ) (m : ℤ), f (x + m * (2 * π)) = f x := by
    intro x m
    rw [hf]
    apply Finset.sum_congr rfl
    intro k _
    let z : ℤ := (k : ℤ) * m
    have h1 : (k : ℝ) * (x + m * (2 * π)) = (k : ℝ) * x + (z : ℝ) * (2 * π) := by
      simp only [z]; push_cast; ring
    rw [h1, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  have hf_bound : ∀ x : ℝ, |f x| ≤ 1 := by
    intro x
    have h2pi : 0 < 2 * π := by positivity
    set q : ℤ := ⌊x / (2 * π)⌋
    set y : ℝ := x - q * (2 * π)
    have hy : y ∈ Set.Icc 0 (2 * π) := by
      have h1 : (q : ℝ) ≤ x / (2 * π) := Int.floor_le _
      have h2 : x / (2 * π) < (q : ℝ) + 1 := Int.lt_floor_add_one _
      have h1' : (q : ℝ) * (2 * π) ≤ x := (le_div_iff₀ h2pi).mp h1
      have h2' : x < ((q : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2pi).mp h2
      exact ⟨by linarith, by linarith⟩
    have hfx : f x = f y := by
      have : x = y + q * (2 * π) := by simp only [y]; ring
      rw [this, hf_per_int]
    rw [hfx]
    exact hf1 y hy
  have hf_deriv : ∀ x : ℝ, HasDerivAt f
      (∑ k ∈ Finset.Icc 0 n, ((-(k : ℝ) * b k) * Real.sin (k * x) + ((k : ℝ) * a k) * Real.cos (k * x))) x := by
    intro x
    rw [hf]
    have hsum : HasDerivAt
        (fun t => ∑ k ∈ Finset.Icc 0 n, (a k * Real.sin (k * t) + b k * Real.cos (k * t)))
        (∑ k ∈ Finset.Icc 0 n, (a k * (Real.cos (k * x) * k) + b k * (-Real.sin (k * x) * k))) x := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have hk : HasDerivAt (fun t : ℝ => (k : ℝ) * t) k x := by
        simpa using (hasDerivAt_id x).const_mul (k : ℝ)
      exact (((Real.hasDerivAt_sin ((k : ℝ) * x)).comp x hk).const_mul (a k)).add
        (((Real.hasDerivAt_cos ((k : ℝ) * x)).comp x hk).const_mul (b k))
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hf_diff : Differentiable ℝ f := fun x => (hf_deriv x).differentiableAt
  have hderiv_eq : deriv f = fun x =>
      ∑ k ∈ Finset.Icc 0 n, ((-(k : ℝ) * b k) * Real.sin (k * x) + ((k : ℝ) * a k) * Real.cos (k * x)) := by
    funext x; exact (hf_deriv x).deriv
  have hderiv_nz : ¬∀ x : ℝ, deriv f x = 0 := by
    intro hall
    apply hnotconst
    refine ⟨f 0, ?_⟩
    funext x
    exact is_const_of_deriv_eq_zero hf_diff hall x 0
  have hderiv_zero_of_abs_one : ∀ x : ℝ, |f x| = 1 → deriv f x = 0 := by
    intro x hx
    rcases eq_or_eq_neg_of_abs_eq hx with h1 | hm1
    · have hmax : IsLocalMax f x :=
        Filter.Eventually.of_forall fun y => by
          have := (abs_le.mp (hf_bound y)).2; linarith
      exact hmax.deriv_eq_zero
    · have hmin : IsLocalMin f x :=
        Filter.Eventually.of_forall fun y => by
          have := (abs_le.mp (hf_bound y)).1; linarith
      exact hmin.deriv_eq_zero
  -- Phase representation of the degree-n term
  set R : ℝ := Real.sqrt (a n ^ 2 + b n ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨α, hbn_eq, han_eq⟩ := exists_phase (a n) (b n)
  have hbn_eq' : b n = R * Real.cos α := hbn_eq
  have han_eq' : a n = -R * Real.sin α := han_eq
  have hdeg_n_cancel : ∀ x : ℝ, a n * Real.sin (n * x) + b n * Real.cos (n * x) = R * Real.cos (n * x + α) := by
    intro x
    rw [Real.cos_add, hbn_eq', han_eq']
    ring
  -- Express f x - R * cos(n * x + α) as a trig poly of degree ≤ n - 1
  have hf_sub_R : (fun x => f x - R * Real.cos (n * x + α)) =
      fun x => ∑ k ∈ Finset.Icc 0 (n - 1), (a k * Real.sin (k * x) + b k * Real.cos (k * x)) := by
    funext x
    rw [hf]
    dsimp only
    have hsplit : Finset.Icc 0 n = insert n (Finset.Icc 0 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n ∉ Finset.Icc 0 (n - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ← hdeg_n_cancel x]
    ring
  -- Choose equally spaced extrema of cos(n * x + α) in [0, 2π)
  set k₀ : ℤ := ⌊(-α) / π⌋
  set θ : ℝ := (-α) - k₀ * π
  have hθ_nonneg : 0 ≤ θ := by
    have h1 : (k₀ : ℝ) ≤ (-α) / π := Int.floor_le _
    have h1' : (k₀ : ℝ) * π ≤ -α := (le_div_iff₀ Real.pi_pos).mp h1
    linarith
  have hθ_lt : θ < π := by
    have h2 : (-α) / π < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have h2' : -α < ((k₀ : ℝ) + 1) * π := (div_lt_iff₀ Real.pi_pos).mp h2
    linarith
  let y : ℕ → ℝ := fun j => (θ + (j : ℝ) * π) / (n : ℝ)
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hy_in : ∀ j < 2 * n, y j ∈ Set.Ico 0 (2 * π) := by
    intro j hj
    have hj_le : (j : ℝ) ≤ 2 * (n : ℝ) - 1 := by
      have : j + 1 ≤ 2 * n := hj
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    constructor
    · apply div_nonneg (by positivity) (le_of_lt hn_rpos)
    · rw [div_lt_iff₀ hn_rpos]
      nlinarith [Real.pi_pos, hθ_lt]
  have hy_strict : ∀ j, y j < y (j + 1) := by
    intro j
    simp only [y, Nat.cast_add, Nat.cast_one]
    rw [div_lt_div_iff_of_pos_right hn_rpos]
    linarith [Real.pi_pos]
  have hy_2n : y (2 * n) = y 0 + 2 * π := by
    simp only [y, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero]
    field_simp [ne_of_gt hn_rpos]
  have hcos_y : ∀ j : ℕ, Real.cos ((n : ℝ) * y j + α) = (-1 : ℝ) ^ (j - k₀ : ℤ) := by
    intro j
    have harg : (n : ℝ) * y j + α = ((j : ℤ) - k₀ : ℤ) * π := by
      simp only [y, θ]
      field_simp [ne_of_gt hn_rpos]
      push_cast
      ring
    rw [harg, Real.cos_int_mul_pi]
  have hsin_y : ∀ j : ℕ, Real.sin ((n : ℝ) * y j + α) = 0 := by
    intro j
    have harg : (n : ℝ) * y j + α = ((j : ℤ) - k₀ : ℤ) * π := by
      simp only [y, θ]
      field_simp [ne_of_gt hn_rpos]
      push_cast
      ring
    rw [harg, Real.sin_int_mul_pi]
  rcases lt_trichotomy R 1 with hR_lt | hR_eq | hR_gt
  · exact False.elim (putnam_1962_b6_case_lt hn_pos a b xs f R α hxs hfxs hf_per hf_diff
      hderiv_eq hderiv_nz hderiv_zero_of_abs_one hR_nonneg hR_lt hf_sub_R)
  · refine ⟨α, putnam_1962_b6_case_eq hn_pos a b f α θ k₀ y rfl hy_in hy_strict hy_2n
      hcos_y hsin_y hf_per hf_bound hf_diff hderiv_zero_of_abs_one (by simpa [hR_eq] using hf_sub_R)⟩
  · exact False.elim (putnam_1962_b6_case_gt hn_pos a b f R α θ k₀ y rfl hy_in hy_strict hy_2n
      hcos_y hf_per hf_bound hf_diff hR_gt hf_sub_R)
