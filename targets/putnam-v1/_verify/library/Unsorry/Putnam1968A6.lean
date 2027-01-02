import Mathlib

open Finset Polynomial
abbrev putnam_1968_a6_solution : Set ℂ[X] := {X - 1, -(X - 1), X + 1, -(X + 1), X^2 + X - 1, -(X^2 + X - 1), X^2 - X - 1, -(X^2 - X - 1), X^3 + X^2 - X - 1, -(X^3 + X^2 - X - 1), X^3 - X^2 - X + 1, -(X^3 - X^2 - X + 1)}

private noncomputable def realProd (L : List ℝ) : ℂ[X] :=
  (L.map (fun r : ℝ => X - C (r : ℂ))).prod

private lemma realProd_nil : realProd [] = 1 := rfl

private lemma realProd_cons (a : ℝ) (L : List ℝ) :
    realProd (a :: L) = (X - C (a : ℂ)) * realProd L := rfl

private lemma realProd_monic (L : List ℝ) : (realProd L).Monic := by
  induction L with
  | nil => exact monic_one
  | cons a L ih => exact (monic_X_sub_C _).mul ih

private lemma realProd_natDegree (L : List ℝ) : (realProd L).natDegree = L.length := by
  induction L with
  | nil => simp [realProd]
  | cons a L ih =>
    rw [realProd_cons, (monic_X_sub_C _).natDegree_mul (realProd_monic L),
        natDegree_X_sub_C, ih, List.length_cons]
    omega

private lemma realProd_coeff_zero (L : List ℝ) :
    (realProd L).coeff 0 = (-1 : ℂ) ^ L.length * ((L.prod : ℝ) : ℂ) := by
  induction L with
  | nil => simp [realProd]
  | cons a L ih =>
    rw [realProd_cons, coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_X, eval_C,
        ← coeff_zero_eq_eval_zero, ih, List.length_cons, List.prod_cons]
    push_cast
    ring

private lemma realProd_coeff_top_sub_one : ∀ (L : List ℝ), L.length ≥ 1 →
    (realProd L).coeff (L.length - 1) = -((L.sum : ℝ) : ℂ)
  | [], h => by simp at h
  | [a], _ => by simp [realProd]
  | a :: b :: L, _ => by
    have ih := realProd_coeff_top_sub_one (b :: L) (by simp)
    have hdeg : (realProd (b :: L)).natDegree = (b :: L).length := realProd_natDegree _
    have htop : (realProd (b :: L)).coeff (b :: L).length = 1 := by
      rw [← hdeg]
      exact (realProd_monic _).leadingCoeff
    rw [realProd_cons, sub_mul, coeff_sub, coeff_C_mul]
    have hlen : (a :: b :: L).length - 1 = (b :: L).length := by simp
    have hlen' : (b :: L).length = ((b :: L).length - 1) + 1 := by simp
    rw [hlen, htop]
    rw [hlen', coeff_X_mul]
    rw [ih]
    simp only [List.sum_cons]
    push_cast
    ring

private lemma realProd_coeff_sum_sq : ∀ (L : List ℝ), L.length ≥ 2 →
    ((realProd L).coeff (L.length - 1)) ^ 2 - 2 * (realProd L).coeff (L.length - 2) =
      (((L.map (fun x => x ^ 2)).sum : ℝ) : ℂ)
  | [], h => by simp at h
  | [_], h => by simp at h
  | [a, b], _ => by
    have h1 : realProd [a, b] = X ^ 2 - C ((a + b : ℝ) : ℂ) * X + C ((a * b : ℝ) : ℂ) := by
      simp only [realProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]
      ring
    rw [h1]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    push_cast
    ring
  | a :: b :: c :: L, _ => by
    have ih := realProd_coeff_sum_sq (b :: c :: L) (by simp)
    have h1 := realProd_coeff_top_sub_one (b :: c :: L) (by simp)
    have h1' := realProd_coeff_top_sub_one (a :: b :: c :: L) (by simp)
    have h2 : (realProd (a :: b :: c :: L)).coeff ((a :: b :: c :: L).length - 2) =
        (realProd (b :: c :: L)).coeff ((b :: c :: L).length - 2) -
        (a : ℂ) * (realProd (b :: c :: L)).coeff ((b :: c :: L).length - 1) := by
      rw [realProd_cons, sub_mul, coeff_sub, coeff_C_mul]
      have hlen1 : (a :: b :: c :: L).length - 2 = (b :: c :: L).length - 2 + 1 := by simp
      have hlen2 : (a :: b :: c :: L).length - 2 = (b :: c :: L).length - 1 := by simp
      conv_lhs => arg 1; rw [hlen1]
      conv_lhs => arg 2; rw [hlen2]
      rw [coeff_X_mul]
    rw [h1', h2, h1]
    have hsq : ((realProd (b :: c :: L)).coeff ((b :: c :: L).length - 1)) ^ 2 =
        (((b :: c :: L).sum : ℝ) : ℂ) ^ 2 := by
      rw [h1]; ring
    have hc2 : 2 * (realProd (b :: c :: L)).coeff ((b :: c :: L).length - 2) =
        (((b :: c :: L).sum : ℝ) : ℂ) ^ 2 - (((b :: c :: L).map (fun x => x ^ 2)).sum : ℝ) := by
      linear_combination -ih + hsq
    simp only [List.sum_cons, List.map_cons] at hc2 ⊢
    push_cast at hc2 ⊢
    linear_combination -hc2

private lemma list_am_gm_le_three (L : List ℝ)
    (hsum : (L.map (fun x => x ^ 2)).sum = 3)
    (hprod : (L.map (fun x => x ^ 2)).prod = 1) :
    L.length ≤ 3 := by
  by_contra hgt
  push_neg at hgt
  have hn_pos : (0 : ℝ) < (L.length : ℝ) := by positivity
  have hstep : ∀ M : List ℝ, (∀ x ∈ M, 0 ≤ x) →
      ((L.length : ℝ) / 3) ^ M.length * M.prod ≤
      Real.exp (((L.length : ℝ) / 3) * M.sum - M.length) := by
    intro M
    induction M with
    | nil => simp
    | cons y M ih =>
      intro hM
      have hy : 0 ≤ y := hM y List.mem_cons_self
      have hM' : ∀ x ∈ M, 0 ≤ x := fun x hx => hM x (List.mem_cons_of_mem y hx)
      have h1 : (L.length : ℝ) / 3 * y ≤ Real.exp ((L.length : ℝ) / 3 * y - 1) := by
        linarith [Real.add_one_le_exp ((L.length : ℝ) / 3 * y - 1)]
      have h2 := ih hM'
      have hprod_nn : 0 ≤ ((L.length : ℝ) / 3) ^ M.length * M.prod := by
        apply mul_nonneg (by positivity)
        exact List.prod_nonneg hM'
      have hmul := mul_le_mul h1 h2 hprod_nn (Real.exp_nonneg _)
      rw [← Real.exp_add] at hmul
      simp only [List.length_cons, List.prod_cons, List.sum_cons]
      push_cast
      convert hmul using 1 <;> ring
  have hbound := hstep (L.map (fun x => x ^ 2)) (by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    exact sq_nonneg x)
  rw [List.length_map, hsum, hprod, mul_one] at hbound
  have hexp0 : ((L.length : ℝ) / 3 * 3 - (L.length : ℝ)) = 0 := by ring
  rw [hexp0, Real.exp_zero] at hbound
  have hbase : (1 : ℝ) < (L.length : ℝ) / 3 := by
    have : (3 : ℝ) < (L.length : ℝ) := by exact_mod_cast hgt
    linarith
  have hpow : (1 : ℝ) < ((L.length : ℝ) / 3) ^ L.length := one_lt_pow₀ hbase (by omega)
  linarith

private lemma good_neg_iff (P : ℂ[X]) :
    (P.natDegree ≥ 1 ∧ (∀ k ∈ Set.Icc 0 P.natDegree, P.coeff k = 1 ∨ P.coeff k = -1) ∧
      ∀ z : ℂ, P.eval z = 0 → ∃ r : ℝ, (r : ℂ) = z) ↔
    ((-P).natDegree ≥ 1 ∧ (∀ k ∈ Set.Icc 0 (-P).natDegree, (-P).coeff k = 1 ∨ (-P).coeff k = -1) ∧
      ∀ z : ℂ, (-P).eval z = 0 → ∃ r : ℝ, (r : ℂ) = z) := by
  simp only [natDegree_neg, coeff_neg, eval_neg, neg_eq_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun k hk => ?_, h3⟩
    rcases h2 k hk with h | h <;> simp [h]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun k hk => ?_, h3⟩
    rcases h2 k hk with h | h
    · right; linear_combination -h
    · left; linear_combination -h

private lemma sol_neg_mem {P : ℂ[X]} (h : P ∈ putnam_1968_a6_solution) :
    -P ∈ putnam_1968_a6_solution := by
  simp only [putnam_1968_a6_solution, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right; left; rfl
  · left; exact neg_neg _
  · right; right; right; left; rfl
  · right; right; left; exact neg_neg _
  · right; right; right; right; right; left; rfl
  · right; right; right; right; left; exact neg_neg _
  · right; right; right; right; right; right; right; left; rfl
  · right; right; right; right; right; right; left; exact neg_neg _
  · right; right; right; right; right; right; right; right; right; left; rfl
  · right; right; right; right; right; right; right; right; left; exact neg_neg _
  · right; right; right; right; right; right; right; right; right; right; right; rfl
  · right; right; right; right; right; right; right; right; right; right; left; exact neg_neg _

private lemma quad_roots_real (s : ℝ) (z : ℂ) (hz : z ^ 2 + (s : ℂ) * z - 1 = 0) :
    ∃ r : ℝ, (r : ℂ) = z := by
  have hsq : (z + (s / 2 : ℝ)) ^ 2 = (((Real.sqrt (s ^ 2 / 4 + 1) : ℝ) : ℂ)) ^ 2 := by
    have hnn : 0 ≤ s ^ 2 / 4 + 1 := by positivity
    rw [← Complex.ofReal_pow, Real.sq_sqrt hnn]
    push_cast
    linear_combination hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · refine ⟨Real.sqrt (s ^ 2 / 4 + 1) - s / 2, ?_⟩
    push_cast at h ⊢
    linear_combination -h
  · refine ⟨-Real.sqrt (s ^ 2 / 4 + 1) - s / 2, ?_⟩
    push_cast at h ⊢
    linear_combination -h

private lemma coeff_eq_poly_deg1 (P : ℂ[X]) (hdeg : P.natDegree = 1) (hM : P.Monic) :
    P = X + C (P.coeff 0) := by
  ext k
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk1 : k = 1
    · subst hk1
      have h1 : P.coeff 1 = 1 := by rw [← hdeg]; exact hM.leadingCoeff
      simp [h1]
    · have hgt : P.natDegree < k := by omega
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      simp [coeff_X, coeff_C, hk0, Ne.symm hk1]

private lemma coeff_eq_poly_deg2 (P : ℂ[X]) (hdeg : P.natDegree = 2) (hM : P.Monic) :
    P = X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext k
  match k with
  | 0 => simp
  | 1 => simp
  | 2 =>
    have h2 : P.coeff 2 = 1 := by rw [← hdeg]; exact hM.leadingCoeff
    simp [h2]
  | k + 3 =>
    have hgt : P.natDegree < k + 3 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt]
    simp [coeff_X_pow]

private lemma coeff_eq_poly_deg3 (P : ℂ[X]) (hdeg : P.natDegree = 3) (hM : P.Monic) :
    P = X ^ 3 + C (P.coeff 2) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
  ext k
  match k with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 =>
    have h3 : P.coeff 3 = 1 := by rw [← hdeg]; exact hM.leadingCoeff
    simp [h3]
  | k + 4 =>
    have hgt : P.natDegree < k + 4 := by omega
    rw [coeff_eq_zero_of_natDegree_lt hgt]
    simp [coeff_X_pow]

private lemma good_monic_deg_le_three (Q : ℂ[X]) (L : List ℝ) (hLlen : L.length = Q.natDegree)
    (hQeq : Q = realProd L)
    (hcoeff : ∀ k ∈ Set.Icc 0 Q.natDegree, Q.coeff k = 1 ∨ Q.coeff k = -1) :
    Q.natDegree ≤ 3 := by
  by_cases h2 : Q.natDegree ≥ 2
  · have hL2 : L.length ≥ 2 := by omega
    have hsum_sq_c := realProd_coeff_sum_sq L hL2
    rw [← hQeq, hLlen] at hsum_sq_c
    have hc1 := hcoeff (Q.natDegree - 1) ⟨Nat.zero_le _, by omega⟩
    have hc2 := hcoeff (Q.natDegree - 2) ⟨Nat.zero_le _, by omega⟩
    have hc1_sq : Q.coeff (Q.natDegree - 1) ^ 2 = 1 := by
      rcases hc1 with h | h <;> rw [h] <;> norm_num
    have hc2_neg : Q.coeff (Q.natDegree - 2) = -1 := by
      rcases hc2 with h | h
      · exfalso
        rw [hc1_sq, h] at hsum_sq_c
        have hnn : 0 ≤ (L.map (fun x => x ^ 2)).sum :=
          List.sum_nonneg (by intro y hy; rcases List.mem_map.mp hy with ⟨x, _, rfl⟩; positivity)
        have hval : ((L.map (fun x => x ^ 2)).sum : ℝ) = -1 := by
          have hval_c : (((L.map (fun x => x ^ 2)).sum : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by
            push_cast; linear_combination -hsum_sq_c
          exact_mod_cast hval_c
        linarith
      · exact h
    rw [hc1_sq, hc2_neg] at hsum_sq_c
    have hsum3 : (L.map (fun x => x ^ 2)).sum = 3 := by
      have hval_c : (((L.map (fun x => x ^ 2)).sum : ℝ) : ℂ) = ((3 : ℝ) : ℂ) := by
        push_cast; linear_combination -hsum_sq_c
      exact_mod_cast hval_c
    have hc0 := hcoeff 0 ⟨le_refl _, Nat.zero_le _⟩
    have hc0_eq := realProd_coeff_zero L
    rw [← hQeq, hLlen] at hc0_eq
    have hprod_sq_c : ((L.prod : ℝ) : ℂ) ^ 2 = 1 := by
      have h1 : Q.coeff 0 ^ 2 = 1 := by rcases hc0 with h | h <;> rw [h] <;> norm_num
      have hneg : ((-1 : ℂ) ^ Q.natDegree) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hc0_eq, mul_pow, hneg, one_mul] at h1
      exact h1
    have hprod_sq : L.prod ^ 2 = 1 := by exact_mod_cast hprod_sq_c
    have hmap_prod : (L.map (fun x => x ^ 2)).prod = 1 := by
      have aux : ∀ M : List ℝ, (M.map (fun x => x ^ 2)).prod = M.prod ^ 2 := by
        intro M; induction M with
        | nil => simp
        | cons x M ih => simp [ih, mul_pow]
      rw [aux, hprod_sq]
    rw [← hLlen]
    exact list_am_gm_le_three L hsum3 hmap_prod
  · omega

private lemma good_monic_deg1 (Q : ℂ[X]) (hM : Q.Monic) (hd1 : Q.natDegree = 1)
    (hcoeff : ∀ k ∈ Set.Icc 0 Q.natDegree, Q.coeff k = 1 ∨ Q.coeff k = -1) :
    Q ∈ putnam_1968_a6_solution := by
  have hQ1 := coeff_eq_poly_deg1 Q hd1 hM
  rcases hcoeff 0 ⟨le_refl _, Nat.zero_le _⟩ with hc0 | hc0
  · rw [hQ1, hc0, C_1]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · rw [hQ1, hc0, map_neg, C_1, ← sub_eq_add_neg]
    exact Set.mem_insert _ _

private lemma good_monic_deg2 (Q : ℂ[X]) (L : List ℝ) (hM : Q.Monic) (hd2 : Q.natDegree = 2)
    (hLlen : L.length = Q.natDegree) (hQeq : Q = realProd L)
    (hcoeff : ∀ k ∈ Set.Icc 0 Q.natDegree, Q.coeff k = 1 ∨ Q.coeff k = -1) :
    Q ∈ putnam_1968_a6_solution := by
  have hQ2 := coeff_eq_poly_deg2 Q hd2 hM
  have hsum_sq_c := realProd_coeff_sum_sq L (by omega)
  rw [← hQeq, hLlen, hd2] at hsum_sq_c
  have hc1 := hcoeff 1 ⟨Nat.zero_le _, by omega⟩
  have hc0 := hcoeff 0 ⟨le_refl _, Nat.zero_le _⟩
  have hc1_sq : Q.coeff 1 ^ 2 = 1 := by rcases hc1 with h | h <;> rw [h] <;> norm_num
  have hc0_neg : Q.coeff 0 = -1 := by
    rcases hc0 with h | h
    · exfalso
      rw [hc1_sq, h] at hsum_sq_c
      have hnn : 0 ≤ (L.map (fun x => x ^ 2)).sum :=
        List.sum_nonneg (by intro y hy; rcases List.mem_map.mp hy with ⟨x, _, rfl⟩; positivity)
      have hval : ((L.map (fun x => x ^ 2)).sum : ℝ) = -1 := by
        have hval_c : (((L.map (fun x => x ^ 2)).sum : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) := by
          push_cast; linear_combination -hsum_sq_c
        exact_mod_cast hval_c
      linarith
    · exact h
  rcases hc1 with hc1 | hc1
  · have hQeq' : Q = X ^ 2 + X - 1 := by
      rw [hQ2, hc1, hc0_neg, C_1, map_neg, C_1]; ring
    rw [hQeq']
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  · have hQeq' : Q = X ^ 2 - X - 1 := by
      rw [hQ2, hc1, hc0_neg, map_neg, C_1]; ring
    rw [hQeq']
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert _ _))))))

private lemma good_monic_deg3 (Q : ℂ[X]) (L : List ℝ) (hM : Q.Monic) (hd3 : Q.natDegree = 3)
    (hLlen : L.length = Q.natDegree) (hQeq : Q = realProd L)
    (hcoeff : ∀ k ∈ Set.Icc 0 Q.natDegree, Q.coeff k = 1 ∨ Q.coeff k = -1) :
    Q ∈ putnam_1968_a6_solution := by
  have hQ3 := coeff_eq_poly_deg3 Q hd3 hM
  have hL3 : L.length = 3 := by omega
  rcases List.length_eq_three.mp hL3 with ⟨r1, r2, r3, hL⟩
  have hQ3' : Q = (X - C (r1 : ℂ)) * (X - C (r2 : ℂ)) * (X - C (r3 : ℂ)) := by
    rw [hQeq, hL, realProd]
    simp [mul_assoc]
  have hexp : Q = X ^ 3 - C ((r1 + r2 + r3 : ℝ) : ℂ) * X ^ 2 +
      C ((r1 * r2 + r2 * r3 + r3 * r1 : ℝ) : ℂ) * X - C ((r1 * r2 * r3 : ℝ) : ℂ) := by
    rw [hQ3']; simp only [Complex.ofReal_add, Complex.ofReal_mul, map_add, map_mul]; ring
  have hcoeff2 : Q.coeff 2 = -((r1 + r2 + r3 : ℝ) : ℂ) := by
    rw [hexp]; simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hcoeff1 : Q.coeff 1 = ((r1 * r2 + r2 * r3 + r3 * r1 : ℝ) : ℂ) := by
    rw [hexp]; simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hcoeff0 : Q.coeff 0 = -((r1 * r2 * r3 : ℝ) : ℂ) := by
    rw [hexp]; simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hc2 := hcoeff 2 ⟨Nat.zero_le _, by omega⟩
  have hc1 := hcoeff 1 ⟨Nat.zero_le _, by omega⟩
  have hc0 := hcoeff 0 ⟨le_refl _, Nat.zero_le _⟩
  have hr_c2 : -(r1 + r2 + r3) = 1 ∨ -(r1 + r2 + r3) = -1 := by
    rcases hc2 with h | h
    · left
      have hc : ((-(r1 + r2 + r3) : ℝ) : ℂ) = (1 : ℝ) := by
        rw [Complex.ofReal_neg, ← hcoeff2, h, Complex.ofReal_one]
      exact_mod_cast hc
    · right
      have hc : ((-(r1 + r2 + r3) : ℝ) : ℂ) = (-1 : ℝ) := by
        rw [Complex.ofReal_neg, ← hcoeff2, h, Complex.ofReal_neg, Complex.ofReal_one]
      exact_mod_cast hc
  have hr_c1 : r1 * r2 + r2 * r3 + r3 * r1 = 1 ∨ r1 * r2 + r2 * r3 + r3 * r1 = -1 := by
    rcases hc1 with h | h
    · left
      have hc : ((r1 * r2 + r2 * r3 + r3 * r1 : ℝ) : ℂ) = (1 : ℝ) := by
        rw [← hcoeff1, h, Complex.ofReal_one]
      exact_mod_cast hc
    · right
      have hc : ((r1 * r2 + r2 * r3 + r3 * r1 : ℝ) : ℂ) = (-1 : ℝ) := by
        rw [← hcoeff1, h, Complex.ofReal_neg, Complex.ofReal_one]
      exact_mod_cast hc
  have hr_c0 : -(r1 * r2 * r3) = 1 ∨ -(r1 * r2 * r3) = -1 := by
    rcases hc0 with h | h
    · left
      have hc : ((-(r1 * r2 * r3) : ℝ) : ℂ) = (1 : ℝ) := by
        rw [Complex.ofReal_neg, ← hcoeff0, h, Complex.ofReal_one]
      exact_mod_cast hc
    · right
      have hc : ((-(r1 * r2 * r3) : ℝ) : ℂ) = (-1 : ℝ) := by
        rw [Complex.ofReal_neg, ← hcoeff0, h, Complex.ofReal_neg, Complex.ofReal_one]
      exact_mod_cast hc
  have hsq1 : (r1 + r2 + r3) ^ 2 - 2 * (r1 * r2 + r2 * r3 + r3 * r1) = r1 ^ 2 + r2 ^ 2 + r3 ^ 2 := by ring
  have hsq2 : (r1 * r2 + r2 * r3 + r3 * r1) ^ 2 - 2 * (r1 * r2 * r3) * (r1 + r2 + r3) =
      (r1 * r2) ^ 2 + (r2 * r3) ^ 2 + (r3 * r1) ^ 2 := by ring
  have hr_c1_neg : r1 * r2 + r2 * r3 + r3 * r1 = -1 := by
    rcases hr_c1 with h1 | h1
    · exfalso
      rcases hr_c2 with h2 | h2 <;>
        nlinarith only [hsq1, h1, h2, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
    · exact h1
  have hc1_val : Q.coeff 1 = -1 := by
    rw [hcoeff1, hr_c1_neg, Complex.ofReal_neg, Complex.ofReal_one]
  rcases hr_c2 with h2 | h2 <;> rcases hr_c0 with h0 | h0
  · exfalso
    nlinarith only [hsq2, hr_c1_neg, h2, h0,
      sq_nonneg (r1 * r2), sq_nonneg (r2 * r3), sq_nonneg (r3 * r1)]
  · have h2c : Q.coeff 2 = 1 := by rw [hcoeff2, ← Complex.ofReal_neg, h2, Complex.ofReal_one]
    have h0c : Q.coeff 0 = -1 := by rw [hcoeff0, ← Complex.ofReal_neg, h0, Complex.ofReal_neg, Complex.ofReal_one]
    have hQeq' : Q = X ^ 3 + X ^ 2 - X - 1 := by
      rw [hQ3, h2c, hc1_val, h0c, C_1, map_neg, C_1]; ring
    rw [hQeq']
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))))
  · have h2c : Q.coeff 2 = -1 := by rw [hcoeff2, ← Complex.ofReal_neg, h2, Complex.ofReal_neg, Complex.ofReal_one]
    have h0c : Q.coeff 0 = 1 := by rw [hcoeff0, ← Complex.ofReal_neg, h0, Complex.ofReal_one]
    have hQeq' : Q = X ^ 3 - X ^ 2 - X + 1 := by
      rw [hQ3, h2c, hc1_val, h0c, C_1, map_neg, C_1]; ring
    rw [hQeq']
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))))))
  · exfalso
    nlinarith only [hsq2, hr_c1_neg, h2, h0,
      sq_nonneg (r1 * r2), sq_nonneg (r2 * r3), sq_nonneg (r3 * r1)]

private lemma sol6_good (Q : ℂ[X])
    (hQ : Q ∈ ({X - 1, X + 1, X^2 + X - 1, X^2 - X - 1, X^3 + X^2 - X - 1, X^3 - X^2 - X + 1} : Set ℂ[X])) :
    Q.natDegree ≥ 1 ∧ (∀ k ∈ Set.Icc 0 Q.natDegree, Q.coeff k = 1 ∨ Q.coeff k = -1) ∧
      ∀ z : ℂ, Q.eval z = 0 → ∃ r : ℝ, (r : ℂ) = z := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl
  · have hd : (X - 1 : ℂ[X]).natDegree = 1 := by compute_degree!
    refine ⟨by omega, fun k hk => ?_, fun z hz => ?_⟩
    · rw [hd] at hk; rcases Set.mem_Icc.mp hk with ⟨_, hkle⟩
      interval_cases k <;> simp [coeff_X, coeff_one]
    · refine ⟨1, ?_⟩; simp only [eval_sub, eval_X, eval_one, sub_eq_zero] at hz; simp [hz]
  · have hd : (X + 1 : ℂ[X]).natDegree = 1 := by compute_degree!
    refine ⟨by omega, fun k hk => ?_, fun z hz => ?_⟩
    · rw [hd] at hk; rcases Set.mem_Icc.mp hk with ⟨_, hkle⟩
      interval_cases k <;> simp [coeff_X, coeff_one]
    · refine ⟨-1, ?_⟩; simp only [eval_add, eval_X, eval_one] at hz; push_cast; linear_combination -hz
  · have hd : (X ^ 2 + X - 1 : ℂ[X]).natDegree = 2 := by compute_degree!
    refine ⟨by omega, fun k hk => ?_, fun z hz => ?_⟩
    · rw [hd] at hk; rcases Set.mem_Icc.mp hk with ⟨_, hkle⟩
      interval_cases k <;> simp [coeff_X_pow, coeff_X, coeff_one]
    · simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one] at hz
      exact quad_roots_real 1 z (by push_cast; linear_combination hz)
  · have hd : (X ^ 2 - X - 1 : ℂ[X]).natDegree = 2 := by compute_degree!
    refine ⟨by omega, fun k hk => ?_, fun z hz => ?_⟩
    · rw [hd] at hk; rcases Set.mem_Icc.mp hk with ⟨_, hkle⟩
      interval_cases k <;> simp [coeff_X_pow, coeff_X, coeff_one]
    · simp only [eval_sub, eval_pow, eval_X, eval_one] at hz
      exact quad_roots_real (-1) z (by push_cast; linear_combination hz)
  · have hd : (X ^ 3 + X ^ 2 - X - 1 : ℂ[X]).natDegree = 3 := by compute_degree!
    refine ⟨by omega, fun k hk => ?_, fun z hz => ?_⟩
    · rw [hd] at hk; rcases Set.mem_Icc.mp hk with ⟨_, hkle⟩
      interval_cases k <;> simp [coeff_X_pow, coeff_X, coeff_one]
    · simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one] at hz
      have hfac : (z - 1) * (z + 1) ^ 2 = 0 := by linear_combination hz
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact ⟨1, by push_cast; linear_combination -h1⟩
      · have h2' : z + 1 = 0 := eq_zero_of_pow_eq_zero h2
        exact ⟨-1, by push_cast; linear_combination -h2'⟩
  · have hd : (X ^ 3 - X ^ 2 - X + 1 : ℂ[X]).natDegree = 3 := by compute_degree!
    refine ⟨by omega, fun k hk => ?_, fun z hz => ?_⟩
    · rw [hd] at hk; rcases Set.mem_Icc.mp hk with ⟨_, hkle⟩
      interval_cases k <;> simp [coeff_X_pow, coeff_X, coeff_one]
    · simp only [eval_sub, eval_add, eval_pow, eval_X, eval_one] at hz
      have hfac : (z + 1) * (z - 1) ^ 2 = 0 := by linear_combination hz
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact ⟨-1, by push_cast; linear_combination -h1⟩
      · have h2' : z - 1 = 0 := eq_zero_of_pow_eq_zero h2
        exact ⟨1, by push_cast; linear_combination -h2'⟩

theorem putnam_1968_a6 : {P : ℂ[X] | P.natDegree ≥ 1 ∧ (∀ k ∈ Set.Icc 0 P.natDegree, P.coeff k = 1 ∨ P.coeff k = -1) ∧
∀ z : ℂ, P.eval z = 0 → ∃ r : ℝ, r = z} = putnam_1968_a6_solution := by
  ext P
  constructor
  · intro hP
    suffices hmonic : ∀ Q : ℂ[X], Q.Monic →
        (Q.natDegree ≥ 1 ∧ (∀ k ∈ Set.Icc 0 Q.natDegree, Q.coeff k = 1 ∨ Q.coeff k = -1) ∧
          ∀ z : ℂ, Q.eval z = 0 → ∃ r : ℝ, (r : ℂ) = z) →
        Q ∈ putnam_1968_a6_solution by
      rcases hP.2.1 P.natDegree ⟨Nat.zero_le _, le_refl _⟩ with hlead | hlead
      · exact hmonic P hlead hP
      · have hnegM : (-P).Monic := by
          show (-P).coeff (-P).natDegree = 1
          rw [natDegree_neg, coeff_neg, hlead]; norm_num
        have hmem := hmonic (-P) hnegM ((good_neg_iff P).mp hP)
        simpa [neg_neg] using sol_neg_mem hmem
    intro Q hM ⟨hdeg, hcoeff, hreal⟩
    have hsplits : Q.Splits := IsAlgClosed.splits Q
    have hQprod : Q = (Q.roots.map (fun z : ℂ => X - C z)).prod :=
      hsplits.eq_prod_roots_of_monic hM
    have hcard : Q.roots.card = Q.natDegree := hsplits.natDegree_eq_card_roots.symm
    let L : List ℝ := (Q.roots.map Complex.re).toList
    have hLlen : L.length = Q.natDegree := by simp [L, hcard]
    have hQeq : Q = realProd L := by
      rw [hQprod, realProd]
      have hmap : L.map (fun r : ℝ => X - C (r : ℂ)) =
          ((Q.roots.map Complex.re).toList.map (fun r : ℝ => X - C (r : ℂ))) := rfl
      rw [hmap, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro z hz
      have heval : Q.eval z = 0 := (mem_roots hM.ne_zero).mp hz
      rcases hreal z heval with ⟨r, rfl⟩
      simp
    have hdeg_le : Q.natDegree ≤ 3 := good_monic_deg_le_three Q L hLlen hQeq hcoeff
    have hcases : Q.natDegree = 1 ∨ Q.natDegree = 2 ∨ Q.natDegree = 3 := by omega
    rcases hcases with hd1 | hd2 | hd3
    · exact good_monic_deg1 Q hM hd1 hcoeff
    · exact good_monic_deg2 Q L hM hd2 hLlen hQeq hcoeff
    · exact good_monic_deg3 Q L hM hd3 hLlen hQeq hcoeff
  · intro hP
    simp only [putnam_1968_a6_solution, Set.mem_insert_iff, Set.mem_singleton_iff] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sol6_good _ (Set.mem_insert _ _)
    · exact (good_neg_iff _).mp (sol6_good _ (Set.mem_insert _ _))
    · exact sol6_good _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact (good_neg_iff _).mp (sol6_good _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact sol6_good _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact (good_neg_iff _).mp (sol6_good _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    · exact sol6_good _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    · exact (good_neg_iff _).mp (sol6_good _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    · exact sol6_good _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
    · exact (good_neg_iff _).mp (sol6_good _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))))
    · exact sol6_good _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))))
    · exact (good_neg_iff _).mp (sol6_good _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))))
