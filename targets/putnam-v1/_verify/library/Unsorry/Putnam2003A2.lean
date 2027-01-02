import Mathlib

open MvPolynomial

theorem putnam_2003_a2 (n : ℕ)
    (hn : 0 < n)
    (a b : Fin n → ℝ)
    (abnneg : ∀ i, a i ≥ 0 ∧ b i ≥ 0) :
    (∏ i, a i) ^ ((1 : ℝ) / n) +
    (∏ i, b i) ^ ((1 : ℝ) / n) ≤
    (∏ i, (a i + b i)) ^ ((1 : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1n_ne : (1 : ℝ) / n ≠ 0 := ne_of_gt (div_pos one_pos hn_pos)
  by_cases hzero : ∃ i : Fin n, a i + b i = 0
  · rcases hzero with ⟨i, hi⟩
    have hai : a i = 0 := by linarith [(abnneg i).1, (abnneg i).2]
    have hbi : b i = 0 := by linarith [(abnneg i).1, (abnneg i).2]
    have hpa : ∏ j : Fin n, a j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hai
    have hpb : ∏ j : Fin n, b j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hbi
    have hpab : ∏ j : Fin n, (a j + b j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hpa, hpb, hpab, Real.zero_rpow h1n_ne]
    linarith
  · push_neg at hzero
    have hab_pos : ∀ i : Fin n, 0 < a i + b i := fun i =>
      lt_of_le_of_ne (add_nonneg (abnneg i).1 (abnneg i).2) (Ne.symm (hzero i))
    let P : ℝ := ∏ i : Fin n, (a i + b i)
    have hP_pos : 0 < P := Finset.prod_pos fun i _ => hab_pos i
    have hPr_pos : 0 < P ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hP_pos _
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ (1 : ℝ) / n := fun _ _ =>
      le_of_lt (div_pos one_pos hn_pos)
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), ((1 : ℝ) / n) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel (ne_of_gt hn_pos)]
    have ham_a : ∏ i : Fin n, (a i / (a i + b i)) ^ ((1 : ℝ) / n) ≤
        ∑ i : Fin n, ((1 : ℝ) / n) * (a i / (a i + b i)) :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / n)
        (fun i => a i / (a i + b i)) hw_nn hw_sum
        (fun i _ => div_nonneg (abnneg i).1 (le_of_lt (hab_pos i)))
    have ham_b : ∏ i : Fin n, (b i / (a i + b i)) ^ ((1 : ℝ) / n) ≤
        ∑ i : Fin n, ((1 : ℝ) / n) * (b i / (a i + b i)) :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (1 : ℝ) / n)
        (fun i => b i / (a i + b i)) hw_nn hw_sum
        (fun i _ => div_nonneg (abnneg i).2 (le_of_lt (hab_pos i)))
    have hprod_a : ∏ i : Fin n, (a i / (a i + b i)) ^ ((1 : ℝ) / n) =
        (∏ i : Fin n, a i) ^ ((1 : ℝ) / n) / P ^ ((1 : ℝ) / n) := by
      rw [Real.finset_prod_rpow _ _ (fun i _ => div_nonneg (abnneg i).1 (le_of_lt (hab_pos i))),
        Finset.prod_div_distrib,
        Real.div_rpow (Finset.prod_nonneg fun i _ => (abnneg i).1) (le_of_lt hP_pos)]
    have hprod_b : ∏ i : Fin n, (b i / (a i + b i)) ^ ((1 : ℝ) / n) =
        (∏ i : Fin n, b i) ^ ((1 : ℝ) / n) / P ^ ((1 : ℝ) / n) := by
      rw [Real.finset_prod_rpow _ _ (fun i _ => div_nonneg (abnneg i).2 (le_of_lt (hab_pos i))),
        Finset.prod_div_distrib,
        Real.div_rpow (Finset.prod_nonneg fun i _ => (abnneg i).2) (le_of_lt hP_pos)]
    have hsum_eq :
        (∑ i : Fin n, ((1 : ℝ) / n) * (a i / (a i + b i))) +
        (∑ i : Fin n, ((1 : ℝ) / n) * (b i / (a i + b i))) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          ((1 : ℝ) / n) * (a i / (a i + b i)) + ((1 : ℝ) / n) * (b i / (a i + b i)) =
          (1 : ℝ) / n := by
        intro i _
        rw [← mul_add, ← add_div, div_self (ne_of_gt (hab_pos i)), mul_one]
      rw [Finset.sum_congr rfl hterm]
      exact hw_sum
    have hdiv_le :
        ((∏ i, a i) ^ ((1 : ℝ) / n) + (∏ i, b i) ^ ((1 : ℝ) / n)) / P ^ ((1 : ℝ) / n) ≤ 1 := by
      rw [add_div, ← hprod_a, ← hprod_b]
      linarith
    exact (div_le_one hPr_pos).mp hdiv_le
