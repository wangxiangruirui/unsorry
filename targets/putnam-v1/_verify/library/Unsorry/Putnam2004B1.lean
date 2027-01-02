import Mathlib

open Nat Topology Filter

theorem putnam_2004_b1 (n : ℕ)
(P : Polynomial ℤ)
(r : ℚ)
(Pdeg : P.degree = n)
(Preq0 : Polynomial.aeval r P = 0)
: ∀ i ∈ Finset.range n, ∃ m : ℤ, m = ∑ j ∈ Finset.range (i + 1), (P.coeff (n - j) * r ^ (i + 1 - j)) := by
  intro i hi
  rw [Finset.mem_range] at hi
  set p : ℤ := r.num
  set q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hr_eq : r = (p : ℚ) / (q : ℚ) := (Rat.num_div_den r).symm
  have hcop : IsCoprime p (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact r.reduced
  have hnatDeg : P.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some Pdeg
  have hsum_eval : ∑ k ∈ Finset.range (n + 1), (P.coeff k : ℚ) * r ^ k = 0 := by
    rw [← hnatDeg]
    have h := Preq0
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h
    simpa [eq_intCast] using h
  have hrev : ∑ j ∈ Finset.range (n + 1), (P.coeff (n - j) : ℚ) * r ^ (n - j) = 0 := by
    rw [← hsum_eval]
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj
      dsimp only
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ hEq
      dsimp only at hEq
      rw [Finset.mem_range] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨n - k, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only
      omega
    · intro j _
      rfl
  have hmul_qn : ∑ j ∈ Finset.range (n + 1),
      (P.coeff (n - j) : ℤ) * p ^ (n - j) * (q : ℤ) ^ j = 0 := by
    have hq_rat : (∑ j ∈ Finset.range (n + 1),
        ((P.coeff (n - j) : ℤ) * p ^ (n - j) * (q : ℤ) ^ j : ℤ) : ℚ) = 0 := by
      have hterm : ∀ j ∈ Finset.range (n + 1),
          (((P.coeff (n - j) : ℤ) * p ^ (n - j) * (q : ℤ) ^ j : ℤ) : ℚ) =
            (q : ℚ) ^ n * ((P.coeff (n - j) : ℚ) * r ^ (n - j)) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [hr_eq, div_pow]
        push_cast
        have hpow : (q : ℚ) ^ n = (q : ℚ) ^ (n - j) * (q : ℚ) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hpow]
        field_simp [hq_ne]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hrev, mul_zero]
    have hcast : ((∑ j ∈ Finset.range (n + 1),
        (P.coeff (n - j) : ℤ) * p ^ (n - j) * (q : ℤ) ^ j : ℤ) : ℚ) = 0 := by
      rw [Int.cast_sum]
      exact hq_rat
    exact_mod_cast hcast
  let S1 : ℤ := ∑ j ∈ Finset.range (i + 1), P.coeff (n - j) * p ^ (i + 1 - j) * (q : ℤ) ^ j
  have hsplit : ∑ j ∈ Finset.range (n + 1),
      (P.coeff (n - j) : ℤ) * p ^ (n - j) * (q : ℤ) ^ j =
      p ^ (n - (i + 1)) * S1 +
      ∑ j ∈ Finset.Ico (i + 1) (n + 1),
        (P.coeff (n - j) : ℤ) * p ^ (n - j) * (q : ℤ) ^ j := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : i + 1 ≤ n + 1)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hexp : n - j = (n - (i + 1)) + (i + 1 - j) := by omega
    rw [hexp, pow_add]
    ring
  have hdvd_tail : (q : ℤ) ^ (i + 1) ∣
      ∑ j ∈ Finset.Ico (i + 1) (n + 1),
        (P.coeff (n - j) : ℤ) * p ^ (n - j) * (q : ℤ) ^ j := by
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    exact dvd_mul_of_dvd_right (pow_dvd_pow (q : ℤ) hj.1) _
  have hdvd_prod : (q : ℤ) ^ (i + 1) ∣ p ^ (n - (i + 1)) * S1 := by
    have hsum0 : p ^ (n - (i + 1)) * S1 +
        ∑ j ∈ Finset.Ico (i + 1) (n + 1),
          (P.coeff (n - j) : ℤ) * p ^ (n - j) * (q : ℤ) ^ j = 0 := by
      rw [← hsplit, hmul_qn]
    have hneg : p ^ (n - (i + 1)) * S1 =
        -(∑ j ∈ Finset.Ico (i + 1) (n + 1),
          (P.coeff (n - j) : ℤ) * p ^ (n - j) * (q : ℤ) ^ j) := by linarith
    rw [hneg]
    exact dvd_neg.mpr hdvd_tail
  have hcop_pow : IsCoprime ((q : ℤ) ^ (i + 1)) (p ^ (n - (i + 1))) :=
    (hcop.symm.pow_left).pow_right
  have hdvd_S1 : (q : ℤ) ^ (i + 1) ∣ S1 := hcop_pow.dvd_of_dvd_mul_left hdvd_prod
  obtain ⟨m, hm⟩ := hdvd_S1
  refine ⟨m, ?_⟩
  have hS1_eq : (S1 : ℚ) = (q : ℚ) ^ (i + 1) *
      ∑ j ∈ Finset.range (i + 1), ((P.coeff (n - j) : ℚ) * r ^ (i + 1 - j)) := by
    rw [Finset.mul_sum]
    dsimp only [S1]
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hr_eq, div_pow]
    have hpow : (q : ℚ) ^ (i + 1) = (q : ℚ) ^ (i + 1 - j) * (q : ℚ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    field_simp [hq_ne]
  have hm_rat : (S1 : ℚ) = (q : ℚ) ^ (i + 1) * (m : ℚ) := by
    exact_mod_cast hm
  have hqpow_ne : (q : ℚ) ^ (i + 1) ≠ 0 := pow_ne_zero _ hq_ne
  exact mul_left_cancel₀ hqpow_ne (hm_rat.symm.trans hS1_eq)
