import Mathlib

open Set Real Filter Topology Polynomial
noncomputable abbrev putnam_1978_b5_solution : Polynomial ℝ := 4 * X ^ 4 - 4 * X ^ 2 + 1

theorem putnam_1978_b5 (S : Set (Polynomial ℝ))
(hS : S = {p : Polynomial ℝ | p.degree = 4 ∧ ∀ x ∈ Icc (-1) 1, p.eval x ∈ Icc 0 1})
: (putnam_1978_b5_solution ∈ S ∧ (∀ p ∈ S, p.coeff 4 ≤ putnam_1978_b5_solution.coeff 4)) := by
  subst hS
  have hsol_coeff4 : putnam_1978_b5_solution.coeff 4 = 4 := by
    simp [putnam_1978_b5_solution, coeff_one]
  have hsol_deg : putnam_1978_b5_solution.degree = 4 := by
    rw [putnam_1978_b5_solution]
    compute_degree!
  constructor
  · refine ⟨hsol_deg, fun x hx => ?_⟩
    simp only [mem_Icc] at hx ⊢
    have hev : putnam_1978_b5_solution.eval x = (2 * x ^ 2 - 1) ^ 2 := by
      simp only [putnam_1978_b5_solution, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
        eval_ofNat, eval_one]
      ring
    rw [hev]
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hx0 : 0 ≤ x ^ 2 := sq_nonneg x
    constructor <;> nlinarith
  · intro p hp
    rcases hp with ⟨hdeg, hbd⟩
    have hnatdeg : p.natDegree = 4 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
    have heval_form : ∀ x : ℝ, p.eval x =
        p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 + p.coeff 3 * x ^ 3 + p.coeff 4 * x ^ 4 := by
      intro x
      rw [Polynomial.eval_eq_sum_range' (n := 5) (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      ring
    let s : ℝ := Real.sqrt 2 / 2
    have hs_sq : s ^ 2 = 1 / 2 := by
      dsimp only [s]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hs_pow4 : s ^ 4 = 1 / 4 := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = (1 / 2) ^ 2 := by rw [hs_sq]
        _ = 1 / 4 := by norm_num
    have hs_mem : s ∈ Icc (-1 : ℝ) 1 := by
      simp only [mem_Icc]
      have h1 : 0 ≤ s := by dsimp only [s]; positivity
      have h2 : s ≤ 1 := by nlinarith [hs_sq]
      exact ⟨by linarith, h2⟩
    have hns_mem : -s ∈ Icc (-1 : ℝ) 1 := by
      simp only [mem_Icc] at hs_mem ⊢
      exact ⟨by linarith, by linarith⟩
    have h1 := hbd 1 (by simp)
    have hm1 := hbd (-1) (by simp)
    have h0 := hbd 0 (by simp)
    have hs := hbd s hs_mem
    have hns := hbd (-s) hns_mem
    simp only [mem_Icc] at h1 hm1 h0 hs hns
    have hcomb : p.coeff 4 =
        p.eval 1 + p.eval (-1) - 2 * p.eval s - 2 * p.eval (-s) + 2 * p.eval 0 := by
      rw [heval_form 1, heval_form (-1), heval_form s, heval_form (-s), heval_form 0]
      have h1' : (-s) ^ 2 = s ^ 2 := neg_sq s
      have h2' : (-s) ^ 3 = -(s ^ 3) := by ring
      have h3' : (-s) ^ 4 = s ^ 4 := by ring
      rw [h1', h2', h3', hs_sq, hs_pow4]
      ring
    rw [hsol_coeff4, hcomb]
    linarith
