import Mathlib

open EuclideanGeometry Filter Topology Set MeasureTheory Metric

theorem putnam_1972_b4 (n : ℕ)
(hn : n > 1)
(vars : ℤ → ℤ → ℤ → (Fin 3 → ℤ))
(hvars : vars = fun a b c ↦ fun i ↦ ite (i = 0) a (ite (i = 1) b c))
: ∃ P : MvPolynomial (Fin 3) ℤ, ∀ x : ℤ, x = MvPolynomial.eval (vars (x^n) (x^(n+1)) (x + x^(n+2))) P := by
  let _ := hn
  subst hvars
  refine ⟨MvPolynomial.X 2 * (∑ k ∈ Finset.range n, (-MvPolynomial.X 1) ^ k) +
    (-1) ^ n * MvPolynomial.X 0 ^ n * MvPolynomial.X 1, ?_⟩
  intro x
  simp only [map_add, map_mul, map_pow, map_neg, map_one, map_sum, MvPolynomial.eval_X,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have hgeom : (1 + x ^ (n + 1)) * (∑ k ∈ Finset.range n, (-(x ^ (n + 1))) ^ k) =
      1 - (-(x ^ (n + 1))) ^ n := by
    have hg := geom_sum_mul (-(x ^ (n + 1))) n
    linarith
  have hcfac : x + x ^ (n + 2) = x * (1 + x ^ (n + 1)) := by ring
  have hpow1 : (-(x ^ (n + 1))) ^ n = (-1 : ℤ) ^ n * (x ^ (n + 1)) ^ n := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hpow2 : x * (x ^ (n + 1)) ^ n = (x ^ n) ^ n * x ^ (n + 1) := by
    rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
    congr 1
    ring
  calc x = x * (1 - (-(x ^ (n + 1))) ^ n) + (-1) ^ n * (x ^ n) ^ n * x ^ (n + 1) := by
        rw [hpow1]
        linear_combination (-1) ^ n * hpow2
    _ = x * ((1 + x ^ (n + 1)) * (∑ k ∈ Finset.range n, (-(x ^ (n + 1))) ^ k)) +
        (-1) ^ n * (x ^ n) ^ n * x ^ (n + 1) := by rw [← hgeom]
    _ = (x + x ^ (n + 2)) * (∑ k ∈ Finset.range n, (-(x ^ (n + 1))) ^ k) +
        (-1) ^ n * (x ^ n) ^ n * x ^ (n + 1) := by rw [hcfac]; ring
