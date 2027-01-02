import Mathlib

open Set Nat

theorem putnam_2007_b1 (f : Polynomial ℤ)
(hf : ∀ n : ℕ, f.coeff n ≥ 0)
(hfnconst : ∃ n : ℕ, n > 0 ∧ f.coeff n > 0)
(n : ℤ)
(hn : n > 0)
: f.eval n ∣ f.eval (f.eval n + 1) ↔ n = 1 := by
  have hdvd_sub : f.eval n ∣ f.eval (f.eval n + 1) - f.eval 1 := by
    have h := Polynomial.sub_dvd_eval_sub (f.eval n + 1) 1 f
    simpa only [add_sub_cancel_right] using h
  have hiff : f.eval n ∣ f.eval (f.eval n + 1) ↔ f.eval n ∣ f.eval 1 := by
    constructor
    · intro h
      have := dvd_sub h hdvd_sub
      simpa using this
    · intro h
      have := dvd_add hdvd_sub h
      simpa using this
  rw [hiff]
  constructor
  · intro hdvd
    by_contra hne
    have hn2 : 2 ≤ n := by omega
    rcases hfnconst with ⟨k₀, hk₀_pos, hk₀_pos_c⟩
    have hk₀_le : k₀ ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero (by omega)
    have hk₀_mem : k₀ ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr (by omega)
    have hev1_pos : 0 < f.eval 1 := by
      rw [Polynomial.eval_eq_sum_range]
      have hterm : f.coeff k₀ * (1 : ℤ) ^ k₀ ≤
          ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * (1 : ℤ) ^ i :=
        Finset.single_le_sum (f := fun i => f.coeff i * (1 : ℤ) ^ i)
          (fun i _ => by have := hf i; positivity) hk₀_mem
      simp only [one_pow, mul_one] at hterm ⊢
      omega
    have hev1_lt : f.eval 1 < f.eval n := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
      refine Finset.sum_lt_sum ?_ ⟨k₀, hk₀_mem, ?_⟩
      · intro i _
        have h1n : (1 : ℤ) ^ i ≤ n ^ i := by
          rw [one_pow]
          exact one_le_pow₀ (by omega)
        exact mul_le_mul_of_nonneg_left h1n (hf i)
      · have h1n_lt : (1 : ℤ) ^ k₀ < n ^ k₀ := by
          rw [one_pow]
          have h2 : (2 : ℤ) ^ k₀ ≤ n ^ k₀ := pow_le_pow_left₀ (by norm_num) hn2 k₀
          have h2gt : (1 : ℤ) < 2 ^ k₀ := one_lt_pow₀ (by norm_num) hk₀_pos.ne'
          omega
        exact mul_lt_mul_of_pos_left h1n_lt hk₀_pos_c
    have hle : f.eval n ≤ f.eval 1 := Int.le_of_dvd hev1_pos hdvd
    omega
  · rintro rfl
    exact dvd_refl _
