import Mathlib

open RingHom Set
noncomputable abbrev putnam_1977_a4_solution : RatFunc ℝ := RatFunc.X / (1 - RatFunc.X)

theorem putnam_1977_a4 :
    ∀ x ∈ Ioo 0 1,
      putnam_1977_a4_solution.eval (id ℝ) x = ∑' n : ℕ, x ^ 2 ^ n / (1 - x ^ 2 ^ (n + 1)) := by
  intro x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have h1x_ne : 1 - x ≠ 0 := by linarith
  have heval_lhs : putnam_1977_a4_solution.eval (id ℝ) x = x / (1 - x) := by
    let q := putnam_1977_a4_solution
    have hq_eq : q = algebraMap (Polynomial ℝ) (RatFunc ℝ) Polynomial.X /
        algebraMap (Polynomial ℝ) (RatFunc ℝ) (1 - Polynomial.X) := by
      dsimp only [q, putnam_1977_a4_solution]
      rw [map_sub, map_one, RatFunc.algebraMap_X]
    have h1X_ne : (1 - Polynomial.X : Polynomial ℝ) ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval 0) h
      simp at this
    have hdvd : q.denom ∣ (1 - Polynomial.X : Polynomial ℝ) :=
      (RatFunc.denom_dvd h1X_ne).mpr ⟨Polynomial.X, hq_eq⟩
    have hdenom_ne : Polynomial.eval₂ (id ℝ) x q.denom ≠ 0 := by
      intro hzero
      have h0 : Polynomial.eval₂ (id ℝ) x (1 - Polynomial.X) = 0 :=
        Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (id ℝ) x hdvd hzero
      simp at h0
      linarith
    have hcross : q.num * (1 - Polynomial.X) = Polynomial.X * q.denom := by
      apply RatFunc.algebraMap_injective ℝ
      have hnd : algebraMap (Polynomial ℝ) (RatFunc ℝ) q.num /
          algebraMap (Polynomial ℝ) (RatFunc ℝ) q.denom =
          algebraMap (Polynomial ℝ) (RatFunc ℝ) Polynomial.X /
          algebraMap (Polynomial ℝ) (RatFunc ℝ) (1 - Polynomial.X) := by
        rw [RatFunc.num_div_denom, hq_eq]
      have hqdenom_ne : algebraMap (Polynomial ℝ) (RatFunc ℝ) q.denom ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℝ)).mpr (RatFunc.denom_ne_zero q)
      have h1X_alg_ne : algebraMap (Polynomial ℝ) (RatFunc ℝ) (1 - Polynomial.X) ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℝ)).mpr h1X_ne
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hqdenom_ne h1X_alg_ne).mp hnd
    have hcross_eval := congrArg (Polynomial.eval₂ (id ℝ) x) hcross
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_X] at hcross_eval
    show q.num.eval₂ (id ℝ) x / q.denom.eval₂ (id ℝ) x = x / (1 - x)
    rw [div_eq_div_iff hdenom_ne h1x_ne]
    exact hcross_eval
  rw [heval_lhs]
  have hterm : ∀ n : ℕ, x ^ 2 ^ n / (1 - x ^ 2 ^ (n + 1)) =
      x ^ 2 ^ n / (1 - x ^ 2 ^ n) - x ^ 2 ^ (n + 1) / (1 - x ^ 2 ^ (n + 1)) := by
    intro n
    have hpow : x ^ 2 ^ (n + 1) = (x ^ 2 ^ n) ^ 2 := by
      rw [pow_succ, pow_mul]
    have hlt1 : x ^ 2 ^ n < 1 := pow_lt_one₀ hx0.le hx1 (by positivity)
    have hlt2 : x ^ 2 ^ (n + 1) < 1 := pow_lt_one₀ hx0.le hx1 (by positivity)
    have hne1 : 1 - x ^ 2 ^ n ≠ 0 := by linarith
    have hne2 : 1 - x ^ 2 ^ (n + 1) ≠ 0 := by linarith
    rw [hpow] at hne2 ⊢
    field_simp [hne1, hne2]
    ring
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, x ^ 2 ^ n / (1 - x ^ 2 ^ (n + 1)) =
      x / (1 - x) - x ^ 2 ^ N / (1 - x ^ 2 ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hterm k]
      ring
  have htend_pow : Filter.Tendsto (fun N : ℕ => x ^ 2 ^ N) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => x ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hx0.le hx1
    have h2 : Filter.Tendsto (fun N : ℕ => 2 ^ N) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨b, fun N hN => le_trans hN (Nat.le_of_lt Nat.lt_two_pow_self)⟩
    exact h1.comp h2
  have htend_rem : Filter.Tendsto (fun N : ℕ => x ^ 2 ^ N / (1 - x ^ 2 ^ N))
      Filter.atTop (nhds 0) := by
    have hden : Filter.Tendsto (fun N : ℕ => 1 - x ^ 2 ^ N) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub htend_pow
    simpa using htend_pow.div hden one_ne_zero
  have htend_sum : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, x ^ 2 ^ n / (1 - x ^ 2 ^ (n + 1)))
      Filter.atTop (nhds (x / (1 - x))) := by
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub htend_rem
  have hnn : ∀ n : ℕ, 0 ≤ x ^ 2 ^ n / (1 - x ^ 2 ^ (n + 1)) := by
    intro n
    have hlt : x ^ 2 ^ (n + 1) < 1 := pow_lt_one₀ hx0.le hx1 (by positivity)
    exact div_nonneg (pow_nonneg hx0.le _) (by linarith)
  have hhasSum : HasSum (fun n : ℕ => x ^ 2 ^ n / (1 - x ^ 2 ^ (n + 1))) (x / (1 - x)) :=
    hasSum_iff_tendsto_nat_of_nonneg hnn (x / (1 - x)) |>.mpr htend_sum
  exact hhasSum.tsum_eq.symm
