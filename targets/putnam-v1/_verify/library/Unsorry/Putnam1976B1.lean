import Mathlib

open Polynomial Filter Topology
abbrev putnam_1976_b1_solution : ℕ × ℕ := (4, 1)

theorem putnam_1976_b1 : Tendsto (fun n : ℕ => ((1 : ℝ)/n)*∑ k ∈ Finset.Icc (1 : ℤ) n, (Int.floor ((2*n)/k) - 2*Int.floor (n/k))) atTop
(𝓝 (Real.log putnam_1976_b1_solution.1 - putnam_1976_b1_solution.2)) := by
  have hstep1 : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, (-1 : ℤ) ^ (j - 1) = (N : ℤ) - 2 * ((N / 2 : ℕ) : ℤ) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      have hunion : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hunion, Finset.sum_insert hnotmem, ih]
      simp only [Nat.add_sub_cancel]
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · have h1 : (-1 : ℤ) ^ m = 1 := by rw [hk, pow_add, ← mul_pow]; norm_num
        have h2 : (m + 1) / 2 = k := by omega
        have h3 : m / 2 = k := by omega
        rw [h1, h2, h3]
        omega
      · have h1 : (-1 : ℤ) ^ m = -1 := by rw [hk, pow_add, pow_mul]; norm_num
        have h2 : (m + 1) / 2 = k + 1 := by omega
        have h3 : m / 2 = k := by omega
        rw [h1, h2, h3]
        omega
  have hdouble : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, (((2 * n / k : ℕ) : ℤ) - 2 * ((n / k : ℕ) : ℤ)) =
        (∑ j ∈ Finset.Icc 1 (2 * n), (-1 : ℤ) ^ (j - 1) * ((2 * n / j : ℕ) : ℤ)) - (n : ℤ) := by
    intro n hn
    have h1 : ∀ k ∈ Finset.Icc 1 n,
        (((2 * n / k : ℕ) : ℤ) - 2 * ((n / k : ℕ) : ℤ)) =
          ∑ j ∈ Finset.Icc 1 (2 * n), if j * k ≤ 2 * n then (-1 : ℤ) ^ (j - 1) else 0 := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hdiv2 : (2 * n / k) / 2 = n / k := by
        rw [Nat.div_div_eq_div_mul, mul_comm k 2, Nat.mul_div_mul_left n k (by norm_num)]
      rw [← hdiv2, ← hstep1 (2 * n / k)]
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter]
      constructor
      · intro ⟨hj1, hj2⟩
        refine ⟨⟨hj1, ?_⟩, (Nat.le_div_iff_mul_le (by omega)).mp hj2⟩
        calc j ≤ 2 * n / k := hj2
          _ ≤ 2 * n := Nat.div_le_self _ _
      · intro ⟨⟨hj1, _⟩, hmul⟩
        exact ⟨hj1, (Nat.le_div_iff_mul_le (by omega)).mpr hmul⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hinner : ∀ j ∈ Finset.Icc 1 (2 * n),
        (∑ k ∈ Finset.Icc 1 n, if j * k ≤ 2 * n then (-1 : ℤ) ^ (j - 1) else 0) =
          (-1 : ℤ) ^ (j - 1) * ((2 * n / j : ℕ) : ℤ) - (if j = 1 then (n : ℤ) else 0) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      by_cases hj1 : j = 1
      · subst hj1
        have hfilt : (Finset.Icc 1 n).filter (fun k => 1 * k ≤ 2 * n) = Finset.Icc 1 n := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hfilt, Nat.card_Icc]
        simp only [Nat.div_one, ↓reduceIte]
        omega
      · have hfilt : (Finset.Icc 1 n).filter (fun k => j * k ≤ 2 * n) = Finset.Icc 1 (2 * n / j) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · intro ⟨⟨hk1, _⟩, hmul⟩
            exact ⟨hk1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩
          · intro ⟨hk1, hk2⟩
            have hmul : k * j ≤ 2 * n := (Nat.le_div_iff_mul_le (by omega)).mp hk2
            have hle_n : k ≤ n := by
              have h2 : 2 * k ≤ k * j := by
                calc 2 * k ≤ j * k := Nat.mul_le_mul_right k (by omega)
                  _ = k * j := mul_comm j k
              omega
            exact ⟨⟨hk1, hle_n⟩, by linarith⟩
        rw [hfilt, Nat.card_Icc, if_neg hj1, sub_zero, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_ite_eq']
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 (2 * n) := by simp only [Finset.mem_Icc]; omega
    rw [if_pos h1mem]
  have halt_tail : ∀ (c : ℕ → ℝ), (∀ j, 0 ≤ c j) → (∀ i j, 1 ≤ i → i ≤ j → c j ≤ c i) →
      ∀ M K : ℕ, |∑ j ∈ Finset.Icc (2 * M + 1) (2 * (M + K)), (-1 : ℝ) ^ (j - 1) * c j| ≤
        c (2 * M + 1) := by
    intro c hc_nn hc_anti M K
    have hpair : ∀ k : ℕ,
        ∑ j ∈ Finset.Icc (2 * M + 1) (2 * (M + k)), (-1 : ℝ) ^ (j - 1) * c j =
          ∑ i ∈ Finset.range k, (c (2 * M + 2 * i + 1) - c (2 * M + 2 * i + 2)) := by
      intro k
      induction k with
      | zero =>
        have hempty : Finset.Icc (2 * M + 1) (2 * (M + 0)) = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hempty]
        simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hunion : Finset.Icc (2 * M + 1) (2 * (M + (t + 1))) =
            insert (2 * M + 2 * t + 2) (insert (2 * M + 2 * t + 1) (Finset.Icc (2 * M + 1) (2 * (M + t)))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn1 : 2 * M + 2 * t + 2 ∉ insert (2 * M + 2 * t + 1) (Finset.Icc (2 * M + 1) (2 * (M + t))) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hn2 : 2 * M + 2 * t + 1 ∉ Finset.Icc (2 * M + 1) (2 * (M + t)) := by
          simp only [Finset.mem_Icc]; omega
        rw [hunion, Finset.sum_insert hn1, Finset.sum_insert hn2]
        have hp1 : (-1 : ℝ) ^ (2 * M + 2 * t + 1 - 1) = 1 := by
          have : 2 * M + 2 * t + 1 - 1 = 2 * (M + t) := by omega
          rw [this, pow_mul]; norm_num
        have hp2 : (-1 : ℝ) ^ (2 * M + 2 * t + 2 - 1) = -1 := by
          have : 2 * M + 2 * t + 2 - 1 = 2 * (M + t) + 1 := by omega
          rw [this, pow_add, pow_mul]; norm_num
        rw [hp1, hp2]
        ring
    rw [hpair K]
    have hnn : 0 ≤ ∑ i ∈ Finset.range K, (c (2 * M + 2 * i + 1) - c (2 * M + 2 * i + 2)) := by
      apply Finset.sum_nonneg
      intro i _
      have := hc_anti (2 * M + 2 * i + 1) (2 * M + 2 * i + 2) (by omega) (by omega)
      linarith
    rw [abs_of_nonneg hnn]
    cases K with
    | zero =>
      simp [hc_nn]
    | succ k =>
      have haux : ∀ t : ℕ,
          (∑ i ∈ Finset.range (t + 1), (c (2 * M + 2 * i + 1) - c (2 * M + 2 * i + 2))) +
            c (2 * M + 2 * t + 2) ≤ c (2 * M + 1) := by
        intro t
        induction t with
        | zero =>
          simp only [zero_add, Finset.sum_range_one, mul_zero, add_zero]
          linarith
        | succ s ihs =>
          rw [Finset.sum_range_succ]
          have hstep := hc_anti (2 * M + 2 * s + 2) (2 * M + 2 * (s + 1) + 1) (by omega) (by omega)
          linarith
      have h1 := haux k
      have h2 := hc_nn (2 * M + 2 * k + 2)
      linarith
  have hlog2_bound : ∀ M : ℕ,
      |Real.log 2 - ∑ j ∈ Finset.range (2 * M), (-1 : ℝ) ^ j / (j + 1 : ℝ)| ≤
        1 / (2 * (M : ℝ) + 1) := by
    intro M
    let F : ℝ → ℝ := fun x =>
      Real.log (1 + x) - ∑ j ∈ Finset.range (2 * M), (-1 : ℝ) ^ j * x ^ (j + 1) / (j + 1 : ℝ)
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      simp
    have hF1 : F 1 = Real.log 2 - ∑ j ∈ Finset.range (2 * M), (-1 : ℝ) ^ j / (j + 1 : ℝ) := by
      dsimp only [F]
      norm_num
    have hFderiv : ∀ x : ℝ, 0 ≤ x →
        HasDerivAt F (x ^ (2 * M) / (1 + x)) x := by
      intro x hx
      have h1x : 0 < 1 + x := by linarith
      have hd_log : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + x)) x := by
        have h := ((hasDerivAt_id x).const_add 1).log h1x.ne'
        simpa [one_div] using h
      have hd_sum : HasDerivAt
          (fun u : ℝ => ∑ j ∈ Finset.range (2 * M), (-1 : ℝ) ^ j * u ^ (j + 1) / (j + 1 : ℝ))
          (∑ j ∈ Finset.range (2 * M), (-x) ^ j) x := by
        have hterm : ∀ j ∈ Finset.range (2 * M), HasDerivAt
            (fun u : ℝ => (-1 : ℝ) ^ j * u ^ (j + 1) / (j + 1 : ℝ))
            ((-x) ^ j) x := by
          intro j _
          have hd := ((hasDerivAt_pow (j + 1) x).const_mul ((-1 : ℝ) ^ j)).div_const (j + 1 : ℝ)
          convert hd using 1
          have hne : (j + 1 : ℝ) ≠ 0 := by positivity
          have hneg : (-x) ^ j = (-1 : ℝ) ^ j * x ^ j := by rw [← mul_pow]; ring_nf
          rw [hneg]
          push_cast
          field_simp [hne]
        convert HasDerivAt.sum hterm using 1
        ext u
        simp [Finset.sum_apply]
      have hgeom : (1 + x) * (∑ j ∈ Finset.range (2 * M), (-x) ^ j) = 1 - x ^ (2 * M) := by
        have hg := geom_sum_mul (-x) (2 * M)
        have hpow : (-x) ^ (2 * M) = x ^ (2 * M) := by
          rw [pow_mul, pow_mul, neg_sq]
        rw [hpow] at hg
        linarith
      have hdiff : 1 / (1 + x) - ∑ j ∈ Finset.range (2 * M), (-x) ^ j = x ^ (2 * M) / (1 + x) := by
        field_simp [h1x.ne']
        linarith
      rw [← hdiff]
      exact hd_log.sub hd_sum
    have hF_mono : MonotoneOn F (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · intro x hx
        exact (hFderiv x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        exact (hFderiv x (interior_subset hx).1).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := (interior_subset hx).1
        rw [(hFderiv x hx0).deriv]
        positivity
    have hF1_nn : 0 ≤ F 1 := by
      have := hF_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      linarith [hF0]
    let G : ℝ → ℝ := fun x => x ^ (2 * M + 1) / (2 * M + 1 : ℝ) - F x
    have hGderiv : ∀ x : ℝ, 0 ≤ x →
        HasDerivAt G (x ^ (2 * M) - x ^ (2 * M) / (1 + x)) x := by
      intro x hx
      have hd1 : HasDerivAt (fun u : ℝ => u ^ (2 * M + 1) / (2 * M + 1 : ℝ)) (x ^ (2 * M)) x := by
        have hd := (hasDerivAt_pow (2 * M + 1) x).div_const (2 * M + 1 : ℝ)
        convert hd using 1
        have hne : (2 * M + 1 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hne]
      exact hd1.sub (hFderiv x hx)
    have hG_mono : MonotoneOn G (Set.Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      · intro x hx
        exact (hGderiv x hx.1).continuousAt.continuousWithinAt
      · intro x hx
        exact (hGderiv x (interior_subset hx).1).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := (interior_subset hx).1
        rw [(hGderiv x hx0).deriv]
        have h1x : 1 ≤ 1 + x := by linarith
        have hle : x ^ (2 * M) / (1 + x) ≤ x ^ (2 * M) :=
          div_le_self (pow_nonneg hx0 _) h1x
        linarith
    have hG0 : G 0 = 0 := by dsimp only [G]; rw [hF0]; simp
    have hG1_nn : 0 ≤ G 1 := by
      have := hG_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      linarith [hG0]
    have hF1_le : F 1 ≤ 1 / (2 * (M : ℝ) + 1) := by
      dsimp only [G] at hG1_nn
      norm_num at hG1_nn
      simpa only [one_div] using hG1_nn
    rw [← hF1, abs_of_nonneg hF1_nn]
    exact hF1_le
  have hlog4 : Real.log (putnam_1976_b1_solution.1 : ℝ) = 2 * Real.log 2 := by
    dsimp only [putnam_1976_b1_solution]
    push_cast
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
  have hM_bound : 4 / (2 * (M : ℝ) + 1) < ε / 2 := by
    have h1 : 4 / ε < (M : ℝ) := hM
    have h2 : 4 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨N1, hN1⟩ := exists_nat_gt (4 * (M : ℝ) / ε)
  refine ⟨max (max M 1) N1, fun n hn => ?_⟩
  have hnM : M ≤ n := le_trans (le_trans (le_max_left M 1) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right M 1) (le_max_left _ _)) hn
  have hnN1 : N1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hterm_eq : ((1 : ℝ) / n) * ∑ k ∈ Finset.Icc (1 : ℤ) n,
      ((Int.floor ((2 * n : ℤ) / k) - 2 * Int.floor ((n : ℤ) / k) : ℤ) : ℝ) =
      ((1 : ℝ) / n) * ((∑ j ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ)) - (n : ℝ)) := by
    congr 1
    have hsum_cast : (∑ k ∈ Finset.Icc (1 : ℤ) n,
        ((Int.floor ((2 * n : ℤ) / k) - 2 * Int.floor ((n : ℤ) / k) : ℤ) : ℝ)) =
        ((∑ k ∈ Finset.Icc 1 n, (((2 * n / k : ℕ) : ℤ) - 2 * ((n / k : ℕ) : ℤ)) : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k1 hk1 k2 hk2 heq
        simp only [Finset.mem_Icc] at hk1 hk2
        dsimp at heq
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨(k : ℤ), by simp only [Finset.mem_Icc]; omega, by simp⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        dsimp only
        have hfl : ∀ z : ℤ, Int.floor z = z := fun z => Int.floor_eq_iff.mpr ⟨by simp, by simp⟩
        rw [hfl, hfl]
        have hk_eq : k = (k.toNat : ℤ) := by omega
        conv_lhs => rw [hk_eq]
    rw [hsum_cast, hdouble n hn1]
    push_cast
    rfl
  rw [Real.dist_eq, hlog4, Int.cast_sum]
  dsimp only [putnam_1976_b1_solution]
  simp only [Nat.cast_one]
  have hgoal_rew : ((1 : ℝ) / n) * ∑ k ∈ Finset.Icc (1 : ℤ) n,
      ((Int.floor ((2 * n : ℤ) / k) - 2 * Int.floor ((n : ℤ) / k) : ℤ) : ℝ) =
      ((1 : ℝ) / n) * (∑ j ∈ Finset.Icc 1 (2 * n), (-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ)) - 1 := by
    rw [hterm_eq]
    field_simp [hn_pos.ne']
  rw [hgoal_rew]
  have hunion : Finset.Icc 1 (2 * n) = Finset.Icc 1 (2 * M) ∪ Finset.Icc (2 * M + 1) (2 * n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (2 * M)) (Finset.Icc (2 * M + 1) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc] at hj1 hj2
    omega
  rw [hunion, Finset.sum_union hdisj, mul_add]
  let head_exact : ℝ := 2 * ∑ j ∈ Finset.range (2 * M), (-1 : ℝ) ^ j / (j + 1 : ℝ)
  have hhead_err : |((1 : ℝ) / n) * (∑ j ∈ Finset.Icc 1 (2 * M), (-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ)) -
      head_exact| ≤ (2 * (M : ℝ)) / (n : ℝ) := by
    have hhead_eq : head_exact = ∑ j ∈ Finset.Icc 1 (2 * M), (-1 : ℝ) ^ (j - 1) * (2 / (j : ℝ)) := by
      dsimp only [head_exact]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
      · intro j1 _ j2 _ heq; dsimp at heq; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
      · intro j _
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    rw [hhead_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.Icc 1 (2 * M),
            ((1 : ℝ) / n * ((-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ)) -
              (-1 : ℝ) ^ (j - 1) * (2 / (j : ℝ)))|
        ≤ ∑ j ∈ Finset.Icc 1 (2 * M),
            |(1 : ℝ) / n * ((-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ)) -
              (-1 : ℝ) ^ (j - 1) * (2 / (j : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (n : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          simp only [Finset.mem_Icc] at hj
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj.1
          have hfac : (1 : ℝ) / n * ((-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ)) -
              (-1 : ℝ) ^ (j - 1) * (2 / (j : ℝ)) =
              (-1 : ℝ) ^ (j - 1) * (((2 * n / j : ℕ) : ℝ) / (n : ℝ) - 2 / (j : ℝ)) := by ring
          rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hdiv_le : ((2 * n / j : ℕ) : ℝ) ≤ (2 * (n : ℝ)) / (j : ℝ) := by
            rw [le_div_iff₀ hj_pos]
            exact_mod_cast Nat.div_mul_le_self (2 * n) j
          have hdiv_ge : (2 * (n : ℝ)) / (j : ℝ) - 1 ≤ ((2 * n / j : ℕ) : ℝ) := by
            have hlt : 2 * n < (2 * n / j + 1) * j := by
              have hmod := Nat.div_add_mod (2 * n) j
              have hrm := Nat.mod_lt (2 * n) (by omega : 0 < j)
              nlinarith
            have hlt_r : 2 * (n : ℝ) < (((2 * n / j : ℕ) : ℝ) + 1) * (j : ℝ) := by exact_mod_cast hlt
            rw [sub_le_iff_le_add, div_le_iff₀ hj_pos]
            linarith
          rw [abs_le]
          constructor
          · have h1 : (2 * (n : ℝ) / (j : ℝ) - 1) / (n : ℝ) ≤ ((2 * n / j : ℕ) : ℝ) / (n : ℝ) :=
              div_le_div_of_nonneg_right hdiv_ge hn_pos.le
            have h2 : (2 * (n : ℝ) / (j : ℝ) - 1) / (n : ℝ) = 2 / (j : ℝ) - 1 / (n : ℝ) := by
              field_simp [hn_pos.ne', hj_pos.ne']
            linarith
          · have h1 : ((2 * n / j : ℕ) : ℝ) / (n : ℝ) ≤ (2 * (n : ℝ) / (j : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right hdiv_le hn_pos.le
            have h2 : (2 * (n : ℝ) / (j : ℝ)) / (n : ℝ) = 2 / (j : ℝ) := by
              field_simp [hn_pos.ne', hj_pos.ne']
            have h1n : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
            linarith
      _ = (2 * (M : ℝ)) / (n : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hsub : 2 * M + 1 - 1 = 2 * M := by omega
          rw [hsub]
          push_cast
          ring
  have htail_err : |((1 : ℝ) / n) * (∑ j ∈ Finset.Icc (2 * M + 1) (2 * n),
      (-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ))| ≤ 2 / (2 * (M : ℝ) + 1) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    have hK : 2 * n = 2 * (M + (n - M)) := by omega
    have hbd := halt_tail (fun j => ((2 * n / j : ℕ) : ℝ)) (fun _ => Nat.cast_nonneg _)
      (fun i j hi hij => by dsimp only; exact_mod_cast Nat.div_le_div_left (a := 2 * n) hij (by omega)) M (n - M)
    rw [← hK] at hbd
    have htop : ((2 * n / (2 * M + 1) : ℕ) : ℝ) ≤ (2 * (n : ℝ)) / (2 * (M : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2 * n) (2 * M + 1)
    calc (1 : ℝ) / n * |∑ j ∈ Finset.Icc (2 * M + 1) (2 * n),
            (-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ)|
        ≤ (1 : ℝ) / n * ((2 * (n : ℝ)) / (2 * (M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hbd.trans htop) (by positivity)
      _ = 2 / (2 * (M : ℝ) + 1) := by field_simp [hn_pos.ne']
  have hlog_err : |head_exact - 2 * Real.log 2| ≤ 2 / (2 * (M : ℝ) + 1) := by
    have h1 : head_exact - 2 * Real.log 2 =
        -2 * (Real.log 2 - ∑ j ∈ Finset.range (2 * M), (-1 : ℝ) ^ j / (j + 1 : ℝ)) := by
      dsimp only [head_exact]; ring
    rw [h1, abs_mul]
    norm_num
    have h2 : 2 * |Real.log 2 - ∑ j ∈ Finset.range (2 * M), (-1 : ℝ) ^ j / (j + 1 : ℝ)| ≤
        2 * (1 / (2 * (M : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (hlog2_bound M) (by norm_num)
    have h3 : 2 * (1 / (2 * (M : ℝ) + 1)) = 2 / (2 * (M : ℝ) + 1) := by ring
    linarith
  have hhead_small : (2 * (M : ℝ)) / (n : ℝ) < ε / 2 := by
    have hn_gt : 4 * (M : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast hnN1)
    have h1 : 4 * (M : ℝ) < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn_gt
    rw [div_lt_iff₀ hn_pos]
    linarith
  have hdecomp : ((1 : ℝ) / n * ∑ j ∈ Finset.Icc 1 (2 * M), (-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ) +
      (1 : ℝ) / n * ∑ j ∈ Finset.Icc (2 * M + 1) (2 * n), (-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ) - 1) -
      (2 * Real.log 2 - 1) =
      (((1 : ℝ) / n * ∑ j ∈ Finset.Icc 1 (2 * M), (-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ) - head_exact) +
        (head_exact - 2 * Real.log 2)) +
      ((1 : ℝ) / n * ∑ j ∈ Finset.Icc (2 * M + 1) (2 * n), (-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ)) := by
    ring
  rw [hdecomp]
  have ht1 := abs_add_le
    (((1 : ℝ) / n * ∑ j ∈ Finset.Icc 1 (2 * M), (-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ) - head_exact) +
      (head_exact - 2 * Real.log 2))
    ((1 : ℝ) / n * ∑ j ∈ Finset.Icc (2 * M + 1) (2 * n), (-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ))
  have ht2 := abs_add_le
    ((1 : ℝ) / n * ∑ j ∈ Finset.Icc 1 (2 * M), (-1 : ℝ) ^ (j - 1) * ((2 * n / j : ℕ) : ℝ) - head_exact)
    (head_exact - 2 * Real.log 2)
  have h22 : 2 / (2 * (M : ℝ) + 1) + 2 / (2 * (M : ℝ) + 1) = 4 / (2 * (M : ℝ) + 1) := by ring
  linarith
