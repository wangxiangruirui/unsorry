import Mathlib

open EuclideanGeometry Filter Topology Set MeasureTheory Metric

private lemma putnam_1972_b1_poly_zero (c : ℕ → ℝ) (N : ℕ) (δ M : ℝ)
    (hδ : 0 < δ) (hM : 0 ≤ M)
    (hbd : ∀ x : ℝ, 0 < x → x ≤ δ → |∑ j ∈ Finset.range (N + 1), c j * x ^ j| ≤ M * x ^ (N + 1)) :
    ∀ j ≤ N, c j = 0 := by
  intro j hj
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_contra hcj
    have hpos : 0 < |c j| := abs_pos.mpr hcj
    let B : ℝ := M + ∑ i ∈ Finset.Ico (j + 1) (N + 1), |c i|
    have hBnn : 0 ≤ B := add_nonneg hM (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    let x : ℝ := min δ (min 1 (|c j| / (2 * (B + 1))))
    have hx_pos : 0 < x := lt_min hδ (lt_min one_pos (by positivity))
    have hx_le_δ : x ≤ δ := min_le_left _ _
    have hx_le_1 : x ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hx_le_eps : x ≤ |c j| / (2 * (B + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hsum_eq : ∑ i ∈ Finset.range (N + 1), c i * x ^ i =
        x ^ j * (c j + ∑ i ∈ Finset.Ico (j + 1) (N + 1), c i * x ^ (i - j)) := by
      have hsplit1 : Finset.range (N + 1) = Finset.range (j + 1) ∪ Finset.Ico (j + 1) (N + 1) := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) (N + 1)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
        omega
      rw [hsplit1, Finset.sum_union hdisj, Finset.sum_range_succ]
      have hzero_prefix : ∑ i ∈ Finset.range j, c i * x ^ i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hij : i < j := Finset.mem_range.mp hi
        rw [ih i hij (by omega), zero_mul]
      rw [hzero_prefix, zero_add, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i hi
        have hij : j ≤ i := by
          simp only [Finset.mem_Ico] at hi
          omega
        calc c i * x ^ i = c i * x ^ (j + (i - j)) := by rw [Nat.add_sub_cancel' hij]
          _ = x ^ j * (c i * x ^ (i - j)) := by rw [pow_add]; ring
    have hbdx := hbd x hx_pos hx_le_δ
    rw [hsum_eq, abs_mul, abs_of_pos (pow_pos hx_pos j)] at hbdx
    have hxpow_eq : x ^ (N + 1) = x ^ j * x ^ (N + 1 - j) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hxpow_eq] at hbdx
    have hdiv : |c j + ∑ i ∈ Finset.Ico (j + 1) (N + 1), c i * x ^ (i - j)| ≤
        M * x ^ (N + 1 - j) := by
      have hxj : 0 < x ^ j := pow_pos hx_pos j
      nlinarith
    have hpow_le_x : ∀ k : ℕ, 1 ≤ k → x ^ k ≤ x := by
      intro k hk
      calc x ^ k ≤ x ^ 1 := pow_le_pow_of_le_one hx_pos.le hx_le_1 hk
        _ = x := pow_one x
    have hM_le : M * x ^ (N + 1 - j) ≤ M * x :=
      mul_le_mul_of_nonneg_left (hpow_le_x (N + 1 - j) (by omega)) hM
    have hrest_le : |∑ i ∈ Finset.Ico (j + 1) (N + 1), c i * x ^ (i - j)| ≤
        (∑ i ∈ Finset.Ico (j + 1) (N + 1), |c i|) * x := by
      calc |∑ i ∈ Finset.Ico (j + 1) (N + 1), c i * x ^ (i - j)|
          ≤ ∑ i ∈ Finset.Ico (j + 1) (N + 1), |c i * x ^ (i - j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Ico (j + 1) (N + 1), |c i| * x := by
            apply Finset.sum_le_sum
            intro i hi
            rw [abs_mul, abs_of_pos (pow_pos hx_pos _)]
            exact mul_le_mul_of_nonneg_left
              (hpow_le_x (i - j) (by simp only [Finset.mem_Ico] at hi; omega)) (abs_nonneg _)
        _ = (∑ i ∈ Finset.Ico (j + 1) (N + 1), |c i|) * x := (Finset.sum_mul _ _ _).symm
    have hcj_le : |c j| ≤ B * x := by
      have htri : |c j| ≤ |c j + ∑ i ∈ Finset.Ico (j + 1) (N + 1), c i * x ^ (i - j)| +
          |∑ i ∈ Finset.Ico (j + 1) (N + 1), c i * x ^ (i - j)| := by
        have := abs_add_le (c j + ∑ i ∈ Finset.Ico (j + 1) (N + 1), c i * x ^ (i - j))
          (-(∑ i ∈ Finset.Ico (j + 1) (N + 1), c i * x ^ (i - j)))
        simpa using this
      dsimp only [B]
      linarith
    have hstrict : B * x < |c j| := by
      have h1 : B * x ≤ B * (|c j| / (2 * (B + 1))) := mul_le_mul_of_nonneg_left hx_le_eps hBnn
      have h2 : B * (|c j| / (2 * (B + 1))) < |c j| := by
        have hden : 0 < 2 * (B + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith
      linarith
    linarith

private noncomputable def putnam_1972_b1_coeff (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => p 0 - 1
  | 1 => p 1 - p 0
  | 2 => p 2 - (p 1 - 4 * p 0) / 2
  | k + 3 => p (k + 3) - (p (k + 2) - 4 * p (k + 1) + 3 * p k) / (k + 3 : ℝ)

private lemma putnam_1972_b1_poly_ident (p : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) (x : ℝ) :
    (∑ n ∈ Finset.range (N + 1), p n * x ^ n) -
    (1 + ∑ n ∈ Finset.range (N + 1),
      p n * (x ^ (n + 1) / (n + 1 : ℝ) - 4 * x ^ (n + 2) / (n + 2 : ℝ) +
        3 * x ^ (n + 3) / (n + 3 : ℝ))) =
    (∑ j ∈ Finset.range (N + 1), putnam_1972_b1_coeff p j * x ^ j) -
    ((p N - 4 * p (N - 1) + 3 * p (N - 2)) / (N + 1 : ℝ) * x ^ (N + 1) +
     (-4 * p N + 3 * p (N - 1)) / (N + 2 : ℝ) * x ^ (N + 2) +
     (3 * p N) / (N + 3 : ℝ) * x ^ (N + 3)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, putnam_1972_b1_coeff]
    norm_num
    ring
  | succ m hm ih =>
    rw [Finset.sum_range_succ (fun n => p n * x ^ n),
        Finset.sum_range_succ (fun n => p n * (x ^ (n + 1) / (n + 1 : ℝ) -
          4 * x ^ (n + 2) / (n + 2 : ℝ) + 3 * x ^ (n + 3) / (n + 3 : ℝ))),
        Finset.sum_range_succ (fun j => putnam_1972_b1_coeff p j * x ^ j)]
    have hc_step : putnam_1972_b1_coeff p (m + 1) =
        p (m + 1) - (p m - 4 * p (m - 1) + 3 * p (m - 2)) / (m + 1 : ℝ) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      simp only [putnam_1972_b1_coeff]
      push_cast
      ring
    have hm1 : m + 1 - 1 = m := by omega
    have hm2 : m + 1 - 2 = m - 1 := by omega
    have h2 : m + 1 + 1 = m + 2 := by omega
    have h3 : m + 1 + 2 = m + 3 := by omega
    have h4 : m + 1 + 3 = m + 4 := by omega
    have hr2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    have hr3 : (m : ℝ) + 1 + 2 = (m : ℝ) + 3 := by ring
    have hr4 : (m : ℝ) + 1 + 3 = (m : ℝ) + 4 := by ring
    rw [hc_step, hm1, hm2]
    push_cast
    simp only [h2, h3, h4, hr2, hr3, hr4]
    linear_combination ih

theorem putnam_1972_b1 (S : ℝ → ℝ)
(hS : S = fun (x : ℝ) => ∑' n : ℕ, x^n * (x - 1)^(2*n) / (Nat.factorial n))
(p : ℕ → ℝ)
(hp : ∃ a : ℝ, a > 0 ∧ ∀ x ∈ ball 0 a, ∑' n : ℕ, (p n)*x^n = S x)
: ¬∃ n : ℕ, p n = 0 ∧ p (n + 1) = 0 ∧ p (n + 2) = 0 := by
  have hSexp : ∀ x : ℝ, S x = Real.exp (x * (x - 1) ^ 2) := by
    intro x
    rw [hS, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact tsum_congr fun n => by rw [mul_pow, ← pow_mul]
  obtain ⟨a, ha, hpa⟩ := hp
  have hS0 : S 0 = 1 := by rw [hSexp]; simp
  have hp0 : p 0 = 1 := by
    have h0mem : (0 : ℝ) ∈ ball (0 : ℝ) a := by simp [ha]
    have h0 := hpa 0 h0mem
    rw [hS0] at h0
    have htsum : ∑' n : ℕ, p n * (0 : ℝ) ^ n = p 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        simp [zero_pow hn]
    linarith
  let r : ℝ := a / 2
  have hr : 0 < r := by positivity
  have hr_mem : r ∈ ball (0 : ℝ) a := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr]
    dsimp only [r]
    linarith
  have hsumm_r : Summable (fun n : ℕ => p n * r ^ n) := by
    by_contra hns
    have hzero : ∑' n : ℕ, p n * r ^ n = 0 := tsum_eq_zero_of_not_summable hns
    have hpos : 0 < S r := by rw [hSexp]; exact Real.exp_pos _
    linarith [hpa r hr_mem]
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |p n * r ^ n| ≤ C := by
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hsumm_r.tendsto_atTop_zero 1 one_pos
    refine ⟨1 + ∑ n ∈ Finset.range N0, |p n * r ^ n|, by positivity, fun n => ?_⟩
    by_cases hn : n < N0
    · have hle : |p n * r ^ n| ≤ ∑ k ∈ Finset.range N0, |p k * r ^ k| :=
        Finset.single_le_sum (f := fun k => |p k * r ^ k|)
          (fun k _ => abs_nonneg _) (Finset.mem_range.mpr hn)
      linarith
    · have hlt := hN0 n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero] at hlt
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N0, |p k * r ^ k| :=
        Finset.sum_nonneg (fun k _ => abs_nonneg _)
      linarith
  obtain ⟨C, hCnn, hC⟩ := hbdd
  have htail_bound : ∀ N : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ r / 2 →
      |S x - ∑ n ∈ Finset.range (N + 1), p n * x ^ n| ≤
        (2 * C / r ^ (N + 1)) * x ^ (N + 1) := by
    intro N x hx0 hxr
    have hx_mem : x ∈ ball (0 : ℝ) a := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx0]
      dsimp only [r] at hxr
      linarith
    have hq_nn : 0 ≤ x / r := div_nonneg hx0 hr.le
    have hq_le : x / r ≤ 1 / 2 := by
      rw [div_le_iff₀ hr]
      linarith
    have hq_lt : x / r < 1 := by linarith
    have hterm : ∀ n : ℕ, ‖p n * x ^ n‖ ≤ C * (x / r) ^ n := by
      intro n
      rw [Real.norm_eq_abs]
      have hrew : p n * x ^ n = (p n * r ^ n) * (x / r) ^ n := by
        have hxr_eq : r ^ n * (x / r) ^ n = x ^ n := by
          rw [← mul_pow, mul_div_cancel₀ x hr.ne']
        calc p n * x ^ n = p n * (r ^ n * (x / r) ^ n) := by rw [hxr_eq]
          _ = (p n * r ^ n) * (x / r) ^ n := by ring
      rw [hrew, abs_mul, abs_of_nonneg (pow_nonneg hq_nn n)]
      exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg hq_nn n)
    have hsumm_geom : Summable (fun n : ℕ => C * (x / r) ^ n) :=
      (summable_geometric_of_lt_one hq_nn hq_lt).mul_left C
    have hsumm_x : Summable (fun n : ℕ => p n * x ^ n) :=
      Summable.of_norm_bounded hsumm_geom hterm
    have hsplit : ∑' n : ℕ, p n * x ^ n =
        (∑ n ∈ Finset.range (N + 1), p n * x ^ n) +
        ∑' k : ℕ, p (k + (N + 1)) * x ^ (k + (N + 1)) :=
      (hsumm_x.sum_add_tsum_nat_add (N + 1)).symm
    have hsub : S x - ∑ n ∈ Finset.range (N + 1), p n * x ^ n =
        ∑' k : ℕ, p (k + (N + 1)) * x ^ (k + (N + 1)) := by
      rw [← hpa x hx_mem, hsplit]
      ring
    rw [hsub]
    have hsumm_shift_norm : Summable (fun k : ℕ => ‖p (k + (N + 1)) * x ^ (k + (N + 1))‖) :=
      hsumm_x.norm.comp_injective (add_left_injective (N + 1))
    have hsumm_shift_geom : Summable (fun k : ℕ => C * (x / r) ^ (k + (N + 1))) :=
      hsumm_geom.comp_injective (add_left_injective (N + 1))
    have h1 : |∑' k : ℕ, p (k + (N + 1)) * x ^ (k + (N + 1))| ≤
        ∑' k : ℕ, ‖p (k + (N + 1)) * x ^ (k + (N + 1))‖ :=
      norm_tsum_le_tsum_norm hsumm_shift_norm
    have h2 : ∑' k : ℕ, ‖p (k + (N + 1)) * x ^ (k + (N + 1))‖ ≤
        ∑' k : ℕ, C * (x / r) ^ (k + (N + 1)) :=
      hsumm_shift_norm.tsum_le_tsum (fun k => hterm (k + (N + 1))) hsumm_shift_geom
    have h3 : ∑' k : ℕ, C * (x / r) ^ (k + (N + 1)) =
        C * (x / r) ^ (N + 1) * (1 - x / r)⁻¹ := by
      have hfactor : (fun k : ℕ => C * (x / r) ^ (k + (N + 1))) =
          (fun k : ℕ => (C * (x / r) ^ (N + 1)) * (x / r) ^ k) := by
        ext k; rw [pow_add]; ring
      rw [hfactor, tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt]
    have hinv : (1 - x / r)⁻¹ ≤ 2 := by
      have hpos : (0 : ℝ) < 1 - x / r := by linarith
      rw [inv_le_iff_one_le_mul₀ hpos]
      linarith
    have h4 : C * (x / r) ^ (N + 1) * (1 - x / r)⁻¹ ≤ (2 * C / r ^ (N + 1)) * x ^ (N + 1) := by
      have hnn : 0 ≤ C * (x / r) ^ (N + 1) := mul_nonneg hCnn (pow_nonneg hq_nn (N + 1))
      calc C * (x / r) ^ (N + 1) * (1 - x / r)⁻¹
          ≤ C * (x / r) ^ (N + 1) * 2 := mul_le_mul_of_nonneg_left hinv hnn
        _ = (2 * C / r ^ (N + 1)) * x ^ (N + 1) := by rw [div_pow]; ring
    linarith
  have hSderiv : ∀ t : ℝ, HasDerivAt S ((1 - 4 * t + 3 * t ^ 2) * S t) t := by
    intro t
    have hpoly : HasDerivAt (fun u : ℝ => u * (u - 1) ^ 2) (1 - 4 * t + 3 * t ^ 2) t := by
      have h1 : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
      have h2 : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have h3 : HasDerivAt (fun u : ℝ => (u - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t := h2.pow 2
      convert h1.mul h3 using 1
      ring
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (u * (u - 1) ^ 2))
        (Real.exp (t * (t - 1) ^ 2) * (1 - 4 * t + 3 * t ^ 2)) t := hpoly.exp
    have hfun : S = fun u : ℝ => Real.exp (u * (u - 1) ^ 2) := funext hSexp
    rw [hfun]
    convert hexp using 1
    ring
  have hc_zero : ∀ k : ℕ, putnam_1972_b1_coeff p (k + 3) = 0 := by
    intro k
    let N : ℕ := k + 3
    let δ : ℝ := min (r / 2) 1
    have hδ : 0 < δ := lt_min (by positivity) one_pos
    let P_N : ℝ → ℝ := fun x => ∑ n ∈ Finset.range (N + 1), p n * x ^ n
    let Q_N : ℝ → ℝ := fun x => 1 + ∑ n ∈ Finset.range (N + 1),
      p n * (x ^ (n + 1) / (n + 1 : ℝ) - 4 * x ^ (n + 2) / (n + 2 : ℝ) +
        3 * x ^ (n + 3) / (n + 3 : ℝ))
    let H : ℝ → ℝ := fun x => S x - Q_N x
    have hQderiv : ∀ t : ℝ, HasDerivAt Q_N ((1 - 4 * t + 3 * t ^ 2) * P_N t) t := by
      intro t
      have hterm : ∀ n : ℕ, HasDerivAt
          (fun u : ℝ => p n * (u ^ (n + 1) / (n + 1 : ℝ) -
            4 * u ^ (n + 2) / (n + 2 : ℝ) + 3 * u ^ (n + 3) / (n + 3 : ℝ)))
          (p n * ((1 - 4 * t + 3 * t ^ 2) * t ^ n)) t := by
        intro n
        have d1 : HasDerivAt (fun u : ℝ => u ^ (n + 1) / (n + 1 : ℝ)) (t ^ n) t := by
          have hd := (hasDerivAt_pow (n + 1) t).div_const (n + 1 : ℝ)
          convert hd using 1
          have hne : (n + 1 : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hne]
        have d2 : HasDerivAt (fun u : ℝ => 4 * u ^ (n + 2) / (n + 2 : ℝ)) (4 * t ^ (n + 1)) t := by
          have hd := ((hasDerivAt_pow (n + 2) t).const_mul 4).div_const (n + 2 : ℝ)
          convert hd using 1
          have hne : (n + 2 : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hne]
        have d3 : HasDerivAt (fun u : ℝ => 3 * u ^ (n + 3) / (n + 3 : ℝ)) (3 * t ^ (n + 2)) t := by
          have hd := ((hasDerivAt_pow (n + 3) t).const_mul 3).div_const (n + 3 : ℝ)
          convert hd using 1
          have hne : (n + 3 : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hne]
        have dcomb := ((d1.sub d2).add d3).const_mul (p n)
        convert dcomb using 1
        ring
      have hsum := (HasDerivAt.sum (u := Finset.range (N + 1)) fun n _ => hterm n).const_add 1
      convert hsum using 1
      · ext x
        simp [Q_N, Finset.sum_apply]
      · dsimp only [P_N]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
    have hHderiv : ∀ t : ℝ, HasDerivAt H ((1 - 4 * t + 3 * t ^ 2) * (S t - P_N t)) t := by
      intro t
      convert (hSderiv t).sub (hQderiv t) using 1
      ring
    have hH0 : H 0 = 0 := by
      dsimp only [H, Q_N]
      rw [hS0]
      simp
    let K : ℝ := 2 * C / r ^ (N + 1)
    have hKnn : 0 ≤ K := by positivity
    let A1 : ℝ := (p N - 4 * p (N - 1) + 3 * p (N - 2)) / (N + 1 : ℝ)
    let A2 : ℝ := (-4 * p N + 3 * p (N - 1)) / (N + 2 : ℝ)
    let A3 : ℝ := (3 * p N) / (N + 3 : ℝ)
    let M : ℝ := 9 * K + (|A1| + |A2| + |A3|)
    have hMnn : 0 ≤ M := by positivity
    apply putnam_1972_b1_poly_zero (putnam_1972_b1_coeff p) N δ M hδ hMnn _ (k + 3) le_rfl
    intro x hx0 hxδ
    have hxr : x ≤ r / 2 := hxδ.trans (min_le_left _ _)
    have hx1 : x ≤ 1 := hxδ.trans (min_le_right _ _)
    have hH_bound : |H x| ≤ 8 * K * x ^ (N + 1) := by
      have hcont : ContinuousOn H (Icc 0 x) :=
        fun t _ => (hHderiv t).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Ioo 0 x, HasDerivAt H ((1 - 4 * t + 3 * t ^ 2) * (S t - P_N t)) t :=
        fun t _ => hHderiv t
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H _ hx0 hcont hdiff
      have hξ0 : 0 ≤ ξ := hξ.1.le
      have hξx : ξ ≤ x := hξ.2.le
      have hξr : ξ ≤ r / 2 := hξx.trans hxr
      have hξ1 : ξ ≤ 1 := hξx.trans hx1
      have hHx : H x = (1 - 4 * ξ + 3 * ξ ^ 2) * (S ξ - P_N ξ) * x := by
        rw [hH0, sub_zero, sub_zero] at hslope
        have hxne : x ≠ 0 := hx0.ne'
        field_simp [hxne] at hslope ⊢
        linarith
      have hpoly_bd : |1 - 4 * ξ + 3 * ξ ^ 2| ≤ 8 := by
        rw [abs_le]
        constructor <;> nlinarith
      have hrem_bd : |S ξ - P_N ξ| ≤ K * x ^ (N + 1) := by
        calc |S ξ - P_N ξ| ≤ K * ξ ^ (N + 1) := htail_bound N ξ hξ0 hξr
          _ ≤ K * x ^ (N + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hξ0 hξx _) hKnn
      rw [hHx, abs_mul, abs_mul, abs_of_pos hx0]
      calc |1 - 4 * ξ + 3 * ξ ^ 2| * |S ξ - P_N ξ| * x
          ≤ 8 * (K * x ^ (N + 1)) * 1 := by
            have h1 : |1 - 4 * ξ + 3 * ξ ^ 2| * |S ξ - P_N ξ| ≤ 8 * (K * x ^ (N + 1)) :=
              mul_le_mul hpoly_bd hrem_bd (abs_nonneg _) (by norm_num)
            exact mul_le_mul h1 hx1 hx0.le (by positivity)
        _ = 8 * K * x ^ (N + 1) := by ring
    have hPQ_bound : |P_N x - Q_N x| ≤ 9 * K * x ^ (N + 1) := by
      have hident : P_N x - Q_N x = H x - (S x - P_N x) := by dsimp only [H]; ring
      rw [hident]
      have h1 := abs_sub (H x) (S x - P_N x)
      have h2 := htail_bound N x hx0.le hxr
      linarith
    have hpi := putnam_1972_b1_poly_ident p N (by omega) x
    have htail_poly : |A1 * x ^ (N + 1) + A2 * x ^ (N + 2) + A3 * x ^ (N + 3)| ≤
        (|A1| + |A2| + |A3|) * x ^ (N + 1) := by
      have hxp1 : x ^ (N + 2) ≤ x ^ (N + 1) :=
        pow_le_pow_of_le_one hx0.le hx1 (by omega)
      have hxp2 : x ^ (N + 3) ≤ x ^ (N + 1) :=
        pow_le_pow_of_le_one hx0.le hx1 (by omega)
      have hnn1 : 0 ≤ x ^ (N + 1) := pow_nonneg hx0.le _
      have hnn2 : 0 ≤ x ^ (N + 2) := pow_nonneg hx0.le _
      have hnn3 : 0 ≤ x ^ (N + 3) := pow_nonneg hx0.le _
      have h1 := abs_add_le (A1 * x ^ (N + 1) + A2 * x ^ (N + 2)) (A3 * x ^ (N + 3))
      have h2 := abs_add_le (A1 * x ^ (N + 1)) (A2 * x ^ (N + 2))
      rw [abs_mul, abs_of_nonneg hnn1] at h2
      rw [abs_mul, abs_of_nonneg hnn2] at h2
      rw [abs_mul, abs_of_nonneg hnn3] at h1
      have ha2 : |A2| * x ^ (N + 2) ≤ |A2| * x ^ (N + 1) :=
        mul_le_mul_of_nonneg_left hxp1 (abs_nonneg _)
      have ha3 : |A3| * x ^ (N + 3) ≤ |A3| * x ^ (N + 1) :=
        mul_le_mul_of_nonneg_left hxp2 (abs_nonneg _)
      linarith
    have hsum_eq : ∑ j ∈ Finset.range (N + 1), putnam_1972_b1_coeff p j * x ^ j =
        (P_N x - Q_N x) + (A1 * x ^ (N + 1) + A2 * x ^ (N + 2) + A3 * x ^ (N + 3)) := by
      dsimp only [P_N, Q_N, A1, A2, A3]
      linarith
    rw [hsum_eq]
    have htri := abs_add_le (P_N x - Q_N x)
      (A1 * x ^ (N + 1) + A2 * x ^ (N + 2) + A3 * x ^ (N + 3))
    dsimp only [M]
    linarith
  rintro ⟨n, hn⟩
  induction n with
  | zero =>
    linarith [hn.1, hp0]
  | succ m ih =>
    apply ih
    refine ⟨?_, hn.1, hn.2.1⟩
    have hcm : p (m + 3) - (p (m + 2) - 4 * p (m + 1) + 3 * p m) / (m + 3 : ℝ) = 0 := hc_zero m
    have hden : (m + 3 : ℝ) ≠ 0 := by positivity
    have hmul : p (m + 2) - 4 * p (m + 1) + 3 * p m = (m + 3 : ℝ) * p (m + 3) := by
      have : p (m + 3) = (p (m + 2) - 4 * p (m + 1) + 3 * p m) / (m + 3 : ℝ) := by linarith
      rw [this]
      field_simp [hden]
    have h1 : p (m + 1) = 0 := hn.1
    have h2 : p (m + 2) = 0 := hn.2.1
    have h3 : p (m + 3) = 0 := hn.2.2
    rw [h1, h2, h3] at hmul
    linarith
