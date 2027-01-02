import Mathlib

open Filter Topology Nat

theorem putnam_1990_b2 (x z : ℝ)
(P : ℕ → ℝ)
(xlt1 : |x| < 1)
(zgt1 : |z| > 1)
(hP : ∀ j ≥ 1, P j = (∏ i : Fin j, (1 - z * x ^ (i : ℕ))) / (∏ i : Set.Icc 1 j, (z - x ^ (i : ℕ))))
: 1 + (∑' j : Set.Ici 1, (1 + x ^ (j : ℕ)) * P j) = 0 := by
  have hx_pow_lt1 : ∀ i : ℕ, 1 ≤ i → |x ^ i| < 1 := by
    intro i hi
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) xlt1 (by omega)
  have hden_ne : ∀ i : ℕ, 1 ≤ i → z - x ^ i ≠ 0 := by
    intro i hi h0
    have hzx : z = x ^ i := sub_eq_zero.mp h0
    have h1 := hx_pow_lt1 i hi
    rw [← hzx] at h1
    linarith
  let Q : ℕ → ℝ := fun n => ∏ k ∈ Finset.range n, ((1 - z * x ^ (k + 1)) / (z - x ^ (k + 1)))
  have hP_eq : ∀ n : ℕ, P (n + 1) = Q n * ((1 - z) / (z - x ^ (n + 1))) := by
    intro n
    rw [hP (n + 1) (by omega)]
    have hnum : (∏ i : Fin (n + 1), (1 - z * x ^ (i : ℕ))) =
        (1 - z) * ∏ k ∈ Finset.range n, (1 - z * x ^ (k + 1)) := by
      rw [Fin.prod_univ_eq_prod_range (fun i => 1 - z * x ^ i) (n + 1), Finset.prod_range_succ']
      simp [mul_comm]
    let e : Fin (n + 1) ≃ Set.Icc (1 : ℕ) (n + 1) :=
      { toFun := fun k => ⟨k.val + 1, ⟨by omega, by omega⟩⟩
        invFun := fun i => ⟨i.1 - 1, by have h1 : 1 ≤ i.1 := i.2.1; have h2 : i.1 ≤ n + 1 := i.2.2; omega⟩
        left_inv := fun k => Fin.ext (by simp)
        right_inv := fun i => Subtype.ext (by have := i.2.1; dsimp only; omega) }
    have hden : (∏ i : Set.Icc (1 : ℕ) (n + 1), (z - x ^ (i : ℕ))) =
        (∏ k ∈ Finset.range n, (z - x ^ (k + 1))) * (z - x ^ (n + 1)) := by
      rw [← Fintype.prod_equiv e (fun k => z - x ^ (k.val + 1)) (fun i => z - x ^ (i : ℕ)) (fun _ => rfl)]
      rw [Fin.prod_univ_eq_prod_range (fun k => z - x ^ (k + 1)) (n + 1), Finset.prod_range_succ]
    rw [hnum, hden]
    have hQ : Q n = (∏ k ∈ Finset.range n, (1 - z * x ^ (k + 1))) /
        (∏ k ∈ Finset.range n, (z - x ^ (k + 1))) := by
      dsimp only [Q]
      exact Finset.prod_div_distrib _ _
    rw [hQ, mul_div_mul_comm]
    ring
  let f : ℕ → ℝ := fun k => (1 + x ^ (k + 1)) * P (k + 1)
  have htele : ∀ n : ℕ, 1 + ∑ k ∈ Finset.range n, f k = Q n := by
    intro n
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      dsimp only [f]
      rw [hP_eq n]
      have hne : z - x ^ (n + 1) ≠ 0 := hden_ne (n + 1) (by omega)
      have hQsucc : Q (n + 1) = Q n * ((1 - z * x ^ (n + 1)) / (z - x ^ (n + 1))) := by
        dsimp only [Q]; exact Finset.prod_range_succ _ n
      rw [hQsucc]
      field_simp [hne]
      ring
  -- Show Q n → 0 and f is absolutely summable using ratio limit 1 / |z| < 1
  have hz_pos : 0 < |z| := by linarith
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, abs_zero] at zgt1; linarith
  set r : ℝ := (1 + 1 / |z|) / 2
  have hr_gt : 1 / |z| < r := by
    dsimp only [r]
    have h1 : 1 / |z| < 1 := (div_lt_one hz_pos).mpr zgt1
    linarith
  have hr_lt : r < 1 := by
    dsimp only [r]
    have h1 : 1 / |z| < 1 := (div_lt_one hz_pos).mpr zgt1
    linarith
  have hr_pos : 0 < r := by
    have : 0 < 1 / |z| := div_pos one_pos hz_pos
    linarith
  have hx_tendsto : Tendsto (fun k : ℕ => x ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one xlt1).comp (tendsto_add_atTop_nat 1)
  have hratio_tendsto : Tendsto (fun k : ℕ => |(1 - z * x ^ (k + 1)) / (z - x ^ (k + 1))|) atTop (𝓝 (1 / |z|)) := by
    have h1 : Tendsto (fun k : ℕ => (1 - z * x ^ (k + 1)) / (z - x ^ (k + 1))) atTop (𝓝 (1 / z)) := by
      have hnum : Tendsto (fun k : ℕ => 1 - z * x ^ (k + 1)) atTop (𝓝 (1 - z * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hx_tendsto)
      have hden : Tendsto (fun k : ℕ => z - x ^ (k + 1)) atTop (𝓝 (z - 0)) :=
        tendsto_const_nhds.sub hx_tendsto
      simpa using hnum.div hden (by simpa using hz_ne)
    simpa [abs_div, abs_one] using h1.abs
  have hev : ∀ᶠ k in atTop, |(1 - z * x ^ (k + 1)) / (z - x ^ (k + 1))| < r :=
    hratio_tendsto.eventually (Iio_mem_nhds hr_gt)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hQ_bound : ∀ d : ℕ, |Q (N + d)| ≤ |Q N| * r ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hsucc : Q (N + (d + 1)) = Q (N + d) * ((1 - z * x ^ (N + d + 1)) / (z - x ^ (N + d + 1))) := by
        rw [show N + (d + 1) = (N + d) + 1 by omega]
        dsimp only [Q]
        exact Finset.prod_range_succ _ (N + d)
      rw [hsucc, abs_mul, pow_succ]
      have hstep : |(1 - z * x ^ (N + d + 1)) / (z - x ^ (N + d + 1))| ≤ r :=
        le_of_lt (hN (N + d) (by omega))
      calc |Q (N + d)| * |(1 - z * x ^ (N + d + 1)) / (z - x ^ (N + d + 1))|
          ≤ (|Q N| * r ^ d) * r := mul_le_mul ih hstep (abs_nonneg _) (by positivity)
        _ = |Q N| * (r ^ d * r) := by ring
  have hQ_tendsto : Tendsto Q atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat N]
    refine squeeze_zero_norm (a := fun d => |Q N| * r ^ d) (fun d => ?_) ?_
    · rw [Real.norm_eq_abs, add_comm]
      exact hQ_bound d
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul |Q N|
  have hf_norm_summable : Summable (fun k : ℕ => ‖f k‖) := by
    let C : ℝ := 2 * (|1 - z| / (|z| - 1)) * (|Q N| / r ^ N)
    have hgeom : Summable (fun k : ℕ => C * r ^ k) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left C
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg (f (k + N))) (fun k => ?_)
      ((summable_nat_add_iff N).mpr hgeom)
    rw [add_comm k N]
    have hden_lb : |z| - 1 ≤ |z - x ^ (N + k + 1)| := by
      have htri := abs_sub_abs_le_abs_sub z (x ^ (N + k + 1))
      have hlt := hx_pow_lt1 (N + k + 1) (by omega)
      linarith
    have h1x_ub : |1 + x ^ (N + k + 1)| ≤ 2 := by
      have htri := abs_add_le 1 (x ^ (N + k + 1))
      have hlt := hx_pow_lt1 (N + k + 1) (by omega)
      rw [abs_one] at htri
      linarith
    have hdiv_ub : |(1 - z) / (z - x ^ (N + k + 1))| ≤ |1 - z| / (|z| - 1) := by
      rw [abs_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hden_lb
    have hfk : ‖f (N + k)‖ = |1 + x ^ (N + k + 1)| * |Q (N + k)| * |(1 - z) / (z - x ^ (N + k + 1))| := by
      dsimp only [f]
      rw [Real.norm_eq_abs, hP_eq (N + k), abs_mul, abs_mul, mul_assoc]
    rw [hfk]
    have h1 : |1 + x ^ (N + k + 1)| * |Q (N + k)| ≤ 2 * (|Q N| * r ^ k) :=
      mul_le_mul h1x_ub (hQ_bound k) (abs_nonneg _) (by norm_num)
    have h2 : |1 + x ^ (N + k + 1)| * |Q (N + k)| * |(1 - z) / (z - x ^ (N + k + 1))| ≤
        2 * (|Q N| * r ^ k) * (|1 - z| / (|z| - 1)) :=
      mul_le_mul h1 hdiv_ub (abs_nonneg _) (by positivity)
    have hrN : r ^ (N + k) = r ^ N * r ^ k := pow_add r N k
    have hCeq : C * r ^ (N + k) = 2 * (|Q N| * r ^ k) * (|1 - z| / (|z| - 1)) := by
      dsimp only [C]
      rw [hrN]
      have hrN_ne : r ^ N ≠ 0 := pow_ne_zero N hr_pos.ne'
      field_simp [hrN_ne]
    linarith
  have hf_hasSum : HasSum f (-1) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hf_norm_summable]
    have hsum_eq : (fun n => ∑ k ∈ Finset.range n, f k) = fun n => Q n - 1 := by
      funext n; linarith [htele n]
    rw [hsum_eq]
    simpa using hQ_tendsto.sub tendsto_const_nhds
  let eIci : ℕ ≃ Set.Ici (1 : ℕ) :=
    { toFun := fun k => ⟨k + 1, by simp⟩
      invFun := fun j => j.1 - 1
      left_inv := fun k => by simp
      right_inv := fun j => Subtype.ext (by have : 1 ≤ j.1 := j.2; dsimp only; omega) }
  have htsum : (∑' j : Set.Ici (1 : ℕ), (1 + x ^ (j : ℕ)) * P j) = -1 := by
    have hsum' : HasSum (fun j : Set.Ici (1 : ℕ) => (1 + x ^ (j : ℕ)) * P j) (-1) :=
      (eIci.hasSum_iff).mp hf_hasSum
    exact hsum'.tsum_eq
  rw [htsum]
  ring
