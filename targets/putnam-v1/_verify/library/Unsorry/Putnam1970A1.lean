import Mathlib

open Metric Set EuclideanGeometry

private lemma pow_odd_re_zero {z : ℂ} (hre : z.re = 0) :
    ∀ k : ℕ, (z ^ (2 * k + 1)).re = 0 := by
  have hz : z = (z.im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hre]
    · simp
  have hz2 : z ^ 2 = (-(z.im ^ 2) : ℝ) := by
    rw [hz]
    ring_nf
    simp [Complex.I_sq]
  intro k
  induction k with
  | zero => simpa using hre
  | succ k ih =>
    have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [hexp, pow_add, hz2, Complex.mul_re, ih, Complex.ofReal_im]
    ring

theorem putnam_1970_a1 (a b : ℝ)
(ha : a > 0)
(hb : b > 0)
(f : ℝ → ℝ)
(f_def : f = fun x : ℝ => Real.exp (a*x) * Real.cos (b*x))
(p : ℕ → ℝ)
(hp : ∃ c : ℝ, c > 0 ∧ ∀ x ∈ ball 0 c, ∑' n : ℕ, (p n)*x^n = f x)
(S : Set ℕ)
(S_def : S = {n : ℕ | p n = 0})
: S = ∅ ∨ ¬Finite S := by
  have _ := ha
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  let q : ℕ → ℝ := fun n => (z ^ n).re / (n.factorial : ℝ)
  have hf_hasSum : ∀ x : ℝ, HasSum (fun n : ℕ => q n * x ^ n) (f x) := by
    intro x
    have hexp_hasSum : HasSum (fun n : ℕ => (z * (x : ℂ)) ^ n / (n.factorial : ℂ))
        (Complex.exp (z * (x : ℂ))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (z * (x : ℂ))
    have hre_hasSum := Complex.reCLM.hasSum hexp_hasSum
    have hterm : ∀ n : ℕ, Complex.reCLM ((z * (x : ℂ)) ^ n / (n.factorial : ℂ)) = q n * x ^ n := by
      intro n
      change ((z * (x : ℂ)) ^ n / (n.factorial : ℂ)).re = (z ^ n).re / (n.factorial : ℝ) * x ^ n
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, div_eq_mul_inv,
        ← Complex.ofReal_inv, mul_assoc, ← Complex.ofReal_mul, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, div_eq_mul_inv]
      ring
    have hval : Complex.reCLM (Complex.exp (z * (x : ℂ))) = f x := by
      change (Complex.exp (z * (x : ℂ))).re = f x
      have hzx : z * (x : ℂ) = ((a * x : ℝ) : ℂ) + ((b * x : ℝ) : ℂ) * Complex.I := by
        dsimp only [z]
        push_cast
        ring
      rw [hzx, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, f_def]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    simpa only [hterm, hval] using hre_hasSum
  obtain ⟨c, hc_pos, hc_eq⟩ := hp
  let x₀ : ℝ := min (c / 2) (Real.pi / (4 * b))
  have hx₀_pos : 0 < x₀ := lt_min (by linarith) (by positivity)
  have hx₀_lt_c : x₀ < c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hx₀_mem : x₀ ∈ ball (0 : ℝ) c := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
    exact hx₀_lt_c
  have hbx₀_le : b * x₀ ≤ Real.pi / 4 := by
    have h1 : x₀ ≤ Real.pi / (4 * b) := min_le_right _ _
    have h2 : b * x₀ ≤ b * (Real.pi / (4 * b)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hb)
    have h3 : b * (Real.pi / (4 * b)) = Real.pi / 4 := by
      field_simp [ne_of_gt hb]
    linarith
  have hfx₀_pos : 0 < f x₀ := by
    rw [f_def]
    apply mul_pos (Real.exp_pos _)
    apply Real.cos_pos_of_mem_Ioo
    have hpi : 0 < Real.pi := Real.pi_pos
    constructor <;> nlinarith
  have hp_summable_x₀ : Summable (fun n : ℕ => p n * x₀ ^ n) := by
    by_contra hns
    have hzero := tsum_eq_zero_of_not_summable hns
    rw [hc_eq x₀ hx₀_mem] at hzero
    linarith
  have hq_summable_x₀ : Summable (fun n : ℕ => q n * x₀ ^ n) := (hf_hasSum x₀).summable
  have hdiff_summable_x₀ : Summable (fun n : ℕ => (p n - q n) * x₀ ^ n) := by
    have := hp_summable_x₀.sub hq_summable_x₀
    simpa [sub_mul] using this
  have hbound_p : ∃ M > 0, ∀ k : ℕ, |p k * x₀ ^ k| ≤ M := by
    have h0 := hp_summable_x₀.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 1 zero_lt_one
    refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun k => |p k * x₀ ^ k|)),
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro k
    by_cases hk : k < N + 1
    · exact le_trans (Finset.le_sup' (fun j => |p j * x₀ ^ j|) (Finset.mem_range.mpr hk))
        (le_max_right _ _)
    · have h1 := hN k (by omega)
      rw [Real.dist_eq, sub_zero] at h1
      exact le_trans (le_of_lt h1) (le_max_left _ _)
  have hbound_diff : ∃ C > 0, ∀ k : ℕ, |(p k - q k) * x₀ ^ k| ≤ C := by
    have h0 := hdiff_summable_x₀.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 1 zero_lt_one
    refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun k => |(p k - q k) * x₀ ^ k|)),
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro k
    by_cases hk : k < N + 1
    · exact le_trans (Finset.le_sup' (fun j => |(p j - q j) * x₀ ^ j|) (Finset.mem_range.mpr hk))
        (le_max_right _ _)
    · have h1 := hN k (by omega)
      rw [Real.dist_eq, sub_zero] at h1
      exact le_trans (le_of_lt h1) (le_max_left _ _)
  obtain ⟨M, hM_pos, hM⟩ := hbound_p
  obtain ⟨C, hC_pos, hC⟩ := hbound_diff
  have hp_eq_q : ∀ n : ℕ, p n = q n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hsmall : ∀ x : ℝ, 0 < x → x ≤ x₀ / 2 → |p n - q n| ≤ (2 * C / x₀ ^ (n + 1)) * x := by
        intro x hx_pos hx_le
        have hx_lt_c : x < c := lt_of_le_of_lt hx_le (by linarith)
        have hx_mem : x ∈ ball (0 : ℝ) c := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
          exact hx_lt_c
        have hratio_le : x / x₀ ≤ 1 / 2 := by
          rw [div_le_iff₀ hx₀_pos]
          linarith
        have hratio_nn : 0 ≤ x / x₀ := div_nonneg (le_of_lt hx_pos) (le_of_lt hx₀_pos)
        have hp_sum_x : Summable (fun k : ℕ => p k * x ^ k) := by
          refine Summable.of_norm_bounded (g := fun k : ℕ => M * (1 / 2 : ℝ) ^ k)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M) ?_
          intro k
          rw [Real.norm_eq_abs]
          have hrew : p k * x ^ k = (p k * x₀ ^ k) * (x / x₀) ^ k := by
            rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero k (ne_of_gt hx₀_pos))]
          rw [hrew, abs_mul, abs_pow, abs_of_nonneg hratio_nn]
          exact mul_le_mul (hM k) (pow_le_pow_left₀ hratio_nn hratio_le k) (by positivity)
            (le_of_lt hM_pos)
        have hq_sum_x : Summable (fun k : ℕ => q k * x ^ k) := (hf_hasSum x).summable
        have hdiff_sum_x : Summable (fun k : ℕ => (p k - q k) * x ^ k) := by
          simpa [sub_mul] using hp_sum_x.sub hq_sum_x
        have htsum_zero : (∑' k : ℕ, (p k - q k) * x ^ k) = 0 := by
          have h1 : (∑' k : ℕ, (p k - q k) * x ^ k) =
              (∑' k : ℕ, p k * x ^ k) - (∑' k : ℕ, q k * x ^ k) := by
            simpa [sub_mul] using hp_sum_x.tsum_sub hq_sum_x
          rw [h1, hc_eq x hx_mem, (hf_hasSum x).tsum_eq, sub_self]
        have hsplit := hdiff_sum_x.sum_add_tsum_nat_add (n + 1)
        rw [htsum_zero] at hsplit
        have hprefix : (∑ k ∈ Finset.range (n + 1), (p k - q k) * x ^ k) = (p n - q n) * x ^ n := by
          rw [Finset.sum_range_succ]
          have h0 : (∑ k ∈ Finset.range n, (p k - q k) * x ^ k) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            rw [ih k (Finset.mem_range.mp hk), sub_self, zero_mul]
          rw [h0, zero_add]
        rw [hprefix] at hsplit
        have heq_neg : (p n - q n) * x ^ n =
            -(∑' j : ℕ, (p (j + (n + 1)) - q (j + (n + 1))) * x ^ (j + (n + 1))) := by
          linarith
        have hgeom_sum : Summable (fun j : ℕ => C * (x / x₀) ^ (n + 1) * (x / x₀) ^ j) :=
          (summable_geometric_of_lt_one hratio_nn (by linarith)).mul_left _
        have htail_bound : ∀ j : ℕ,
            ‖(p (j + (n + 1)) - q (j + (n + 1))) * x ^ (j + (n + 1))‖ ≤
              C * (x / x₀) ^ (n + 1) * (x / x₀) ^ j := by
          intro j
          rw [Real.norm_eq_abs]
          have hrew : (p (j + (n + 1)) - q (j + (n + 1))) * x ^ (j + (n + 1)) =
              ((p (j + (n + 1)) - q (j + (n + 1))) * x₀ ^ (j + (n + 1))) *
                (x / x₀) ^ (j + (n + 1)) := by
            rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hx₀_pos))]
          rw [hrew, abs_mul, abs_pow, abs_of_nonneg hratio_nn, pow_add (x / x₀),
            mul_comm ((x / x₀) ^ j), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hC (j + (n + 1))) (by positivity)) (by positivity)
        have htail_norm_sum : Summable (fun j : ℕ =>
            ‖(p (j + (n + 1)) - q (j + (n + 1))) * x ^ (j + (n + 1))‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail_bound hgeom_sum
        have habs_le : |(p n - q n) * x ^ n| ≤
            ∑' j : ℕ, C * (x / x₀) ^ (n + 1) * (x / x₀) ^ j := by
          rw [heq_neg, abs_neg, ← Real.norm_eq_abs]
          exact (norm_tsum_le_tsum_norm htail_norm_sum).trans
            (htail_norm_sum.tsum_le_tsum htail_bound hgeom_sum)
        have hgeom_val : (∑' j : ℕ, C * (x / x₀) ^ (n + 1) * (x / x₀) ^ j) =
            C * (x / x₀) ^ (n + 1) * (1 - x / x₀)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hratio_nn (by linarith)]
        have hinv_le : (1 - x / x₀)⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          linarith
        have habs_le2 : |p n - q n| * x ^ n ≤ 2 * C * (x / x₀) ^ (n + 1) := by
          rw [abs_mul, abs_pow, abs_of_pos hx_pos] at habs_le
          rw [hgeom_val] at habs_le
          have h1 : C * (x / x₀) ^ (n + 1) * (1 - x / x₀)⁻¹ ≤ C * (x / x₀) ^ (n + 1) * 2 :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
          linarith
        have hdiv : 2 * C * (x / x₀) ^ (n + 1) = (2 * C / x₀ ^ (n + 1)) * x * x ^ n := by
          rw [div_pow, pow_succ]
          field_simp [ne_of_gt hx₀_pos]
        rw [hdiv] at habs_le2
        exact le_of_mul_le_mul_right habs_le2 (pow_pos hx_pos n)
      by_contra hne
      have hpos : 0 < |p n - q n| := abs_pos.mpr (sub_ne_zero.mpr hne)
      let x := min (x₀ / 2) (|p n - q n| * x₀ ^ (n + 1) / (4 * C))
      have hx_pos : 0 < x := lt_min (by linarith) (by positivity)
      have hx_le : x ≤ x₀ / 2 := min_le_left _ _
      have h1 := hsmall x hx_pos hx_le
      have hx_le2 : x ≤ |p n - q n| * x₀ ^ (n + 1) / (4 * C) := min_le_right _ _
      have h2 : (2 * C / x₀ ^ (n + 1)) * x ≤ |p n - q n| / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hx_le2 (by positivity : (0 : ℝ) ≤ 2 * C / x₀ ^ (n + 1))
        have hsimp : (2 * C / x₀ ^ (n + 1)) * (|p n - q n| * x₀ ^ (n + 1) / (4 * C)) =
            |p n - q n| / 2 := by
          field_simp [ne_of_gt hC_pos, pow_ne_zero (n + 1) (ne_of_gt hx₀_pos)]
          ring
        linarith
      linarith
  by_cases hS : S = ∅
  · exact Or.inl hS
  · right
    have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hS
    obtain ⟨n₀, hn₀⟩ := hne
    have hp0 : p n₀ = 0 := by rwa [S_def, Set.mem_setOf_eq] at hn₀
    rw [hp_eq_q n₀] at hp0
    have hre0 : (z ^ n₀).re = 0 := by
      dsimp only [q] at hp0
      have hfac : (n₀.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n₀)
      exact (div_eq_zero_iff.mp hp0).resolve_right hfac
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have h0' : n₀ = 0 := by omega
      subst h0'
      simp at hre0
    have hmem : ∀ k : ℕ, (2 * k + 1) * n₀ ∈ S := by
      intro k
      rw [S_def, Set.mem_setOf_eq, hp_eq_q]
      dsimp only [q]
      have hpow : z ^ ((2 * k + 1) * n₀) = (z ^ n₀) ^ (2 * k + 1) := by
        rw [mul_comm, pow_mul]
      rw [hpow, pow_odd_re_zero hre0 k, zero_div]
    have hinj : Function.Injective (fun k : ℕ => (2 * k + 1) * n₀) := by
      intro k₁ k₂ hk
      have h1 : 2 * k₁ + 1 = 2 * k₂ + 1 := Nat.eq_of_mul_eq_mul_right hn₀_pos hk
      omega
    have hinf : S.Infinite := Set.infinite_of_injective_forall_mem hinj hmem
    exact fun hfin => hinf (Set.finite_coe_iff.mp hfin)
