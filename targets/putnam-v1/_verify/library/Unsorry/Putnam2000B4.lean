import Mathlib

open Topology Filter Nat Set Function

theorem putnam_2000_b4 (f : ℝ → ℝ)
(hfcont : Continuous f)
(hf : ∀ x, f (2 * x ^ 2 - 1) = 2 * x * f x)
: ∀ x, x ∈ Icc (-1) 1 → f x = 0 := by
  have hf_odd : ∀ x : ℝ, x ≠ 0 → f (-x) = -f x := by
    intro x hx
    have h1 := hf x
    have h2 := hf (-x)
    have heq : 2 * (-x) ^ 2 - 1 = 2 * x ^ 2 - 1 := by ring
    rw [heq] at h2
    have hmul : (2 * x) * (f x + f (-x)) = 0 := by linarith
    have h2x : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
    have hsum : f x + f (-x) = 0 := (mul_eq_zero.mp hmul).resolve_left h2x
    linarith
  have hf0 : f 0 = 0 := by
    let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hnu : Tendsto (fun n => -u n) atTop (𝓝 0) := by
      simpa using hu.neg
    have h1 : Tendsto (fun n => f (u n)) atTop (𝓝 (f 0)) :=
      (hfcont.continuousAt.tendsto).comp hu
    have h2 : Tendsto (fun n => f (-u n)) atTop (𝓝 (f 0)) :=
      (hfcont.continuousAt.tendsto).comp hnu
    have h3 : Tendsto (fun n => f (-u n)) atTop (𝓝 (-f 0)) := by
      have heq : (fun n => f (-u n)) = (fun n => -f (u n)) := by
        ext n
        exact hf_odd (u n) (by positivity)
      rw [heq]
      exact h1.neg
    have hfeq : f 0 = -f 0 := tendsto_nhds_unique h2 h3
    linarith
  have hf_cos : ∀ θ : ℝ, f (Real.cos (2 * θ)) = 2 * Real.cos θ * f (Real.cos θ) := by
    intro θ
    rw [Real.cos_two_mul]
    exact hf (Real.cos θ)
  have hf_dyadic : ∀ n : ℕ, ∀ k : ℤ, Odd k →
      f (Real.cos ((k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1))) = 0 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rcases hk with ⟨m, rfl⟩
      have hcos0 : Real.cos (((2 * m + 1 : ℤ) : ℝ) * Real.pi / (2 : ℝ) ^ (0 + 1)) = 0 := by
        rw [Real.cos_eq_zero_iff]
        refine ⟨m, ?_⟩
        push_cast
        ring
      rw [hcos0, hf0]
    | succ n ih =>
      intro k hk
      set θ : ℝ := (k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 2)
      have h2θ : 2 * θ = (k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1) := by
        dsimp only [θ]
        rw [pow_succ]
        ring
      have hdouble : 2 * Real.cos θ * f (Real.cos θ) = 0 := by
        rw [← hf_cos θ, h2θ]
        exact ih k hk
      have hcos_ne : Real.cos θ ≠ 0 := by
        intro h0
        rcases Real.cos_eq_zero_iff.mp h0 with ⟨m, hm⟩
        have hmul : ((2 * m + 1 : ℝ) * Real.pi / 2) * (2 : ℝ) ^ (n + 2) =
            ((k : ℝ) * Real.pi / (2 : ℝ) ^ (n + 2)) * (2 : ℝ) ^ (n + 2) := by
          have h1 : ((2 * m + 1 : ℝ) * Real.pi / 2) * (2 : ℝ) ^ (n + 2) =
              θ * (2 : ℝ) ^ (n + 2) := by rw [hm]
          exact h1
        have hpow_ne : ((2 : ℝ) ^ (n + 2)) ≠ 0 := by positivity
        rw [div_mul_cancel₀ _ hpow_ne] at hmul
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have hpow_split : (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) := by
          rw [pow_succ, mul_comm]
        rw [hpow_split] at hmul
        have hcancel : ((2 * m + 1 : ℝ) * (2 : ℝ) ^ (n + 1)) * Real.pi = (k : ℝ) * Real.pi := by
          linarith [show ((2 * m + 1 : ℝ) * Real.pi / 2) * (2 * (2 : ℝ) ^ (n + 1)) =
            ((2 * m + 1 : ℝ) * (2 : ℝ) ^ (n + 1)) * Real.pi by ring]
        have hreal : (2 * m + 1 : ℝ) * (2 : ℝ) ^ (n + 1) = (k : ℝ) :=
          mul_right_cancel₀ hpi_ne hcancel
        have hint : (2 * m + 1) * (2 : ℤ) ^ (n + 1) = k := by exact_mod_cast hreal
        have heven : Even k := by
          rw [← hint, pow_succ]
          refine ⟨(2 * m + 1) * (2 : ℤ) ^ n, ?_⟩
          ring
        rcases hk with ⟨r, hr⟩
        rcases heven with ⟨s, hs⟩
        omega
      have h2cos_ne : 2 * Real.cos θ ≠ 0 := mul_ne_zero two_ne_zero hcos_ne
      exact (mul_eq_zero.mp hdouble).resolve_left h2cos_ne
  intro x hx
  set θ : ℝ := Real.arccos x
  have hcosθ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  let k : ℕ → ℤ := fun n => 2 * ⌊(2 : ℝ) ^ n * θ / Real.pi⌋ + 1
  let θn : ℕ → ℝ := fun n => (k n : ℝ) * Real.pi / (2 : ℝ) ^ (n + 1)
  have hθn_tendsto : Tendsto θn atTop (𝓝 θ) := by
    have hbound : ∀ n : ℕ, |θn n - θ| ≤ Real.pi / (2 : ℝ) ^ (n + 1) := by
      intro n
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hfl1 : (⌊(2 : ℝ) ^ n * θ / Real.pi⌋ : ℝ) ≤ (2 : ℝ) ^ n * θ / Real.pi :=
        Int.floor_le _
      have hfl2 : (2 : ℝ) ^ n * θ / Real.pi < (⌊(2 : ℝ) ^ n * θ / Real.pi⌋ : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hdiff : θn n - θ =
          ((2 * (⌊(2 : ℝ) ^ n * θ / Real.pi⌋ : ℝ) + 1) - 2 * ((2 : ℝ) ^ n * θ / Real.pi)) *
          (Real.pi / (2 : ℝ) ^ (n + 1)) := by
        dsimp only [θn, k]
        push_cast
        rw [pow_succ]
        field_simp [ne_of_gt hpi_pos]
      rw [hdiff, abs_mul, abs_of_pos (div_pos hpi_pos hpow_pos)]
      have habs : |2 * (⌊(2 : ℝ) ^ n * θ / Real.pi⌋ : ℝ) + 1 -
          2 * ((2 : ℝ) ^ n * θ / Real.pi)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      calc |2 * (⌊(2 : ℝ) ^ n * θ / Real.pi⌋ : ℝ) + 1 - 2 * ((2 : ℝ) ^ n * θ / Real.pi)| *
            (Real.pi / (2 : ℝ) ^ (n + 1))
          ≤ 1 * (Real.pi / (2 : ℝ) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_right habs (le_of_lt (div_pos hpi_pos hpow_pos))
        _ = Real.pi / (2 : ℝ) ^ (n + 1) := one_mul _
    have hzero : Tendsto (fun n : ℕ => Real.pi / (2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      have h2 := h1.const_mul Real.pi
      rw [mul_zero] at h2
      refine h2.congr fun n => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases (Metric.tendsto_atTop.mp hzero) ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos Real.pi_pos (by positivity))] at h1
    exact lt_of_le_of_lt (hbound n) h1
  have hf_tendsto : Tendsto (fun n => f (Real.cos (θn n))) atTop (𝓝 (f x)) := by
    rw [← hcosθ]
    exact (hfcont.comp Real.continuous_cos).continuousAt.tendsto.comp hθn_tendsto
  have hf_zero : (fun n => f (Real.cos (θn n))) = fun _ => 0 := by
    ext n
    exact hf_dyadic n (k n) ⟨⌊(2 : ℝ) ^ n * θ / Real.pi⌋, rfl⟩
  rw [hf_zero] at hf_tendsto
  exact tendsto_nhds_unique hf_tendsto tendsto_const_nhds
