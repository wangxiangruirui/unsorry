import Mathlib

open Topology Filter Set Polynomial Function
noncomputable abbrev putnam_1981_b2_solution : ℝ := 12 - 8 * Real.sqrt 2

theorem putnam_1981_b2 (P : ℝ × ℝ × ℝ → Prop)
    (hP : P = fun (r, s, t) => 1 ≤ r ∧ r ≤ s ∧ s ≤ t ∧ t ≤ 4)
    (f : ℝ × ℝ × ℝ → ℝ)
    (hf : f = fun (r, s, t) => (r - 1)^2 + (s/r - 1)^2 + (t/s - 1)^2 + (4/t - 1)^2) :
    IsLeast {y | ∃ r s t, P (r, s, t) ∧ f (r, s, t) = y} putnam_1981_b2_solution := by
  subst hP hf
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨⟨Real.sqrt 2, 2, 2 * Real.sqrt 2, ?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  · have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
    change (Real.sqrt 2 - 1) ^ 2 + (2 / Real.sqrt 2 - 1) ^ 2 +
      (2 * Real.sqrt 2 / 2 - 1) ^ 2 + (4 / (2 * Real.sqrt 2) - 1) ^ 2 = 12 - 8 * Real.sqrt 2
    field_simp [hs2_ne]
    nlinarith [hsq2]
  · rintro y ⟨r, s, t, ⟨hr, hrs, hst, ht⟩, rfl⟩
    set a := r
    set b := s / r
    set c := t / s
    set d := 4 / t
    have ha : 0 ≤ a := by linarith
    have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
    have hc : 0 ≤ c := div_nonneg (by linarith) (by linarith)
    have hd : 0 ≤ d := div_nonneg (by norm_num) (by linarith)
    have hprod : a * b * c * d = 4 := by
      have hr0 : r ≠ 0 := by linarith
      have hs0 : s ≠ 0 := by linarith
      have ht0 : t ≠ 0 := by linarith
      dsimp only [a, b, c, d]
      field_simp [hr0, hs0, ht0]
    set u := Real.sqrt a
    set v := Real.sqrt b
    set w := Real.sqrt c
    set z := Real.sqrt d
    have hu : 0 ≤ u := Real.sqrt_nonneg a
    have hv : 0 ≤ v := Real.sqrt_nonneg b
    have hw : 0 ≤ w := Real.sqrt_nonneg c
    have hz : 0 ≤ z := Real.sqrt_nonneg d
    have huvwz_sq : (u * v * w * z) ^ 2 = 4 := by
      calc
        (u * v * w * z) ^ 2 = u ^ 2 * v ^ 2 * w ^ 2 * z ^ 2 := by ring
        _ = a * b * c * d := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd]
        _ = 4 := hprod
    have huvwz : u * v * w * z = 2 := by
      have hnn : 0 ≤ u * v * w * z := by positivity
      nlinarith
    have hsqrt_uvwz : Real.sqrt (u * v) * Real.sqrt (w * z) = Real.sqrt 2 := by
      rw [← Real.sqrt_mul (mul_nonneg hu hv)]
      have heq : u * v * (w * z) = 2 := by linarith [huvwz]
      rw [heq]
    have hsum_ge : 4 * Real.sqrt 2 ≤ a + b + c + d := by
      have h1 : 0 ≤ (u - v) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (w - z) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ (Real.sqrt (u * v) - Real.sqrt (w * z)) ^ 2 := sq_nonneg _
      have h3' : 2 * Real.sqrt 2 ≤ u * v + w * z := by
        have hsq_uv : Real.sqrt (u * v) ^ 2 = u * v := Real.sq_sqrt (mul_nonneg hu hv)
        have hsq_wz : Real.sqrt (w * z) ^ 2 = w * z := Real.sq_sqrt (mul_nonneg hw hz)
        nlinarith [h3, hsq_uv, hsq_wz, hsqrt_uvwz]
      have hua : u ^ 2 = a := Real.sq_sqrt ha
      have hvb : v ^ 2 = b := Real.sq_sqrt hb
      have hwc : w ^ 2 = c := Real.sq_sqrt hc
      have hzd : z ^ 2 = d := Real.sq_sqrt hd
      nlinarith [h1, h2, h3', hua, hvb, hwc, hzd]
    have hcs : (a + b + c + d - 4) ^ 2 ≤
        4 * ((a - 1) ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2 + (d - 1) ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    have hsq_ineq : 4 * (12 - 8 * Real.sqrt 2) ≤ (a + b + c + d - 4) ^ 2 := by
      have h4s2 : 0 ≤ 4 * Real.sqrt 2 - 4 := by
        have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      have hsq_rhs : (4 * Real.sqrt 2 - 4) ^ 2 = 4 * (12 - 8 * Real.sqrt 2) := by
        calc (4 * Real.sqrt 2 - 4) ^ 2 = 16 * (Real.sqrt 2) ^ 2 - 32 * Real.sqrt 2 + 16 := by ring
          _ = 16 * 2 - 32 * Real.sqrt 2 + 16 := by rw [hsq2]
          _ = 4 * (12 - 8 * Real.sqrt 2) := by ring
      rw [← hsq_rhs]
      exact pow_le_pow_left₀ h4s2 (by linarith) 2
    change 12 - 8 * Real.sqrt 2 ≤ (a - 1) ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2 + (d - 1) ^ 2
    linarith
