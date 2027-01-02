import Mathlib

open Nat Set Topology Filter

private lemma log_one_sub_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.log (1 - t) < -t - t ^ 2 / 2 - t ^ 3 / 3 := by
  let g : ℝ → ℝ := fun u => Real.log (1 - u) + u + u ^ 2 / 2 + u ^ 3 / 3
  have hg_cont : ContinuousOn g (Icc 0 t) := by
    refine (((continuousOn_const.sub continuousOn_id).log ?_).add continuousOn_id).add
      ((continuousOn_id.pow 2).div_const 2) |>.add ((continuousOn_id.pow 3).div_const 3)
    intro u hu
    change 1 - u ≠ 0
    linarith [hu.2]
  have hg_deriv : ∀ u ∈ Ioo 0 t, HasDerivAt g (-u ^ 3 / (1 - u)) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := by
      have h := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log h1u
      simpa using h
    have hd2 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
    have hd3 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
      have h := ((hasDerivAt_pow 2 u).div_const 2)
      convert h using 1
      ring
    have hd4 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (u ^ 2) u := by
      have h := ((hasDerivAt_pow 3 u).div_const 3)
      convert h using 1
      ring
    have hsum := ((hd1.add hd2).add hd3).add hd4
    convert hsum using 1
    field_simp [h1u]
    ring
  have hanti : StrictAntiOn g (Icc 0 t) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 t) hg_cont ?_
    intro u hu
    rw [interior_Icc] at hu
    rw [(hg_deriv u hu).deriv]
    have hu_pos : 0 < u := hu.1
    have h1u_pos : 0 < 1 - u := by linarith [hu.2]
    have hnum_neg : -u ^ 3 < 0 := by nlinarith [sq_pos_of_pos hu_pos]
    exact div_neg_of_neg_of_pos hnum_neg h1u_pos
  have hlt : g t < g 0 := hanti ⟨le_rfl, le_of_lt ht0⟩ ⟨le_of_lt ht0, le_rfl⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hlt
  dsimp only [g] at hlt
  linarith

theorem putnam_2002_b3 (e : ℝ)
(he : e = Real.exp 1)
(f : ℤ → ℝ)
(hf : f = fun n : ℤ => 1/e - (1 - 1/n)^n)
: ∀ n : ℤ, n > 1 → 1/(2*n*e) < f n ∧ f n < 1/(n*e) := by
  intro n hn
  rw [hf, he]
  dsimp only
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h1sub_pos : (0 : ℝ) < 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    linarith
  have hzpow_eq : (1 - 1 / (n : ℝ)) ^ n = Real.exp ((n : ℝ) * Real.log (1 - 1 / (n : ℝ))) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos h1sub_pos, mul_comm]
  have he_mul : Real.exp 1 * (1 - 1 / (n : ℝ)) ^ n =
      Real.exp (1 + (n : ℝ) * Real.log (1 - 1 / (n : ℝ))) := by
    rw [hzpow_eq, ← Real.exp_add]
  constructor
  · -- Lower bound: 1 / (2 * n * e) < 1 / e - (1 - 1 / n)^n
    have hlog_lt : Real.log (1 - 1 / (n : ℝ)) <
        -(1 / (n : ℝ)) - (1 / (n : ℝ)) ^ 2 / 2 - (1 / (n : ℝ)) ^ 3 / 3 :=
      log_one_sub_lt (div_pos one_pos hn_pos) ((div_lt_one hn_pos).mpr (by linarith))
    have hstep1 : 1 + (n : ℝ) * Real.log (1 - 1 / (n : ℝ)) <
        -1 / (2 * (n : ℝ)) - 1 / (3 * (n : ℝ) ^ 2) := by
      have hmul := mul_lt_mul_of_pos_left hlog_lt hn_pos
      have hsimp : (n : ℝ) * (-(1 / (n : ℝ)) - (1 / (n : ℝ)) ^ 2 / 2 - (1 / (n : ℝ)) ^ 3 / 3) =
          -1 - 1 / (2 * (n : ℝ)) - 1 / (3 * (n : ℝ) ^ 2) := by
        field_simp [ne_of_gt hn_pos]
      linarith [show -1 / (2 * (n : ℝ)) = -(1 / (2 * (n : ℝ))) by ring]
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
    have h12n_pos : (0 : ℝ) < 1 - 1 / (2 * (n : ℝ)) := by
      have : 1 / (2 * (n : ℝ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hlog_ge : -1 / (2 * (n : ℝ) - 1) ≤ Real.log (1 - 1 / (2 * (n : ℝ))) := by
      have hinv_pos : (0 : ℝ) < (1 - 1 / (2 * (n : ℝ)))⁻¹ := inv_pos.mpr h12n_pos
      have hle := Real.log_le_sub_one_of_pos hinv_pos
      rw [Real.log_inv] at hle
      have hcalc : (1 - 1 / (2 * (n : ℝ)))⁻¹ - 1 = 1 / (2 * (n : ℝ) - 1) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt h2n1_pos]
        ring
      linarith [show -1 / (2 * (n : ℝ) - 1) = -(1 / (2 * (n : ℝ) - 1)) by ring]
    have hrat_le : -1 / (2 * (n : ℝ)) - 1 / (3 * (n : ℝ) ^ 2) ≤ -1 / (2 * (n : ℝ) - 1) := by
      have hdiff : -1 / (2 * (n : ℝ) - 1) - (-1 / (2 * (n : ℝ)) - 1 / (3 * (n : ℝ) ^ 2)) =
          ((n : ℝ) - 2) / (6 * (n : ℝ) ^ 2 * (2 * (n : ℝ) - 1)) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt h2n1_pos]
        ring
      have hnn : (0 : ℝ) ≤ ((n : ℝ) - 2) / (6 * (n : ℝ) ^ 2 * (2 * (n : ℝ) - 1)) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hexp_lt : Real.exp 1 * (1 - 1 / (n : ℝ)) ^ n < 1 - 1 / (2 * (n : ℝ)) := by
      rw [he_mul, ← Real.exp_log h12n_pos]
      exact Real.exp_strictMono (lt_of_lt_of_le hstep1 (le_trans hrat_le hlog_ge))
    have hdiv := div_lt_div_of_pos_right hexp_lt he_pos
    rw [mul_div_cancel_left₀ _ (ne_of_gt he_pos)] at hdiv
    have hrhs : (1 - 1 / (2 * (n : ℝ))) / Real.exp 1 =
        1 / Real.exp 1 - 1 / (2 * (n : ℝ) * Real.exp 1) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt he_pos]
    linarith
  · -- Upper bound: 1 / e - (1 - 1 / n)^n < 1 / (n * e)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hinv_pos : (0 : ℝ) < (1 - 1 / (n : ℝ))⁻¹ := inv_pos.mpr h1sub_pos
    have hinv_ne1 : (1 - 1 / (n : ℝ))⁻¹ ≠ 1 := by
      intro h
      have h1 : 1 - 1 / (n : ℝ) = 1 := inv_eq_one.mp h
      have : 1 / (n : ℝ) = 0 := by linarith
      exact (ne_of_gt (div_pos one_pos hn_pos)) this
    have hlog_inv_lt : Real.log ((1 - 1 / (n : ℝ))⁻¹) < 1 / ((n : ℝ) - 1) := by
      have hlt := Real.log_lt_sub_one_of_pos hinv_pos hinv_ne1
      have hcalc : (1 - 1 / (n : ℝ))⁻¹ - 1 = 1 / ((n : ℝ) - 1) := by
        field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
        ring
      linarith
    rw [Real.log_inv] at hlog_inv_lt
    have hlog_gt : -1 < ((n : ℝ) - 1) * Real.log (1 - 1 / (n : ℝ)) := by
      have h1 : -(1 / ((n : ℝ) - 1)) < Real.log (1 - 1 / (n : ℝ)) := by linarith
      have hmul := mul_lt_mul_of_pos_left h1 hn1_pos
      have hsimp : ((n : ℝ) - 1) * -(1 / ((n : ℝ) - 1)) = -1 := by
        field_simp [ne_of_gt hn1_pos]
      linarith
    have hexp_gt : 1 - 1 / (n : ℝ) < Real.exp 1 * (1 - 1 / (n : ℝ)) ^ n := by
      rw [he_mul]
      conv_lhs => rw [← Real.exp_log h1sub_pos]
      apply Real.exp_strictMono
      linarith [show ((n : ℝ) - 1) * Real.log (1 - 1 / (n : ℝ)) =
        (n : ℝ) * Real.log (1 - 1 / (n : ℝ)) - Real.log (1 - 1 / (n : ℝ)) by ring]
    have hdiv := div_lt_div_of_pos_right hexp_gt he_pos
    rw [mul_div_cancel_left₀ _ (ne_of_gt he_pos)] at hdiv
    have hlhs : (1 - 1 / (n : ℝ)) / Real.exp 1 = 1 / Real.exp 1 - 1 / ((n : ℝ) * Real.exp 1) := by
      field_simp [ne_of_gt hn_pos, ne_of_gt he_pos]
    linarith
