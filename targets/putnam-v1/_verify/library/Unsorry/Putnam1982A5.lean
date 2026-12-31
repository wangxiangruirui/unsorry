import Mathlib

private lemma putnam_1982_a5_aux (a b c d : ℤ)
    (hpos : a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0)
    (hac : a + c ≤ 1982)
    (hfrac : (a : ℝ) / b + (c : ℝ) / d < 1)
    (hdb : d ≤ b) :
    1 - (a : ℝ) / b - (c : ℝ) / d > 1 / 1983 ^ 3 := by
  obtain ⟨ha, hb, hc, hd⟩ := hpos
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdbR : (d : ℝ) ≤ b := by exact_mod_cast hdb
  have hacR : (a : ℝ) + c ≤ 1982 := by exact_mod_cast hac
  by_cases hd1983 : 1983 ≤ d
  · have hd1983R : (1983 : ℝ) ≤ d := by exact_mod_cast hd1983
    have hab : (a : ℝ) / b ≤ (a : ℝ) / d :=
      div_le_div_of_nonneg_left haR.le hdR hdbR
    have hsum : (a : ℝ) / b + (c : ℝ) / d ≤ 1982 / 1983 := by
      calc (a : ℝ) / b + (c : ℝ) / d
          ≤ (a : ℝ) / d + (c : ℝ) / d := by linarith
        _ = ((a : ℝ) + c) / d := (add_div _ _ _).symm
        _ ≤ 1982 / d := div_le_div_of_nonneg_right hacR hdR.le
        _ ≤ 1982 / 1983 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd1983R
    linarith [show (1 : ℝ) - 1982 / 1983 > 1 / 1983 ^ 3 by norm_num]
  · have hd1982 : d ≤ 1982 := by omega
    have hd1982R : (d : ℝ) ≤ 1982 := by exact_mod_cast hd1982
    by_cases hb1983 : b ≤ 1983 ^ 2
    · have hb1983R : (b : ℝ) ≤ 1983 ^ 2 := by exact_mod_cast hb1983
      have hmul_lt : (a : ℝ) * d + (c : ℝ) * b < (b : ℝ) * d := by
        have h1 : ((a : ℝ) / b + (c : ℝ) / d) * ((b : ℝ) * d) < 1 * ((b : ℝ) * d) :=
          mul_lt_mul_of_pos_right hfrac (mul_pos hbR hdR)
        have h2 : ((a : ℝ) / b + (c : ℝ) / d) * ((b : ℝ) * d) = (a : ℝ) * d + (c : ℝ) * b := by
          rw [add_mul, show (a : ℝ) / b * ((b : ℝ) * d) = (a : ℝ) / b * b * d by ring,
            div_mul_cancel₀ _ hbR.ne',
            show (c : ℝ) / d * ((b : ℝ) * d) = (c : ℝ) / d * d * b by ring,
            div_mul_cancel₀ _ hdR.ne']
        linarith
      have hint : a * d + c * b < b * d := by exact_mod_cast hmul_lt
      have hnum : (1 : ℝ) ≤ (b : ℝ) * d - (a : ℝ) * d - (c : ℝ) * b := by
        have : (1 : ℤ) ≤ b * d - a * d - c * b := by omega
        exact_mod_cast this
      have hbd_lt : (b : ℝ) * d < 1983 ^ 3 := by nlinarith
      have hbd_pos : (0 : ℝ) < (b : ℝ) * d := mul_pos hbR hdR
      have heq : 1 - (a : ℝ) / b - (c : ℝ) / d =
          ((b : ℝ) * d - (a : ℝ) * d - (c : ℝ) * b) / ((b : ℝ) * d) := by
        rw [eq_div_iff hbd_pos.ne']
        rw [sub_mul, sub_mul, one_mul,
          show (a : ℝ) / b * ((b : ℝ) * d) = (a : ℝ) / b * b * d by ring,
          div_mul_cancel₀ _ hbR.ne',
          show (c : ℝ) / d * ((b : ℝ) * d) = (c : ℝ) / d * d * b by ring,
          div_mul_cancel₀ _ hdR.ne']
      rw [heq]
      calc 1 / (1983 : ℝ) ^ 3
          < 1 / ((b : ℝ) * d) := div_lt_div_of_pos_left zero_lt_one hbd_pos hbd_lt
        _ ≤ ((b : ℝ) * d - (a : ℝ) * d - (c : ℝ) * b) / ((b : ℝ) * d) :=
            div_le_div_of_nonneg_right hnum hbd_pos.le
    · have hb_gt : 1983 ^ 2 < b := by omega
      have hb_gtR : (1983 : ℝ) ^ 2 < b := by exact_mod_cast hb_gt
      have hcd_lt : (c : ℝ) / d < 1 := by
        have : (0 : ℝ) < (a : ℝ) / b := div_pos haR hbR
        linarith
      have hcd_int : c < d := by
        have : (c : ℝ) < d := (div_lt_one hdR).mp hcd_lt
        exact_mod_cast this
      have hdc : (1 : ℝ) ≤ (d : ℝ) - c := by
        have : (1 : ℤ) ≤ d - c := by omega
        exact_mod_cast this
      have h1mc : (1 : ℝ) / 1982 ≤ 1 - (c : ℝ) / d := by
        have h1 : 1 - (c : ℝ) / d = ((d : ℝ) - c) / d := by
          rw [eq_div_iff hdR.ne', sub_mul, one_mul, div_mul_cancel₀ _ hdR.ne']
        rw [h1]
        calc (1 : ℝ) / 1982
            ≤ 1 / (d : ℝ) := div_le_div_of_nonneg_left (by norm_num) hdR hd1982R
          _ ≤ ((d : ℝ) - c) / d := div_le_div_of_nonneg_right hdc hdR.le
      have ha1981 : (a : ℝ) ≤ 1981 := by
        have : a ≤ 1981 := by omega
        exact_mod_cast this
      have hab : (a : ℝ) / b ≤ 1981 / 1983 ^ 2 := by
        calc (a : ℝ) / b
            ≤ 1981 / (b : ℝ) := div_le_div_of_nonneg_right ha1981 hbR.le
          _ ≤ 1981 / 1983 ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb_gtR.le
      linarith [show (1 : ℝ) / 1982 - 1981 / 1983 ^ 2 > 1 / 1983 ^ 3 by norm_num]

theorem putnam_1982_a5 (a b c d : ℤ)
(hpos : a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0)
(hac : a + c ≤ 1982)
(hfrac : (a : ℝ) / b + (c : ℝ) / d < 1)
: (1 - (a : ℝ) / b - (c : ℝ) / d > 1 / 1983 ^ 3) := by
  by_cases hdb : d ≤ b
  · exact putnam_1982_a5_aux a b c d hpos hac hfrac hdb
  · have h := putnam_1982_a5_aux c d a b ⟨hpos.2.2.1, hpos.2.2.2, hpos.1, hpos.2.1⟩
      (by omega) (by linarith) (by omega)
    linarith
