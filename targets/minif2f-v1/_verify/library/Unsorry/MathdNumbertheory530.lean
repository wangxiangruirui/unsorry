import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_530 (n k : ℕ) (h_pos : 0 < n ∧ 0 < k) (h₀ : (n : ℝ) / k < 6)
  (h₁ : (5 : ℝ) < n / k) : 22 ≤ Nat.lcm n k / Nat.gcd n k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr h_pos.2
  have hlt : n < 6 * k := by
    have h : (n : ℝ) < 6 * k := (div_lt_iff₀ hk_pos).mp h₀
    exact_mod_cast h
  have hgt : 5 * k < n := by
    have h : 5 * (k : ℝ) < n := (lt_div_iff₀ hk_pos).mp h₁
    exact_mod_cast h
  set g := Nat.gcd n k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n h_pos.2
  set a := n / g
  set b := k / g
  have hga : g * a = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hgb : g * b = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hlcm : Nat.lcm n k = g * (a * b) := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * Nat.lcm n k = n * k := Nat.gcd_mul_lcm n k
      _ = (g * a) * (g * b) := by rw [hga, hgb]
      _ = g * (g * (a * b)) := by ring
  have hdiv : Nat.lcm n k / g = a * b := by
    rw [hlcm, Nat.mul_div_cancel_left (a * b) hg_pos]
  rw [hdiv]
  have hab1 : 5 * b < a := Nat.lt_of_mul_lt_mul_left (by
    calc g * (5 * b) = 5 * (g * b) := by ring
      _ = 5 * k := by rw [hgb]
      _ < n := hgt
      _ = g * a := hga.symm)
  have hab2 : a < 6 * b := Nat.lt_of_mul_lt_mul_left (by
    calc g * a = n := hga
      _ < 6 * k := hlt
      _ = 6 * (g * b) := by rw [hgb]
      _ = g * (6 * b) := by ring)
  have hb : 2 ≤ b := by omega
  have ha : 11 ≤ a := by omega
  calc (22 : ℕ) = 11 * 2 := by decide
    _ ≤ a * b := Nat.mul_le_mul ha hb
