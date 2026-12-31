import Mathlib

open MvPolynomial Real Nat

private lemma choose_absorb (k r : ℕ) (hr : r ≤ k) :
    (k + 1) * Nat.choose k r = Nat.choose (k + 1) (r + 1) * (r + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hr
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.add_le_add_right hr 1)
  have hsub : k + 1 - (r + 1) = k - r := by omega
  rw [hsub, Nat.factorial_succ r, Nat.factorial_succ k] at h2
  have hpos : 0 < Nat.factorial r * Nat.factorial (k - r) :=
    _root_.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (k - r))
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (k + 1) * Nat.choose k r * (Nat.factorial r * Nat.factorial (k - r))
      = (k + 1) * (Nat.choose k r * Nat.factorial r * Nat.factorial (k - r)) := by ring
    _ = (k + 1) * Nat.factorial k := by rw [h1]
    _ = Nat.choose (k + 1) (r + 1) * ((r + 1) * Nat.factorial r) * Nat.factorial (k - r) := h2.symm
    _ = Nat.choose (k + 1) (r + 1) * (r + 1) * (Nat.factorial r * Nat.factorial (k - r)) := by ring

private lemma inv_choose_add_inv_choose (k r : ℕ) (hr : r ≤ k) :
    (1 : ℚ) / Nat.choose (k + 1) r + 1 / Nat.choose (k + 1) (r + 1) =
      ((k + 2 : ℕ) : ℚ) / (((k + 1 : ℕ) : ℚ) * Nat.choose k r) := by
  have hpos0 : (0 : ℚ) < Nat.choose k r := by
    exact_mod_cast Nat.choose_pos hr
  have hpos1 : (0 : ℚ) < Nat.choose (k + 1) r := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ k + 1)
  have hpos2 : (0 : ℚ) < Nat.choose (k + 1) (r + 1) := by
    exact_mod_cast Nat.choose_pos (by omega : r + 1 ≤ k + 1)
  have ha : (((k + 1 : ℕ) : ℚ) * Nat.choose k r) =
      (Nat.choose (k + 1) (r + 1) : ℚ) * ((r + 1 : ℕ) : ℚ) := by
    exact_mod_cast choose_absorb k r hr
  have hb : (Nat.choose (k + 1) (r + 1) : ℚ) * ((r + 1 : ℕ) : ℚ) =
      (Nat.choose (k + 1) r : ℚ) * ((k + 1 - r : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq (k + 1) r
  have hsub : ((k + 1 - r : ℕ) : ℚ) = (k : ℚ) + 1 - (r : ℚ) := by
    rw [Nat.cast_sub (by omega : r ≤ k + 1)]
    push_cast
    ring
  have h1 : (1 : ℚ) / Nat.choose (k + 1) r =
      ((k : ℚ) + 1 - r) / (((k + 1 : ℕ) : ℚ) * Nat.choose k r) := by
    rw [div_eq_div_iff hpos1.ne' (by positivity)]
    have hab : (((k + 1 : ℕ) : ℚ) * Nat.choose k r) =
        (Nat.choose (k + 1) r : ℚ) * ((k : ℚ) + 1 - r) := by
      rw [ha, hb, hsub]
    rw [_root_.one_mul, hab, _root_.mul_comm]
  have h2 : (1 : ℚ) / Nat.choose (k + 1) (r + 1) =
      ((r : ℚ) + 1) / (((k + 1 : ℕ) : ℚ) * Nat.choose k r) := by
    rw [div_eq_div_iff hpos2.ne' (by positivity)]
    have ha' : (((k + 1 : ℕ) : ℚ) * Nat.choose k r) =
        (Nat.choose (k + 1) (r + 1) : ℚ) * ((r : ℚ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using ha
    rw [_root_.one_mul, ha', _root_.mul_comm]
  rw [h1, h2, ← _root_.add_div]
  congr 1
  push_cast
  ring

private lemma putnam_1987_b2_sum (s : ℕ) :
    ∀ r t : ℕ, r + s ≤ t →
      (∑ i ∈ Finset.range (s + 1), (Nat.choose s i : ℚ) / (Nat.choose t (r + i))) =
        ((t + 1) : ℚ) / (((t : ℚ) + 1 - (s : ℚ)) * Nat.choose (t - s) r) := by
  induction s with
  | zero =>
    intro r t _
    rw [Finset.sum_range_one]
    simp only [Nat.choose_self, Nat.add_zero, Nat.sub_zero, Nat.cast_one, Nat.cast_zero, sub_zero]
    have ht1 : (t : ℚ) + 1 ≠ 0 := by positivity
    rw [div_mul_eq_div_div, div_self ht1]
  | succ s ih =>
    intro r t hsum
    have hsplit :
        (∑ i ∈ Finset.range (s + 2), (Nat.choose (s + 1) i : ℚ) / (Nat.choose t (r + i))) =
          (∑ i ∈ Finset.range (s + 1), (Nat.choose s i : ℚ) / (Nat.choose t (r + i))) +
          (∑ i ∈ Finset.range (s + 1), (Nat.choose s i : ℚ) / (Nat.choose t ((r + 1) + i))) := by
      rw [Finset.sum_range_succ']
      have hterm :
          (∑ i ∈ Finset.range (s + 1), (Nat.choose (s + 1) (i + 1) : ℚ) / (Nat.choose t (r + (i + 1)))) =
            (∑ i ∈ Finset.range (s + 1), (Nat.choose s i : ℚ) / (Nat.choose t ((r + 1) + i))) +
            (∑ i ∈ Finset.range (s + 1), (Nat.choose s (i + 1) : ℚ) / (Nat.choose t (r + (i + 1)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, _root_.add_div,
          show r + (i + 1) = (r + 1) + i by omega]
      rw [hterm]
      have hsecond :
          (∑ i ∈ Finset.range (s + 1), (Nat.choose s (i + 1) : ℚ) / (Nat.choose t (r + (i + 1)))) +
              (Nat.choose (s + 1) 0 : ℚ) / (Nat.choose t (r + 0)) =
            ∑ i ∈ Finset.range (s + 1), (Nat.choose s i : ℚ) / (Nat.choose t (r + i)) := by
        rw [Finset.sum_range_succ (fun i => (Nat.choose s (i + 1) : ℚ) / (Nat.choose t (r + (i + 1)))) s,
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s), Nat.cast_zero, zero_div, _root_.add_zero,
          show Nat.choose (s + 1) 0 = Nat.choose s 0 by simp, Finset.sum_range_succ']
      linarith
    rw [hsplit, ih r t (by omega), ih (r + 1) t (by omega)]
    set k : ℕ := t - (s + 1)
    have hts : t - s = k + 1 := by omega
    have hrk : r ≤ k := by omega
    have hden1 : (t : ℚ) + 1 - (s : ℚ) = ((k + 2 : ℕ) : ℚ) := by
      have : t + 1 = s + (k + 2) := by omega
      have hq : (t : ℚ) + 1 = (s : ℚ) + ((k + 2 : ℕ) : ℚ) := by exact_mod_cast this
      linarith
    have hden2 : (t : ℚ) + 1 - ((s + 1 : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) := by
      have : t + 1 = (s + 1) + (k + 1) := by omega
      have hq : (t : ℚ) + 1 = ((s + 1 : ℕ) : ℚ) + ((k + 1 : ℕ) : ℚ) := by exact_mod_cast this
      linarith
    rw [hts, hden1, hden2]
    have hfactor :
        ((t : ℚ) + 1) / (((k + 2 : ℕ) : ℚ) * Nat.choose (k + 1) r) +
          ((t : ℚ) + 1) / (((k + 2 : ℕ) : ℚ) * Nat.choose (k + 1) (r + 1)) =
        (((t : ℚ) + 1) / ((k + 2 : ℕ) : ℚ)) *
          ((1 : ℚ) / Nat.choose (k + 1) r + 1 / Nat.choose (k + 1) (r + 1)) := by
      ring
    rw [hfactor, inv_choose_add_inv_choose k r hrk,
      div_mul_div_cancel₀ (by positivity : ((k + 2 : ℕ) : ℚ) ≠ 0)]

theorem putnam_1987_b2 (r s t : ℕ)
(hsum : r + s ≤ t)
: (∑ i : Finset.range (s + 1), (choose s i : ℚ) / (choose t (r + i)) = ((t + 1) : ℚ) / ((t + 1 - s) * choose (t - s) r)) := by
  rw [Finset.sum_coe_sort (Finset.range (s + 1))
    (fun i => (Nat.choose s i : ℚ) / (Nat.choose t (r + i)))]
  exact putnam_1987_b2_sum s r t hsum
