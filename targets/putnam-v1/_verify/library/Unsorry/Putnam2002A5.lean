import Mathlib

open Nat Set

theorem putnam_2002_a5 (a : ℕ → ℚ)
(ha : a 0 = 1 ∧ ∀ n : ℕ, a (2*n + 1) = a n ∧ a (2*n + 2) = a n + a (n + 1))
: ∀ q : ℚ, q > 0 → q ∈ {a (n - 1) / a n | n ∈ Ici 1} := by
  have ha_pos : ∀ n : ℕ, 0 < a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => rw [ha.1]; norm_num
      | n + 1 =>
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · have heq : n + 1 = 2 * k + 1 := by omega
          rw [heq, (ha.2 k).1]
          exact ih k (by omega)
        · have heq : n + 1 = 2 * k + 2 := by omega
          rw [heq, (ha.2 k).2]
          exact add_pos (ih k (by omega)) (ih (k + 1) (by omega))
  have hmain : ∀ S : ℕ, ∀ p s : ℕ, 0 < p → 0 < s → p + s = S →
      ∃ n : ℕ, 1 ≤ n ∧ a (n - 1) / a n = (p : ℚ) / (s : ℚ) := by
    intro S
    induction S using Nat.strong_induction_on with
    | h S ih =>
      intro p s hp hs hps
      rcases lt_trichotomy p s with hlt | heq | hgt
      · rcases ih (p + (s - p)) (by omega) p (s - p) hp (by omega) rfl with ⟨n, hn, hrat⟩
        refine ⟨2 * n, by omega, ?_⟩
        have h1 : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
        have h2 : 2 * n = 2 * (n - 1) + 2 := by omega
        have h3 : n - 1 + 1 = n := by omega
        rw [h1, h2, (ha.2 (n - 1)).1, (ha.2 (n - 1)).2, h3]
        have han : a n ≠ 0 := ne_of_gt (ha_pos n)
        have hnum : a (n - 1) = ((p : ℚ) / ((s - p : ℕ) : ℚ)) * a n :=
          (div_eq_iff han).mp hrat
        rw [hnum]
        have hsp_eq : ((s - p : ℕ) : ℚ) = (s : ℚ) - (p : ℚ) := by
          rw [Nat.cast_sub (le_of_lt hlt)]
        have hs_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
        have hsp_ne : (s : ℚ) - (p : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
        rw [hsp_eq]
        field_simp [han, hs_ne, hsp_ne]
        ring
      · subst heq
        refine ⟨1, le_rfl, ?_⟩
        have h1 : a 1 = a 0 := by simpa using (ha.2 0).1
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        simp [h1, ha.1, div_self hp_ne]
      · rcases ih ((p - s) + s) (by omega) (p - s) s (by omega) hs rfl with ⟨n, hn, hrat⟩
        refine ⟨2 * n + 1, by omega, ?_⟩
        have h1 : 2 * n + 1 - 1 = 2 * (n - 1) + 2 := by omega
        have h2 : n - 1 + 1 = n := by omega
        rw [h1, (ha.2 (n - 1)).2, (ha.2 n).1, h2]
        have han : a n ≠ 0 := ne_of_gt (ha_pos n)
        have hs_ne : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
        rw [add_div, div_self han, hrat, Nat.cast_sub (le_of_lt hgt)]
        field_simp [hs_ne]
        ring
  intro q hq
  have hqnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  let p : ℕ := q.num.toNat
  let s : ℕ := q.den
  have hp_pos : 0 < p := by omega
  have hs_pos : 0 < s := q.den_pos
  have hq_eq : (p : ℚ) / (s : ℚ) = q := by
    have hp_cast : (p : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hqnum_pos)
    calc (p : ℚ) / (s : ℚ) = ((p : ℤ) : ℚ) / (q.den : ℚ) := by rw [Int.cast_natCast]
      _ = (q.num : ℚ) / (q.den : ℚ) := by rw [hp_cast]
      _ = q := Rat.num_div_den q
  rcases hmain (p + s) p s hp_pos hs_pos rfl with ⟨n, hn, hrat⟩
  exact ⟨n, hn, hrat.trans hq_eq⟩
