import Mathlib

open Topology Filter Polynomial Set
abbrev putnam_2001_a3_solution : Set ℤ := {m : ℤ | ∃ k : ℤ, k^2 = m ∨ 2*k^2 = m}

private lemma sq_eq_eight_mul_imp {m s : ℤ} (h : s ^ 2 = 8 * m) : ∃ k : ℤ, 2 * k ^ 2 = m := by
  have h2s : (2 : ℤ) ∣ s := by
    have h2sq : (2 : ℤ) ∣ s ^ 2 := ⟨4 * m, by linarith⟩
    exact Prime.dvd_of_dvd_pow Int.prime_two h2sq
  obtain ⟨t, rfl⟩ := h2s
  have ht2 : t ^ 2 = 2 * m := by linarith [show (2 * t) ^ 2 = 4 * t ^ 2 by ring]
  have h2t : (2 : ℤ) ∣ t := by
    have h2sq : (2 : ℤ) ∣ t ^ 2 := ⟨m, ht2⟩
    exact Prime.dvd_of_dvd_pow Int.prime_two h2sq
  obtain ⟨k, rfl⟩ := h2t
  exact ⟨k, by linarith [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]⟩

private lemma poly_eq_of_natDegree_le_two (p : Polynomial ℤ) (hdeg : p.natDegree ≤ 2) :
    p = C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | n + 3 =>
    have hgt : p.natDegree < n + 3 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    split_ifs <;> first | contradiction | omega

private lemma poly_eq_of_natDegree_le_one (p : Polynomial ℤ) (hdeg : p.natDegree ≤ 1) :
    p = C (p.coeff 1) * X + C (p.coeff 0) := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    have hgt : p.natDegree < n + 2 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    split_ifs <;> first | contradiction | omega

private lemma lin_factor_case (m : ℤ) (p q : Polynomial ℤ)
    (hpq : (X : Polynomial ℤ) ^ 4 - C (2 * m + 4) * X ^ 2 + C ((m - 2) ^ 2) = p * q)
    (hpdeg : p.natDegree = 1) (hplc : p.leadingCoeff * q.leadingCoeff = 1) :
    ∃ k : ℤ, k ^ 2 = m ∨ 2 * k ^ 2 = m := by
  have hp_unit : p.coeff 1 = 1 ∨ p.coeff 1 = -1 := by
    have hlc : p.leadingCoeff = p.coeff 1 := by rw [Polynomial.leadingCoeff, hpdeg]
    rw [hlc] at hplc
    have h1 : p.coeff 1 ∣ 1 := ⟨q.leadingCoeff, hplc.symm⟩
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one h1)
  have hpeq := poly_eq_of_natDegree_le_one p (by omega)
  set r : ℤ := -(p.coeff 1 * p.coeff 0)
  have hproot : p.eval r = 0 := by
    rw [hpeq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
    rcases hp_unit with h1 | h1 <;> rw [h1] <;> ring
  have hProot : ((X : Polynomial ℤ) ^ 4 - C (2 * m + 4) * X ^ 2 + C ((m - 2) ^ 2)).eval r = 0 := by
    rw [hpq, Polynomial.eval_mul, hproot, zero_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X] at hProot
  have hsq : (r ^ 2 - (m + 2)) ^ 2 = 8 * m := by
    linarith [show (r ^ 2 - (m + 2)) ^ 2 - 8 * m =
      r ^ 4 - (2 * m + 4) * r ^ 2 + (m - 2) ^ 2 by ring]
  obtain ⟨k, hk⟩ := sq_eq_eight_mul_imp hsq
  exact ⟨k, Or.inr hk⟩

private lemma quad_factor_case (m : ℤ) (a b : Polynomial ℤ)
    (hab : (X : Polynomial ℤ) ^ 4 - C (2 * m + 4) * X ^ 2 + C ((m - 2) ^ 2) = a * b)
    (ha2 : a.natDegree = 2) (hb2 : b.natDegree = 2)
    (hlc_mul : a.leadingCoeff * b.leadingCoeff = 1) :
    ∃ k : ℤ, k ^ 2 = m ∨ 2 * k ^ 2 = m := by
  have ha_lc : a.coeff 2 = 1 ∨ a.coeff 2 = -1 := by
    have hlc : a.leadingCoeff = a.coeff 2 := by rw [Polynomial.leadingCoeff, ha2]
    rw [hlc] at hlc_mul
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨b.leadingCoeff, hlc_mul.symm⟩)
  have hb_lc : b.coeff 2 = a.coeff 2 := by
    have h1 : a.leadingCoeff = a.coeff 2 := by rw [Polynomial.leadingCoeff, ha2]
    have h2 : b.leadingCoeff = b.coeff 2 := by rw [Polynomial.leadingCoeff, hb2]
    rw [h1, h2] at hlc_mul
    rcases ha_lc with hc | hc <;> rw [hc] at hlc_mul ⊢ <;> linarith
  set s : ℤ := a.coeff 2
  have hs2 : s * s = 1 := by rcases ha_lc with hc | hc <;> simp [s, hc]
  have hcs2 : C s * C s = (1 : Polynomial ℤ) := by rw [← map_mul, hs2, map_one]
  have ha_eq : a = C s * (X ^ 2 + C (s * a.coeff 1) * X + C (s * a.coeff 0)) := by
    have h1 := poly_eq_of_natDegree_le_two a (by omega)
    conv_lhs => rw [h1]
    calc C (a.coeff 2) * X ^ 2 + C (a.coeff 1) * X + C (a.coeff 0)
        = C s * X ^ 2 + (C s * C s) * (C (a.coeff 1) * X + C (a.coeff 0)) := by
          rw [hcs2, one_mul]
          exact add_assoc _ _ _
      _ = C s * (X ^ 2 + C (s * a.coeff 1) * X + C (s * a.coeff 0)) := by
          simp only [map_mul]; ring
  have hb_eq : b = C s * (X ^ 2 + C (s * b.coeff 1) * X + C (s * b.coeff 0)) := by
    have h1 := poly_eq_of_natDegree_le_two b (by omega)
    conv_lhs => rw [h1]
    calc C (b.coeff 2) * X ^ 2 + C (b.coeff 1) * X + C (b.coeff 0)
        = C s * X ^ 2 + (C s * C s) * (C (b.coeff 1) * X + C (b.coeff 0)) := by
          rw [hb_lc, hcs2, one_mul]
          exact add_assoc _ _ _
      _ = C s * (X ^ 2 + C (s * b.coeff 1) * X + C (s * b.coeff 0)) := by
          simp only [map_mul]; ring
  set u : ℤ := s * a.coeff 1
  set d : ℤ := s * a.coeff 0
  set v : ℤ := s * b.coeff 1
  set e : ℤ := s * b.coeff 0
  have hprod : (X : Polynomial ℤ) ^ 4 - C (2 * m + 4) * X ^ 2 + C ((m - 2) ^ 2) =
      (X ^ 2 + C u * X + C d) * (X ^ 2 + C v * X + C e) := by
    calc (X : Polynomial ℤ) ^ 4 - C (2 * m + 4) * X ^ 2 + C ((m - 2) ^ 2)
        = a * b := hab
      _ = (C s * C s) * ((X ^ 2 + C u * X + C d) * (X ^ 2 + C v * X + C e)) := by
          rw [ha_eq, hb_eq]; ring
      _ = (X ^ 2 + C u * X + C d) * (X ^ 2 + C v * X + C e) := by rw [hcs2, one_mul]
  have hprod_expand : (X ^ 2 + C u * X + C d) * (X ^ 2 + C v * X + C e) =
      X ^ 4 + C (u + v) * X ^ 3 + C (d + e + u * v) * X ^ 2 +
      C (u * e + v * d) * X + C (d * e) := by
    simp only [map_add, map_mul]
    ring
  rw [hprod_expand] at hprod
  have hc3 : u + v = 0 := by
    have := congrArg (fun p : Polynomial ℤ => p.coeff 3) hprod
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at this
    simp at this
    linarith
  have hc2 : d + e + u * v = -(2 * m + 4) := by
    have := congrArg (fun p : Polynomial ℤ => p.coeff 2) hprod
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at this
    simp at this
    linarith
  have hc1 : u * e + v * d = 0 := by
    have := congrArg (fun p : Polynomial ℤ => p.coeff 1) hprod
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at this
    simp at this
    linarith
  have hc0 : d * e = (m - 2) ^ 2 := by
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) hprod
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at this
    simp at this
    linarith
  have hv : v = -u := by linarith
  rw [hv] at hc1 hc2
  have hfac1 : u * (e - d) = 0 := by linarith [show u * (e - d) = u * e + -u * d by ring]
  rcases mul_eq_zero.mp hfac1 with hu0 | hde
  · rw [hu0] at hc2
    have hde_sum : d + e = -(2 * m + 4) := by linarith
    have hsq32 : (d - e) ^ 2 = 32 * m := by
      calc (d - e) ^ 2 = (d + e) ^ 2 - 4 * (d * e) := by ring
        _ = (-(2 * m + 4)) ^ 2 - 4 * (m - 2) ^ 2 := by rw [hde_sum, hc0]
        _ = 32 * m := by ring
    have h2de : (2 : ℤ) ∣ (d - e) :=
      Prime.dvd_of_dvd_pow Int.prime_two (show (2 : ℤ) ∣ (d - e) ^ 2 from ⟨16 * m, by linarith⟩)
    obtain ⟨w, hw⟩ := h2de
    rw [hw] at hsq32
    have hsq8 : w ^ 2 = 8 * m := by linarith [show (2 * w) ^ 2 = 4 * w ^ 2 by ring]
    obtain ⟨k, hk⟩ := sq_eq_eight_mul_imp hsq8
    exact ⟨k, Or.inr hk⟩
  · have hde' : e = d := by linarith
    rw [hde'] at hc0 hc2
    have hd_sq : d ^ 2 = (m - 2) ^ 2 := by linarith [show d ^ 2 = d * d by ring]
    have hd_pm : d = m - 2 ∨ d = -(m - 2) := sq_eq_sq_iff_eq_or_eq_neg.mp hd_sq
    rcases hd_pm with hd1 | hd2
    · rw [hd1] at hc2
      have hu2 : u ^ 2 = 4 * m := by linarith [show u * -u = -(u ^ 2) by ring]
      have h2u : (2 : ℤ) ∣ u :=
        Prime.dvd_of_dvd_pow Int.prime_two (show (2 : ℤ) ∣ u ^ 2 from ⟨2 * m, by linarith⟩)
      obtain ⟨k, hk⟩ := h2u
      rw [hk] at hu2
      have hk2 : 4 * k ^ 2 = 4 * m := by linarith [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
      exact ⟨k, Or.inl (by linarith)⟩
    · exfalso
      rw [hd2] at hc2
      have hu2 : u ^ 2 = 8 := by linarith [show u * -u = -(u ^ 2) by ring]
      have h2u : (2 : ℤ) ∣ u :=
        Prime.dvd_of_dvd_pow Int.prime_two (show (2 : ℤ) ∣ u ^ 2 from ⟨4, by linarith⟩)
      obtain ⟨w, hw⟩ := h2u
      rw [hw] at hu2
      have hw2 : w ^ 2 = 2 := by linarith [show (2 * w) ^ 2 = 4 * w ^ 2 by ring]
      have hlt : w < 2 := by
        by_contra h
        have h2 : 2 ≤ w := by omega
        have h4 : (2 : ℤ) * 2 ≤ w * w := mul_le_mul h2 h2 (by decide) (by omega)
        linarith [show w * w = w ^ 2 by ring]
      have hgt : -2 < w := by
        by_contra h
        have h2 : 2 ≤ -w := by omega
        have h4 : (2 : ℤ) * 2 ≤ (-w) * (-w) := mul_le_mul h2 h2 (by decide) (by omega)
        linarith [show (-w) * (-w) = w ^ 2 by ring]
      rcases (show w = -1 ∨ w = 0 ∨ w = 1 by omega) with rfl | rfl | rfl <;>
        norm_num at hw2

theorem putnam_2001_a3 (P : ℤ → Polynomial ℤ)
(hP : P = fun m : ℤ => (Polynomial.X)^4 - (Polynomial.C (2*m + 4))*(Polynomial.X)^2 + Polynomial.C ((m - 2)^2))
: {m : ℤ | ∃ a b, P m = a * b ∧
(∃ n ∈ Ici 1, a.coeff n ≠ 0) ∧ (∃ n ∈ Ici 1, b.coeff n ≠ 0)} = putnam_2001_a3_solution := by
  subst hP
  ext m
  simp only [Set.mem_setOf_eq, putnam_2001_a3_solution]
  have hP_deg : ((X : Polynomial ℤ) ^ 4 - C (2 * m + 4) * X ^ 2 + C ((m - 2) ^ 2)).natDegree = 4 := by
    compute_degree!
  have hP_lc : ((X : Polynomial ℤ) ^ 4 - C (2 * m + 4) * X ^ 2 + C ((m - 2) ^ 2)).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hP_deg]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_C]
    simp
  constructor
  · rintro ⟨a, b, hab, ⟨na, hna, hca⟩, ⟨nb, hnb, hcb⟩⟩
    have ha0 : a ≠ 0 := fun h => by simp [h] at hca
    have hb0 : b ≠ 0 := fun h => by simp [h] at hcb
    have hda_ge : 1 ≤ a.natDegree := le_trans hna (Polynomial.le_natDegree_of_ne_zero hca)
    have hdb_ge : 1 ≤ b.natDegree := le_trans hnb (Polynomial.le_natDegree_of_ne_zero hcb)
    have hdeg_sum : a.natDegree + b.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hP_deg]
    have hlc_mul : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hP_lc]
    have hdeg_cases : a.natDegree = 1 ∨ b.natDegree = 1 ∨ (a.natDegree = 2 ∧ b.natDegree = 2) := by
      omega
    rcases hdeg_cases with ha1 | hb1 | ⟨ha2, hb2⟩
    · exact lin_factor_case m a b hab ha1 hlc_mul
    · exact lin_factor_case m b a (hab.trans (mul_comm a b)) hb1
        ((mul_comm b.leadingCoeff a.leadingCoeff).trans hlc_mul)
    · exact quad_factor_case m a b hab ha2 hb2 hlc_mul
  · rintro ⟨k, rfl | rfl⟩
    · refine ⟨X ^ 2 - C (2 * k) * X + C (k ^ 2 - 2), X ^ 2 + C (2 * k) * X + C (k ^ 2 - 2),
        ?_, ⟨2, by simp, ?_⟩, ⟨2, by simp, ?_⟩⟩
      · simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
        ring
      · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        simp
      · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        simp
    · refine ⟨X ^ 2 - C (2 * (k + 1) ^ 2), X ^ 2 - C (2 * (k - 1) ^ 2),
        ?_, ⟨2, by simp, ?_⟩, ⟨2, by simp, ?_⟩⟩
      · simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
        ring
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        simp
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        simp
