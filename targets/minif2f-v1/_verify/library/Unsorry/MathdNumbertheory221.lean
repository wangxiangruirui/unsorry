import Mathlib

open BigOperators Real Nat Topology Rat

private lemma divisors_card_eq_three_iff {x : ℕ} (hx : 0 < x) :
    x.divisors.card = 3 ↔ ∃ p : ℕ, Nat.Prime p ∧ x = p ^ 2 := by
  constructor
  · intro hcard
    have hx0 : x ≠ 0 := hx.ne'
    have hx1 : x ≠ 1 := by
      rintro rfl
      exact absurd hcard (by decide)
    set p := x.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hx1
    have hpdvd : p ∣ x := Nat.minFac_dvd x
    set q := x / p
    have hpq : p * q = x := Nat.mul_div_cancel' hpdvd
    have hp2 : 2 ≤ p := hp.two_le
    have hq0 : 0 < q := Nat.pos_of_ne_zero (by
      intro h
      rw [h, Nat.mul_zero] at hpq
      omega)
    have hq1 : q ≠ 1 := by
      intro h
      rw [h, _root_.mul_one] at hpq
      have hdiv : x.divisors = {1, p} := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        rw [← hpq, Nat.dvd_prime hp]
        exact ⟨fun hd => hd.1, fun hd => ⟨hd, hp.ne_zero⟩⟩
      rw [hdiv, Finset.card_pair (by omega)] at hcard
      omega
    have hq2 : 2 ≤ q := by omega
    have hpx : p < x := by nlinarith
    have hqx : q < x := by nlinarith
    have h1x : 1 < x := by nlinarith
    have heq : p = q := by
      by_contra hne
      have hsub : ({1, p, q, x} : Finset ℕ) ⊆ x.divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rw [Nat.mem_divisors]
        rcases hd with rfl | rfl | rfl | rfl
        · exact ⟨_root_.one_dvd x, hx0⟩
        · exact ⟨hpdvd, hx0⟩
        · exact ⟨⟨p, by rw [← hpq, _root_.mul_comm]⟩, hx0⟩
        · exact ⟨dvd_refl _, hx0⟩
      have hcard4 : ({1, p, q, x} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
          Finset.card_singleton]
      have hle : ({1, p, q, x} : Finset ℕ).card ≤ x.divisors.card := Finset.card_le_card hsub
      omega
    exact ⟨p, hp, by rw [← hpq, ← heq, _root_.sq]⟩
  · rintro ⟨p, hp, rfl⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hp_sq : p < p ^ 2 := by nlinarith
    have hdiv : (p ^ 2).divisors = {1, p, p ^ 2} := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
      rw [Nat.dvd_prime_pow hp]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, _⟩
        interval_cases k
        · left; exact _root_.pow_zero p
        · right; left; exact _root_.pow_one p
        · right; right; rfl
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨0, by omega, by simp⟩, _root_.pow_ne_zero 2 hp.ne_zero⟩
        · exact ⟨⟨1, by omega, by simp⟩, _root_.pow_ne_zero 2 hp.ne_zero⟩
        · exact ⟨⟨2, by omega, rfl⟩, _root_.pow_ne_zero 2 hp.ne_zero⟩
    rw [hdiv,
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
      Finset.card_singleton]

theorem mathd_numbertheory_221 (S : Finset ℕ)
  (h₀ : ∀ x : ℕ, x ∈ S ↔ 0 < x ∧ x < 1000 ∧ x.divisors.card = 3) : S.card = 11 := by
  have hS : S = ((Finset.range 32).filter Nat.Prime).image (fun p => p ^ 2) := by
    ext x
    rw [h₀ x, Finset.mem_image]
    constructor
    · rintro ⟨hx0, hx1000, hcard⟩
      obtain ⟨p, hp, rfl⟩ := (divisors_card_eq_three_iff hx0).mp hcard
      refine ⟨p, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by nlinarith, hp⟩
    · rintro ⟨p, hpP, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hpP
      rcases hpP with ⟨hp32, hp⟩
      have hp2 : 2 ≤ p := hp.two_le
      have hpos : 0 < p ^ 2 := by nlinarith
      exact ⟨hpos, by nlinarith, (divisors_card_eq_three_iff hpos).mpr ⟨p, hp, rfl⟩⟩
  have hinj : Function.Injective (fun p : ℕ => p ^ 2) := by
    intro a b h
    rcases _root_.lt_trichotomy a b with hab | rfl | hba
    · nlinarith
    · rfl
    · nlinarith
  rw [hS, Finset.card_image_of_injective _ hinj]
  decide
