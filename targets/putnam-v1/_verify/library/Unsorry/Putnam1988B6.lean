import Mathlib

open Set Filter Topology

theorem putnam_1988_b6 (trinums : Set ℤ)
(htrinums : trinums = {t : ℤ | ∃ n : ℤ, t ≥ 0 ∧ t = (n * (n + 1)) / 2})
: {(a, b) : ℤ × ℤ | ∀ t > 0, (a * t + b) ∈ trinums ↔ t ∈ trinums}.encard = ⊤ := by
  have heven : ∀ n : ℤ, 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    intro n
    set q := n / 2
    have hcases : n = 2 * q ∨ n = 2 * q + 1 := by omega
    rcases hcases with h | h
    · have hmul : n * (n + 1) = 2 * (q * (2 * q + 1)) := by
        rw [h]
        ring
      omega
    · have hmul : n * (n + 1) = 2 * ((2 * q + 1) * (q + 1)) := by
        rw [h]
        ring
      omega
  have htri_iff : ∀ t : ℤ, t ≥ 0 → (t ∈ trinums ↔ ∃ w : ℤ, 8 * t + 1 = w ^ 2) := by
    intro t ht
    rw [htrinums, Set.mem_setOf_eq]
    constructor
    · rintro ⟨n, _, rfl⟩
      refine ⟨2 * n + 1, ?_⟩
      have h2 := heven n
      linarith [show (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 by ring]
    · rintro ⟨w, hw⟩
      set q := w / 2
      have hodd : w = 2 * q + 1 := by
        by_contra h
        have hev : w = 2 * q := by omega
        have hsq : w ^ 2 = 4 * q ^ 2 := by
          rw [hev]
          ring
        omega
      refine ⟨q, ht, ?_⟩
      have h2 := heven q
      have hsq : w ^ 2 = 4 * (q * (q + 1)) + 1 := by
        rw [hodd]
        ring
      omega
  have hdvd_sq : ∀ m v : ℕ, m ^ 2 ∣ v ^ 2 → m ∣ v := by
    intro m v h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases h with ⟨u, hu⟩
      have hv0 : v = 0 := by nlinarith
      rw [hv0]
    · set g := Nat.gcd m v
      have hg : 0 < g := Nat.gcd_pos_of_pos_left v hm
      have hcop : Nat.Coprime (m / g) (v / g) := Nat.coprime_div_gcd_div_gcd hg
      have hm_eq : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m v)
      have hv_eq : g * (v / g) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right m v)
      rcases h with ⟨u, hu⟩
      have hmul : g ^ 2 * (v / g) ^ 2 = g ^ 2 * ((m / g) ^ 2 * u) := by
        calc
          g ^ 2 * (v / g) ^ 2 = (g * (v / g)) ^ 2 := by ring
          _ = v ^ 2 := by rw [hv_eq]
          _ = m ^ 2 * u := hu
          _ = (g * (m / g)) ^ 2 * u := by rw [hm_eq]
          _ = g ^ 2 * ((m / g) ^ 2 * u) := by ring
      have hcancel : (v / g) ^ 2 = (m / g) ^ 2 * u :=
        Nat.mul_left_cancel (by positivity) hmul
      have hd1 : m / g ∣ (v / g) * (v / g) := ⟨(m / g) * u, by linarith [show (v / g) ^ 2 = (v / g) * (v / g) by ring, show (m / g) ^ 2 * u = (m / g) * ((m / g) * u) by ring]⟩
      have hd2 : m / g ∣ v / g := hcop.dvd_of_dvd_mul_left hd1
      have hd3 : m / g ∣ (v / g) * 1 := by simpa using hd2
      have hd4 : m / g ∣ 1 := hcop.dvd_of_dvd_mul_left hd3
      have hmg1 : m / g = 1 := Nat.eq_one_of_dvd_one hd4
      have hmg : m = g := by
        rw [← hm_eq, hmg1, mul_one]
      rw [hmg]
      exact Nat.gcd_dvd_right m v
  let f : ℕ → ℤ × ℤ := fun k => ((2 * (k : ℤ) + 1) ^ 2, ((k : ℤ) * ((k : ℤ) + 1)) / 2)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have h1 : (2 * (k₁ : ℤ) + 1) ^ 2 = (2 * (k₂ : ℤ) + 1) ^ 2 := congrArg Prod.fst h
    have hk1 : (0 : ℤ) ≤ (k₁ : ℤ) := Nat.cast_nonneg k₁
    have hk2 : (0 : ℤ) ≤ (k₂ : ℤ) := Nat.cast_nonneg k₂
    have heq : (k₁ : ℤ) = (k₂ : ℤ) := by nlinarith
    exact Int.ofNat.inj heq
  have hf_mem : ∀ k : ℕ, f k ∈ {(a, b) : ℤ × ℤ | ∀ t > 0, (a * t + b) ∈ trinums ↔ t ∈ trinums} := by
    intro k
    dsimp only [f, Set.mem_setOf_eq]
    intro t ht
    have hk2 := heven (k : ℤ)
    have hb_nonneg : 0 ≤ (k : ℤ) * ((k : ℤ) + 1) / 2 := by
      have : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) + 1) := by positivity
      omega
    have hatb_nonneg : (2 * (k : ℤ) + 1) ^ 2 * t + (k : ℤ) * ((k : ℤ) + 1) / 2 ≥ 0 := by
      nlinarith
    rw [htri_iff _ hatb_nonneg, htri_iff t (by omega)]
    have hident :
        8 * ((2 * (k : ℤ) + 1) ^ 2 * t + (k : ℤ) * ((k : ℤ) + 1) / 2) + 1 =
        (2 * (k : ℤ) + 1) ^ 2 * (8 * t + 1) := by
      linarith [show (2 * (k : ℤ) + 1) ^ 2 = 4 * ((k : ℤ) * ((k : ℤ) + 1)) + 1 by ring]
    rw [hident]
    constructor
    · rintro ⟨w, hw⟩
      have hm_dvd : (2 * k + 1) ^ 2 ∣ w.natAbs ^ 2 := by
        refine ⟨(8 * t + 1).toNat, ?_⟩
        have h8t : (0 : ℤ) ≤ 8 * t + 1 := by omega
        have hcast : ((w.natAbs ^ 2 : ℕ) : ℤ) = (((2 * k + 1) ^ 2 * (8 * t + 1).toNat : ℕ) : ℤ) := by
          push_cast
          rw [sq_abs, Int.toNat_of_nonneg h8t]
          linarith
        exact Int.ofNat.inj hcast
      have hd : 2 * k + 1 ∣ w.natAbs := hdvd_sq (2 * k + 1) w.natAbs hm_dvd
      rcases hd with ⟨r, hr⟩
      refine ⟨(r : ℤ), ?_⟩
      have hsq : w ^ 2 = (2 * (k : ℤ) + 1) ^ 2 * (r : ℤ) ^ 2 := by
        calc
          w ^ 2 = (w.natAbs : ℤ) ^ 2 := (Int.natAbs_sq w).symm
          _ = (((2 * k + 1) * r : ℕ) : ℤ) ^ 2 := by rw [hr]
          _ = (2 * (k : ℤ) + 1) ^ 2 * (r : ℤ) ^ 2 := by push_cast; ring
      have hne : (2 * (k : ℤ) + 1) ^ 2 ≠ 0 := by positivity
      exact mul_left_cancel₀ hne (by linarith)
    · rintro ⟨w, hw⟩
      refine ⟨(2 * (k : ℤ) + 1) * w, ?_⟩
      rw [hw]
      ring
  have hsub : Set.range f ⊆ {(a, b) : ℤ × ℤ | ∀ t > 0, (a * t + b) ∈ trinums ↔ t ∈ trinums} := by
    rintro _ ⟨k, rfl⟩
    exact hf_mem k
  have hinf : ({(a, b) : ℤ × ℤ | ∀ t > 0, (a * t + b) ∈ trinums ↔ t ∈ trinums}).Infinite :=
    (Set.infinite_range_of_injective hf_inj).mono hsub
  exact hinf.encard_eq
