import Mathlib

open Set MvPolynomial
abbrev putnam_1971_a5_solution : ℤ × ℤ := (11, 8)

private lemma putnam_1971_a5_ncard_coprime {A B : ℕ} (hB : 2 ≤ B) (hAB : B < A)
    (hcop : Nat.Coprime A B) :
    2 * {s : ℕ | ¬∃ m n : ℕ, m * A + n * B = s}.ncard = (A - 1) * (B - 1) := by
  let U : Set ℕ := {s : ℕ | ¬∃ m n : ℕ, m * A + n * B = s}
  have hBpos : 0 < B := by omega
  have hF_ge : A + B ≤ A * B := by nlinarith
  let F : ℕ := A * B - A - B
  have hF_cast : (F : ℤ) = (A : ℤ) * (B : ℤ) - (A : ℤ) - (B : ℤ) := by
    dsimp only [F]
    omega
  have hbez : ∃ u v : ℤ, (A : ℤ) * u + (B : ℤ) * v = 1 :=
    ⟨Nat.gcdA A B, Nat.gcdB A B, by
      have h := Nat.gcd_eq_gcd_ab A B
      rw [hcop.gcd_eq_one] at h
      push_cast at h
      linarith⟩
  obtain ⟨u, v, huv⟩ := hbez
  have hrep_unique : ∀ s : ℕ, ∃ m : ℕ, ∃ n : ℤ,
      m < B ∧ (s : ℤ) = (m : ℤ) * (A : ℤ) + n * (B : ℤ) := by
    intro s
    let r : ℤ := ((s : ℤ) * u) % (B : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrB : r < (B : ℤ) := Int.emod_lt_of_pos _ (by omega)
    let m : ℕ := r.toNat
    have hm_cast : (m : ℤ) = r := by dsimp only [m]; omega
    have hm_lt : m < B := by omega
    let q : ℤ := ((s : ℤ) * u) / (B : ℤ)
    have hdiv : (s : ℤ) * u = (B : ℤ) * q + r := (Int.mul_ediv_add_emod _ _).symm
    refine ⟨m, (s : ℤ) * v + (A : ℤ) * q, hm_lt, ?_⟩
    have hs1 : (s : ℤ) = (s : ℤ) * ((A : ℤ) * u + (B : ℤ) * v) := by rw [huv, mul_one]
    rw [hm_cast]
    linear_combination hs1 + (A : ℤ) * hdiv
  have hU_iff : ∀ (s m : ℕ) (n : ℤ), m < B →
      (s : ℤ) = (m : ℤ) * (A : ℤ) + n * (B : ℤ) → (s ∈ U ↔ n < 0) := by
    intro s m n hmB hseq
    constructor
    · intro hsU
      by_contra hnn
      push_neg at hnn
      apply hsU
      refine ⟨m, n.toNat, ?_⟩
      have hn_cast : (n.toNat : ℤ) = n := by omega
      have h1 : ((m * A + n.toNat * B : ℕ) : ℤ) = (s : ℤ) := by
        push_cast [hn_cast]
        linarith
      exact_mod_cast h1
    · intro hn_neg hrep
      rcases hrep with ⟨m', n', hmn'⟩
      have hmn'_z : (m' : ℤ) * (A : ℤ) + (n' : ℤ) * (B : ℤ) = (m : ℤ) * (A : ℤ) + n * (B : ℤ) := by
        rw [← hseq]
        exact_mod_cast hmn'
      have hprod_eq : ((m' : ℤ) - (m : ℤ)) * (A : ℤ) = (B : ℤ) * (n - (n' : ℤ)) := by linarith
      have hdvd_diff : (B : ℤ) ∣ ((m' : ℤ) - (m : ℤ)) :=
        ⟨(n - (n' : ℤ)) * u + ((m' : ℤ) - (m : ℤ)) * v, by
          linear_combination ((m' : ℤ) - (m : ℤ)) * huv.symm + u * hprod_eq⟩
      obtain ⟨t, ht⟩ := hdvd_diff
      have htle : 0 ≤ t := by
        by_contra htneg
        push_neg at htneg
        have h1 : (m' : ℤ) - (m : ℤ) ≤ -(B : ℤ) := by nlinarith
        omega
      have hm_le : (m : ℤ) ≤ (m' : ℤ) := by nlinarith
      have hnb : 0 ≤ n * (B : ℤ) := by nlinarith
      have hneg : n * (B : ℤ) < 0 := by nlinarith
      linarith
  have hU_sub : U ⊆ (Finset.range (F + 1) : Set ℕ) := by
    intro s hs
    simp only [Finset.mem_coe, Finset.mem_range]
    obtain ⟨m, n, hmB, hseq⟩ := hrep_unique s
    have hn_neg : n < 0 := (hU_iff s m n hmB hseq).mp hs
    have hle_m : (m : ℤ) ≤ (B : ℤ) - 1 := by omega
    have hle_n : n ≤ -1 := by omega
    have hs_le : (s : ℤ) ≤ (F : ℤ) := by
      rw [hF_cast, hseq]
      nlinarith
    omega
  have hU_symm : ∀ s : ℕ, s ≤ F → (s ∈ U ↔ F - s ∉ U) := by
    intro s hsF
    obtain ⟨m, n, hmB, hseq⟩ := hrep_unique s
    have hFs_eq : ((F - s : ℕ) : ℤ) = ((B - 1 - m : ℕ) : ℤ) * (A : ℤ) + (-1 - n) * (B : ℤ) := by
      have h1 : ((F - s : ℕ) : ℤ) = (F : ℤ) - (s : ℤ) := by omega
      have h2 : ((B - 1 - m : ℕ) : ℤ) = (B : ℤ) - 1 - (m : ℤ) := by omega
      rw [h1, h2, hF_cast, hseq]
      ring
    have hm'_lt : B - 1 - m < B := by omega
    rw [hU_iff s m n hmB hseq, hU_iff (F - s) (B - 1 - m) (-1 - n) hm'_lt hFs_eq]
    omega
  classical
  let R : Finset ℕ := Finset.range (F + 1)
  let Uf : Finset ℕ := R.filter (fun s => s ∈ U)
  let Vf : Finset ℕ := R.filter (fun s => s ∉ U)
  have hU_eq_Uf : U = (Uf : Set ℕ) := by
    ext s
    simp only [Finset.mem_coe, Finset.mem_filter, Uf]
    exact ⟨fun hs => ⟨Finset.mem_coe.mp (hU_sub hs), hs⟩, fun h => h.2⟩
  have hcard_eq : Uf.card = Vf.card := by
    refine Finset.card_bij (fun s _ => F - s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range, Uf, Vf, R] at hs ⊢
      exact ⟨by omega, (hU_symm s (by omega)).mp hs.2⟩
    · intro s1 hs1 s2 hs2 heq
      simp only [Finset.mem_filter, Finset.mem_range, Uf, R] at hs1 hs2
      dsimp at heq
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range, Uf, Vf, R] at ht ⊢
      refine ⟨F - t, ⟨by omega, ?_⟩, by omega⟩
      have h := (hU_symm (F - t) (by omega)).mpr
      have hsub : F - (F - t) = t := by omega
      rw [hsub] at h
      exact h ht.2
  have hcard_sum : Uf.card + Vf.card = F + 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := R) (p := fun s => s ∈ U)
    simpa [Uf, Vf, R] using h
  change 2 * U.ncard = (A - 1) * (B - 1)
  rw [hU_eq_Uf, Set.ncard_coe_finset]
  have hF1 : F + 1 = (A - 1) * (B - 1) := by
    have hcast : ((F + 1 : ℕ) : ℤ) = (((A - 1) * (B - 1) : ℕ) : ℤ) := by
      have hA1 : ((A - 1 : ℕ) : ℤ) = (A : ℤ) - 1 := by omega
      have hB1 : ((B - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by omega
      push_cast
      rw [hF_cast, hA1, hB1]
      ring
    exact_mod_cast hcast
  omega

theorem putnam_1971_a5 (a b : ℤ)
    (hab : a > 0 ∧ b > 0 ∧ a > b)
    (pab : ℤ → ℤ → Prop)
    (hpab : ∀ x y, pab x y ↔
      {s : ℕ | ¬∃ m n : ℕ, m*x + n*y = s}.ncard = 35 ∧
      ¬∃ m n : ℕ, m*x + n*y = 58) :
    pab a b ↔ a = putnam_1971_a5_solution.1 ∧ b = putnam_1971_a5_solution.2 := by
  rw [hpab a b]
  let A : ℕ := a.toNat
  let B : ℕ := b.toNat
  have hA_eq : (A : ℤ) = a := by dsimp only [A]; omega
  have hB_eq : (B : ℤ) = b := by dsimp only [B]; omega
  have hAB_nat : 0 < B ∧ B < A := by omega
  have hrep_iff : ∀ s : ℕ, (∃ m n : ℕ, (m : ℤ) * a + (n : ℤ) * b = (s : ℤ)) ↔
      (∃ m n : ℕ, m * A + n * B = s) := by
    intro s
    constructor <;> rintro ⟨m, n, h⟩ <;> refine ⟨m, n, ?_⟩
    · rw [← hA_eq, ← hB_eq] at h
      exact_mod_cast h
    · rw [← hA_eq, ← hB_eq]
      exact_mod_cast h
  have hset_eq : {s : ℕ | ¬∃ m n : ℕ, (m : ℤ) * a + (n : ℤ) * b = (s : ℤ)} =
      {s : ℕ | ¬∃ m n : ℕ, m * A + n * B = s} := by
    ext s
    simp only [Set.mem_setOf_eq, hrep_iff]
  rw [hset_eq, show (58 : ℤ) = ((58 : ℕ) : ℤ) from rfl, hrep_iff 58]
  dsimp only [putnam_1971_a5_solution]
  constructor
  · rintro ⟨hcard, h58⟩
    have hB2 : 2 ≤ B := by
      by_contra hlt
      have hB1 : B = 1 := by omega
      have hempty : {s : ℕ | ¬∃ m n : ℕ, m * A + n * B = s} = ∅ := by
        ext s
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact ⟨0, s, by rw [hB1]; ring⟩
      rw [hempty, Set.ncard_empty] at hcard
      omega
    have hcop : Nat.Coprime A B := by
      by_contra hncop
      let d := Nat.gcd A B
      have hd2 : 2 ≤ d := by
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left B (by omega)
        have hd_ne1 : d ≠ 1 := hncop
        omega
      have hinf : {s : ℕ | ¬∃ m n : ℕ, m * A + n * B = s}.Infinite := by
        apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => d * k + 1)
        · intro k1 k2 h; dsimp at h; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (by omega)
        · intro k
          simp only [Set.mem_setOf_eq]
          rintro ⟨m, n, hmn⟩
          have hdA : d ∣ A := Nat.gcd_dvd_left A B
          have hdB : d ∣ B := Nat.gcd_dvd_right A B
          have hdsum : d ∣ m * A + n * B := dvd_add (dvd_mul_of_dvd_right hdA m) (dvd_mul_of_dvd_right hdB n)
          rw [hmn] at hdsum
          have hd1 : d ∣ 1 := (Nat.dvd_add_right (dvd_mul_right d k)).mp hdsum
          have := Nat.le_of_dvd one_pos hd1
          omega
      rw [hinf.ncard] at hcard
      omega
    have hprod70 : (A - 1) * (B - 1) = 70 := by
      have h2 := putnam_1971_a5_ncard_coprime hB2 hAB_nat.2 hcop
      omega
    have hB_le : B ≤ 9 := by
      by_contra hgt
      have : 9 * 9 ≤ (A - 1) * (B - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    interval_cases B
    · have hA71 : A = 71 := by omega
      exfalso; apply h58; exact ⟨0, 29, by omega⟩
    · have hA36 : A = 36 := by omega
      rw [hA36] at hcop; norm_num at hcop
    · omega
    · omega
    · have hA15 : A = 15 := by omega
      rw [hA15] at hcop; norm_num at hcop
    · omega
    · have hA11 : A = 11 := by omega
      exact ⟨by omega, by omega⟩
    · omega
  · rintro ⟨ha11, hb8⟩
    have hA11 : A = 11 := by omega
    have hB8 : B = 8 := by omega
    rw [hA11, hB8]
    constructor
    · have h2 := putnam_1971_a5_ncard_coprime (A := 11) (B := 8) (by omega) (by omega) (by decide)
      omega
    · rintro ⟨m, n, hmn⟩
      omega
