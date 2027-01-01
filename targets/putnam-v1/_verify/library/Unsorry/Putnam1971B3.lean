import Mathlib

open Set MvPolynomial

theorem putnam_1971_b3 (T : ℝ)
(hT : T > 0)
: MeasureTheory.volume {t : ℝ | t ≥ T ∧ Nat.floor t = 2 * (Nat.floor (t - T))} = 1 := by
  let m : ℕ := Nat.floor T
  let θ : ℝ := T - (m : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hT.le)
  have hθ1 : θ < 1 := by
    dsimp only [θ, m]
    linarith [Nat.lt_floor_add_one T]
  have hT_eq : T = (m : ℝ) + θ := by dsimp only [θ]; ring
  let I1 : Set ℝ := Ico (2 * (m : ℝ) + θ) (2 * (m : ℝ) + 1)
  let I2 : Set ℝ := Ico (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + θ)
  have hset_eq : {t : ℝ | t ≥ T ∧ Nat.floor t = 2 * (Nat.floor (t - T))} = I1 ∪ I2 := by
    ext t
    simp only [mem_setOf_eq, mem_union, mem_Ico, I1, I2]
    constructor
    · rintro ⟨htT, hfl⟩
      let k : ℕ := Nat.floor (t - T)
      have ht_nn : 0 ≤ t := by linarith
      have htT_nn : 0 ≤ t - T := by linarith
      have hk_le : (k : ℝ) ≤ t - T := Nat.floor_le htT_nn
      have hk_lt : t - T < (k : ℝ) + 1 := Nat.lt_floor_add_one (t - T)
      have h2k_le : ((2 * k : ℕ) : ℝ) ≤ t := by rw [← hfl]; exact Nat.floor_le ht_nn
      have h2k_lt : t < ((2 * k : ℕ) : ℝ) + 1 := by rw [← hfl]; exact Nat.lt_floor_add_one t
      push_cast at h2k_le h2k_lt
      have hm_le_k : m ≤ k := by
        have h1 : ((k + m : ℕ) : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : k + m < 2 * k + 1 := by exact_mod_cast h1
        omega
      have hk_le_m1 : k ≤ m + 1 := by
        have h1 : ((2 * k : ℕ) : ℝ) < ((k + m + 2 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : 2 * k < k + m + 2 := by exact_mod_cast h1
        omega
      have hk_cases : k = m ∨ k = m + 1 := by omega
      rcases hk_cases with hkm | hkm1
      · left
        have hkm_r : (k : ℝ) = (m : ℝ) := by exact_mod_cast hkm
        exact ⟨by linarith, by linarith⟩
      · right
        have hkm1_r : (k : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hkm1
        exact ⟨by linarith, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have htT : t ≥ T := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith
        have hfl_t : Nat.floor t = 2 * m := by
          rw [Nat.floor_eq_iff (by linarith)]
          push_cast
          exact ⟨by linarith, by linarith⟩
        have hfl_sub : Nat.floor (t - T) = m := by
          rw [Nat.floor_eq_iff (by linarith)]
          exact ⟨by linarith, by linarith⟩
        exact ⟨htT, by rw [hfl_t, hfl_sub]⟩
      · have htT : t ≥ T := by
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith
        have hfl_t : Nat.floor t = 2 * (m + 1) := by
          rw [Nat.floor_eq_iff (by linarith)]
          push_cast
          exact ⟨by linarith, by linarith⟩
        have hfl_sub : Nat.floor (t - T) = m + 1 := by
          rw [Nat.floor_eq_iff (by linarith)]
          push_cast
          exact ⟨by linarith, by linarith⟩
        exact ⟨htT, by rw [hfl_t, hfl_sub]⟩
  have hdisj : Disjoint I1 I2 := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [mem_Ico, I1, I2] at ht1 ht2
    linarith
  rw [hset_eq, MeasureTheory.measure_union hdisj measurableSet_Ico, Real.volume_Ico, Real.volume_Ico]
  have hlen1 : (2 * (m : ℝ) + 1) - (2 * (m : ℝ) + θ) = 1 - θ := by ring
  have hlen2 : (2 * (m : ℝ) + 2 + θ) - (2 * (m : ℝ) + 2) = θ := by ring
  rw [hlen1, hlen2, ← ENNReal.ofReal_add (by linarith) hθ0]
  norm_num
