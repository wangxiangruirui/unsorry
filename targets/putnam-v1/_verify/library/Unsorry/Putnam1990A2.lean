import Mathlib

open Filter Topology Nat
abbrev putnam_1990_a2_solution : Prop := True

theorem putnam_1990_a2 (numform : ℝ → Prop)
  (hnumform : ∀ x : ℝ, numform x ↔ ∃ n m : ℕ, x = n ^ ((1 : ℝ) / 3) - m ^ ((1 : ℝ) / 3)) :
  putnam_1990_a2_solution ↔
  (∃ s : ℕ → ℝ,
    (∀ i : ℕ, numform (s i)) ∧
    Tendsto s atTop (𝓝 (Real.sqrt 2))) := by
  simp only [putnam_1990_a2_solution, true_iff]
  let n : ℕ → ℕ := fun k => Nat.floor ((((k : ℝ) + 1) + Real.sqrt 2) ^ 3)
  let m : ℕ → ℕ := fun k => (k + 1) ^ 3
  let s : ℕ → ℝ := fun k => (n k : ℝ) ^ ((1 : ℝ) / 3) - (m k : ℝ) ^ ((1 : ℝ) / 3)
  refine ⟨s, fun i => (hnumform (s i)).mpr ⟨n i, m i, rfl⟩, ?_⟩
  have hbounds : ∀ k : ℕ, Real.sqrt 2 - 1 / ((k : ℝ) + 1) ≤ s k ∧ s k ≤ Real.sqrt 2 := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    set a : ℝ := ((k : ℝ) + 1) + Real.sqrt 2
    have ha_ge : (k : ℝ) + 1 ≤ a := by dsimp only [a]; linarith
    have ha_ge1 : (1 : ℝ) ≤ a := le_trans hk1 ha_ge
    have ha_nn : 0 ≤ a := by linarith
    have hm_eq : (m k : ℝ) ^ ((1 : ℝ) / 3) = (k : ℝ) + 1 := by
      have hm_cast : (m k : ℝ) = ((k : ℝ) + 1) ^ (3 : ℕ) := by
        dsimp only [m]; push_cast; rfl
      rw [hm_cast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    set b : ℝ := (n k : ℝ) ^ ((1 : ℝ) / 3)
    have hb_nn : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hb3 : b ^ 3 = (n k : ℝ) := by
      dsimp only [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hle3 : b ^ 3 ≤ a ^ 3 := by
      rw [hb3]
      exact Nat.floor_le (by positivity)
    have hlt3 : a ^ 3 < b ^ 3 + 1 := by
      rw [hb3]
      exact Nat.lt_floor_add_one (a ^ 3)
    have hba : b ≤ a := by
      by_contra h
      push_neg at h
      have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
      nlinarith
    have hfac : (a - b) * (a ^ 2 + a * b + b ^ 2) = a ^ 3 - b ^ 3 := by ring
    have hquad_ge : (k : ℝ) + 1 ≤ a ^ 2 + a * b + b ^ 2 := by
      have ha2 : a ≤ a ^ 2 := by nlinarith
      nlinarith [mul_nonneg ha_nn hb_nn, sq_nonneg b]
    have hab_le : a - b ≤ 1 / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ (by linarith)]
      have h1 : (a - b) * ((k : ℝ) + 1) ≤ (a - b) * (a ^ 2 + a * b + b ^ 2) :=
        mul_le_mul_of_nonneg_left hquad_ge (sub_nonneg.mpr hba)
      linarith
    have hs_eq : s k = b - ((k : ℝ) + 1) := by
      dsimp only [s, b]; rw [hm_eq]
    have hdiff : Real.sqrt 2 - s k = a - b := by
      rw [hs_eq]; dsimp only [a]; ring
    exact ⟨by linarith, by linarith⟩
  have hlo : Tendsto (fun k : ℕ => Real.sqrt 2 - 1 / ((k : ℝ) + 1)) atTop (𝓝 (Real.sqrt 2)) := by
    have hdiv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (tendsto_const_nhds (x := Real.sqrt 2)).sub hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun k => (hbounds k).1) (fun k => (hbounds k).2)
