import Mathlib

noncomputable abbrev putnam_1977_a1_solution : ℝ := -7 / 8

theorem putnam_1977_a1 (y : ℝ → ℝ)
(hy : y = fun x ↦ 2 * x ^ 4 + 7 * x ^ 3 + 3 * x - 5)
(S : Finset ℝ)
(hS : S.card = 4)
: (Collinear ℝ {P : Fin 2 → ℝ | P 0 ∈ S ∧ P 1 = y (P 0)} → (∑ x ∈ S, x) / 4 = putnam_1977_a1_solution) := by
  intro hcol
  obtain ⟨a, S1, ha, rfl, hS1⟩ := Finset.card_eq_succ.mp hS
  obtain ⟨b, S2, hb, rfl, hS2⟩ := Finset.card_eq_succ.mp hS1
  obtain ⟨c, S3, hc, rfl, hS3⟩ := Finset.card_eq_succ.mp hS2
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp hS3
  have hab : a ≠ b := fun h => ha (by simp [h])
  have hac : a ≠ c := fun h => ha (by simp [h])
  have had : a ≠ d := fun h => ha (by simp [h])
  have hbc : b ≠ c := fun h => hb (by simp [h])
  have hbd : b ≠ d := fun h => hb (by simp [h])
  have hcd : c ≠ d := fun h => hc (by simp [h])
  obtain ⟨p0, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  have hpt : ∀ x ∈ ({a, b, c, d} : Finset ℝ),
      ∃ r : ℝ, x = r * v 0 + p0 0 ∧ y x = r * v 1 + p0 1 := by
    intro x hx
    have hmem : (![x, y x] : Fin 2 → ℝ) ∈
        {P : Fin 2 → ℝ | P 0 ∈ insert a (insert b (insert c ({d} : Finset ℝ))) ∧ P 1 = y (P 0)} := by
      exact ⟨hx, rfl⟩
    obtain ⟨r, hr⟩ := hv ![x, y x] hmem
    refine ⟨r, ?_, ?_⟩
    · have h0 := congrFun hr 0
      simpa [vadd_eq_add] using h0
    · have h1 := congrFun hr 1
      simpa [vadd_eq_add] using h1
  obtain ⟨ra, hra0, hra1⟩ := hpt a (by simp)
  obtain ⟨rb, hrb0, hrb1⟩ := hpt b (by simp)
  obtain ⟨rc, hrc0, hrc1⟩ := hpt c (by simp)
  obtain ⟨rd, hrd0, hrd1⟩ := hpt d (by simp)
  have hv0 : v 0 ≠ 0 := by
    intro hzero
    apply hab
    rw [hra0, hrb0, hzero]
    ring
  let m : ℝ := v 1 / v 0
  let k : ℝ := p0 1 - m * p0 0
  have hline : ∀ x r : ℝ, x = r * v 0 + p0 0 → y x = r * v 1 + p0 1 →
      2 * x ^ 4 + 7 * x ^ 3 + 3 * x - 5 = m * x + k := by
    intro x r hx0 hx1
    have hfx : y x = 2 * x ^ 4 + 7 * x ^ 3 + 3 * x - 5 := by rw [hy]
    rw [← hfx, hx1, hx0]
    dsimp only [m, k]
    field_simp
    ring
  have hfa := hline a ra hra0 hra1
  have hfb := hline b rb hrb0 hrb1
  have hfc := hline c rc hrc0 hrc1
  have hfd := hline d rd hrd0 hrd1
  have hdiv1 : ∀ u w : ℝ, u ≠ w →
      2 * u ^ 4 + 7 * u ^ 3 + 3 * u - 5 = m * u + k →
      2 * w ^ 4 + 7 * w ^ 3 + 3 * w - 5 = m * w + k →
      2 * (u ^ 3 + u ^ 2 * w + u * w ^ 2 + w ^ 3) + 7 * (u ^ 2 + u * w + w ^ 2) + (3 - m) = 0 := by
    intro u w huw hu hw
    have hmul : (u - w) * (2 * (u ^ 3 + u ^ 2 * w + u * w ^ 2 + w ^ 3) +
        7 * (u ^ 2 + u * w + w ^ 2) + (3 - m)) = 0 := by
      linear_combination hu - hw
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr huw)
  have gab := hdiv1 a b hab hfa hfb
  have gac := hdiv1 a c hac hfa hfc
  have gad := hdiv1 a d had hfa hfd
  have hdiv2 : ∀ u w : ℝ, u ≠ w →
      2 * (a ^ 3 + a ^ 2 * u + a * u ^ 2 + u ^ 3) + 7 * (a ^ 2 + a * u + u ^ 2) + (3 - m) = 0 →
      2 * (a ^ 3 + a ^ 2 * w + a * w ^ 2 + w ^ 3) + 7 * (a ^ 2 + a * w + w ^ 2) + (3 - m) = 0 →
      2 * (a ^ 2 + a * u + a * w + u ^ 2 + u * w + w ^ 2) + 7 * (a + u + w) = 0 := by
    intro u w huw hu hw
    have hmul : (u - w) * (2 * (a ^ 2 + a * u + a * w + u ^ 2 + u * w + w ^ 2) +
        7 * (a + u + w)) = 0 := by
      linear_combination hu - hw
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr huw)
  have habc := hdiv2 b c hbc gab gac
  have habd := hdiv2 b d hbd gab gad
  have hmul3 : (c - d) * (2 * (a + b + c + d) + 7) = 0 := by
    linear_combination habc - habd
  have hsum : 2 * (a + b + c + d) + 7 = 0 :=
    (mul_eq_zero.mp hmul3).resolve_left (sub_ne_zero.mpr hcd)
  have hcard_sum : ∑ x ∈ insert a (insert b (insert c {d})), x = a + b + c + d := by
    simp [Finset.sum_insert, ha, hb, hc]
    ring
  rw [hcard_sum, putnam_1977_a1_solution]
  linarith
