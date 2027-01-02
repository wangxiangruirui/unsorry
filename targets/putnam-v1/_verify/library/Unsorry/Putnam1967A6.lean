import Mathlib

open Nat Topology Filter
abbrev putnam_1967_a6_solution : ℕ := 8

private lemma sign_mul_of_ne_zero {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hx' hy'), Real.sign_of_neg hx', Real.sign_of_neg hy']
    norm_num
  · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hx' hy'), Real.sign_of_neg hx', Real.sign_of_pos hy']
    norm_num
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hx' hy'), Real.sign_of_pos hx', Real.sign_of_neg hy']
    norm_num
  · rw [Real.sign_of_pos (mul_pos hx' hy'), Real.sign_of_pos hx', Real.sign_of_pos hy']
    norm_num

private lemma sign_linear_eq {c d u₁ u₂ : ℝ} (h₁ : c * u₁ + d ≠ 0) (h₂ : c * u₂ + d ≠ 0)
    (hcut : (if c = 0 then (0 : ℝ) else -d / c) < u₁ ↔ (if c = 0 then (0 : ℝ) else -d / c) < u₂) :
    Real.sign (c * u₁ + d) = Real.sign (c * u₂ + d) := by
  by_cases hc : c = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte] at hcut
    have h1 : c * u₁ + d = c * (u₁ - -d / c) := by field_simp; ring
    have h2 : c * u₂ + d = c * (u₂ - -d / c) := by field_simp; ring
    have hne1 : u₁ - -d / c ≠ 0 := by
      intro h; apply h₁; rw [h1, h, mul_zero]
    have hne2 : u₂ - -d / c ≠ 0 := by
      intro h; apply h₂; rw [h2, h, mul_zero]
    rw [h1, h2, sign_mul_of_ne_zero hc hne1, sign_mul_of_ne_zero hc hne2]
    congr 1
    by_cases hlt : -d / c < u₁
    · have hlt2 : -d / c < u₂ := hcut.mp hlt
      rw [Real.sign_of_pos (sub_pos.mpr hlt), Real.sign_of_pos (sub_pos.mpr hlt2)]
    · have hlt2 : ¬ (-d / c < u₂) := mt hcut.mpr hlt
      have hgt1 : u₁ < -d / c := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hne1 (sub_eq_zero.mpr heq))
      have hgt2 : u₂ < -d / c := lt_of_le_of_ne (not_lt.mp hlt2) (fun heq => hne2 (sub_eq_zero.mpr heq))
      rw [Real.sign_of_neg (sub_neg.mpr hgt1), Real.sign_of_neg (sub_neg.mpr hgt2)]

private lemma card_filter_lt_eq_iff {p : Fin 3 → ℝ} {u₁ u₂ : ℝ}
    (hcard : (Finset.univ.filter (fun k : Fin 3 => p k < u₁)).card =
             (Finset.univ.filter (fun k : Fin 3 => p k < u₂)).card) :
    ∀ k : Fin 3, p k < u₁ ↔ p k < u₂ := by
  rcases le_total u₁ u₂ with hle | hle
  · have hsub : Finset.univ.filter (fun k : Fin 3 => p k < u₁) ⊆
                Finset.univ.filter (fun k : Fin 3 => p k < u₂) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hk hle
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro k
    have := Finset.ext_iff.mp heq k
    simpa using this
  · have hsub : Finset.univ.filter (fun k : Fin 3 => p k < u₂) ⊆
                Finset.univ.filter (fun k : Fin 3 => p k < u₁) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hk hle
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)
    intro k
    have := Finset.ext_iff.mp heq k
    simpa using this.symm

private lemma upper_bound_encard (a b : Fin 4 → ℝ) (hD : a 0 * b 1 - a 1 * b 0 ≠ 0) :
    {s : Fin 4 → ℝ | ∃ x : Fin 4 → ℝ, (∀ i : Fin 4, x i ≠ 0) ∧
      (∑ i : Fin 4, a i * x i) = 0 ∧ (∑ i : Fin 4, b i * x i) = 0 ∧
      (∀ i : Fin 4, s i = Real.sign (x i))}.encard ≤ 8 := by
  set S := {s : Fin 4 → ℝ | ∃ x : Fin 4 → ℝ, (∀ i : Fin 4, x i ≠ 0) ∧
    (∑ i : Fin 4, a i * x i) = 0 ∧ (∑ i : Fin 4, b i * x i) = 0 ∧
    (∀ i : Fin 4, s i = Real.sign (x i))}
  set D := a 0 * b 1 - a 1 * b 0
  set c₀ := (a 1 * b 2 - a 2 * b 1) / D
  set d₀ := (a 1 * b 3 - a 3 * b 1) / D
  set c₁ := (a 2 * b 0 - a 0 * b 2) / D
  set d₁ := (a 3 * b 0 - a 0 * b 3) / D
  set p : Fin 3 → ℝ := ![if c₀ = 0 then 0 else -d₀ / c₀, if c₁ = 0 then 0 else -d₁ / c₁, 0]
  have hsolve : ∀ x : Fin 4 → ℝ, (∑ i : Fin 4, a i * x i) = 0 → (∑ i : Fin 4, b i * x i) = 0 →
      x 3 ≠ 0 →
      x 0 = (c₀ * (x 2 / x 3) + d₀) * x 3 ∧ x 1 = (c₁ * (x 2 / x 3) + d₁) * x 3 := by
    intro x ha hb hx3
    rw [Fin.sum_univ_four] at ha hb
    have h0 : D * x 0 = (a 1 * b 2 - a 2 * b 1) * x 2 + (a 1 * b 3 - a 3 * b 1) * x 3 := by
      dsimp only [D]
      linear_combination b 1 * ha - a 1 * hb
    have h1 : D * x 1 = (a 2 * b 0 - a 0 * b 2) * x 2 + (a 3 * b 0 - a 0 * b 3) * x 3 := by
      dsimp only [D]
      linear_combination a 0 * hb - b 0 * ha
    constructor
    · dsimp only [c₀, d₀]
      field_simp [hD, hx3]
      linarith
    · dsimp only [c₁, d₁]
      field_simp [hD, hx3]
      linarith
  let encode : S → Bool × Fin 4 := fun s =>
    let x := Classical.choose s.2
    let u := x 2 / x 3
    (decide (0 < x 3),
     ⟨(Finset.univ.filter (fun k : Fin 3 => p k < u)).card, by
       calc (Finset.univ.filter (fun k : Fin 3 => p k < u)).card
           ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_filter_le _ _
         _ = 3 := by simp
         _ < 4 := by norm_num⟩)
  have henc_inj : Function.Injective encode := by
    intro s₁ s₂ hφ
    have hx₁ := Classical.choose_spec s₁.2
    have hx₂ := Classical.choose_spec s₂.2
    set x₁ := Classical.choose s₁.2
    set x₂ := Classical.choose s₂.2
    set u₁ := x₁ 2 / x₁ 3
    set u₂ := x₂ 2 / x₂ 3
    have hb_eq : decide (0 < x₁ 3) = decide (0 < x₂ 3) := congrArg Prod.fst hφ
    have hc_eq : (Finset.univ.filter (fun k : Fin 3 => p k < u₁)).card =
                 (Finset.univ.filter (fun k : Fin 3 => p k < u₂)).card :=
      congrArg (fun q => q.2.val) hφ
    have hcuts := card_filter_lt_eq_iff hc_eq
    have hs3 : Real.sign (x₁ 3) = Real.sign (x₂ 3) := by
      have hiff : 0 < x₁ 3 ↔ 0 < x₂ 3 := by simpa using hb_eq
      rcases lt_or_gt_of_ne (hx₁.1 3) with h1 | h1
      · have h2 : x₂ 3 < 0 := lt_of_le_of_ne (not_lt.mp (mt hiff.mpr (not_lt.mpr h1.le))) (hx₂.1 3)
        rw [Real.sign_of_neg h1, Real.sign_of_neg h2]
      · have h2 : 0 < x₂ 3 := hiff.mp h1
        rw [Real.sign_of_pos h1, Real.sign_of_pos h2]
    have hsol1 := hsolve x₁ hx₁.2.1 hx₁.2.2.1 (hx₁.1 3)
    have hsol2 := hsolve x₂ hx₂.2.1 hx₂.2.2.1 (hx₂.1 3)
    have hf0_1 : c₀ * u₁ + d₀ ≠ 0 := by
      intro h; exact hx₁.1 0 (by rw [hsol1.1, h, zero_mul])
    have hf0_2 : c₀ * u₂ + d₀ ≠ 0 := by
      intro h; exact hx₂.1 0 (by rw [hsol2.1, h, zero_mul])
    have hf1_1 : c₁ * u₁ + d₁ ≠ 0 := by
      intro h; exact hx₁.1 1 (by rw [hsol1.2, h, zero_mul])
    have hf1_2 : c₁ * u₂ + d₁ ≠ 0 := by
      intro h; exact hx₂.1 1 (by rw [hsol2.2, h, zero_mul])
    have hu1 : u₁ ≠ 0 := div_ne_zero (hx₁.1 2) (hx₁.1 3)
    have hu2 : u₂ ≠ 0 := div_ne_zero (hx₂.1 2) (hx₂.1 3)
    have hsign0 : Real.sign (c₀ * u₁ + d₀) = Real.sign (c₀ * u₂ + d₀) :=
      sign_linear_eq hf0_1 hf0_2 (by simpa [p] using hcuts 0)
    have hsign1 : Real.sign (c₁ * u₁ + d₁) = Real.sign (c₁ * u₂ + d₁) :=
      sign_linear_eq hf1_1 hf1_2 (by simpa [p] using hcuts 1)
    have hsign2 : Real.sign u₁ = Real.sign u₂ := by
      have hcut2 : (0 : ℝ) < u₁ ↔ (0 : ℝ) < u₂ := by simpa [p] using hcuts 2
      rcases lt_or_gt_of_ne hu1 with h1 | h1
      · have h2 : u₂ < 0 := lt_of_le_of_ne (not_lt.mp (mt hcut2.mpr (not_lt.mpr h1.le))) hu2
        rw [Real.sign_of_neg h1, Real.sign_of_neg h2]
      · have h2 : 0 < u₂ := hcut2.mp h1
        rw [Real.sign_of_pos h1, Real.sign_of_pos h2]
    apply Subtype.ext
    funext i
    rw [hx₁.2.2.2 i, hx₂.2.2.2 i]
    fin_cases i
    · change Real.sign (x₁ 0) = Real.sign (x₂ 0)
      rw [hsol1.1, hsol2.1, sign_mul_of_ne_zero hf0_1 (hx₁.1 3),
          sign_mul_of_ne_zero hf0_2 (hx₂.1 3), hsign0, hs3]
    · change Real.sign (x₁ 1) = Real.sign (x₂ 1)
      rw [hsol1.2, hsol2.2, sign_mul_of_ne_zero hf1_1 (hx₁.1 3),
          sign_mul_of_ne_zero hf1_2 (hx₂.1 3), hsign1, hs3]
    · change Real.sign (x₁ 2) = Real.sign (x₂ 2)
      have hx2_1 : x₁ 2 = u₁ * x₁ 3 := (div_mul_cancel₀ (x₁ 2) (hx₁.1 3)).symm
      have hx2_2 : x₂ 2 = u₂ * x₂ 3 := (div_mul_cancel₀ (x₂ 2) (hx₂.1 3)).symm
      rw [hx2_1, hx2_2, sign_mul_of_ne_zero hu1 (hx₁.1 3),
          sign_mul_of_ne_zero hu2 (hx₂.1 3), hsign2, hs3]
    · change Real.sign (x₁ 3) = Real.sign (x₂ 3)
      exact hs3
  have hle : ENat.card S ≤ ENat.card (Bool × Fin 4) :=
    ENat.card_le_card_of_injective henc_inj
  have h8 : ENat.card (Bool × Fin 4) = 8 := by simp
  rw [h8] at hle
  exact hle

theorem putnam_1967_a6 (abneq0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Prop)
(habneq0 : abneq0 = (fun a b : Fin 4 → ℝ => a 0 * b 1 - a 1 * b 0 ≠ 0))
(numtuples : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℕ)
(hnumtuples : ∀ a b : Fin 4 → ℝ, numtuples a b = {s : Fin 4 → ℝ | ∃ x : Fin 4 → ℝ, (∀ i : Fin 4, x i ≠ 0) ∧ (∑ i : Fin 4, a i * x i) = 0 ∧ (∑ i : Fin 4, b i * x i) = 0 ∧ (∀ i : Fin 4, s i = Real.sign (x i))}.encard)
: (∃ a b : Fin 4 → ℝ, abneq0 a b ∧ numtuples a b = putnam_1967_a6_solution) ∧ (∀ a b : Fin 4 → ℝ, abneq0 a b → numtuples a b ≤ putnam_1967_a6_solution) := by
  have hub : ∀ a b : Fin 4 → ℝ, abneq0 a b → numtuples a b ≤ 8 := by
    intro a b hab
    rw [habneq0] at hab
    have h1 := upper_bound_encard a b hab
    rw [← hnumtuples a b] at h1
    exact Nat.cast_le.mp h1
  refine ⟨?_, hub⟩
  let a : Fin 4 → ℝ := ![1, 0, -1, 1]
  let b : Fin 4 → ℝ := ![0, 1, -1, -1]
  have hab : abneq0 a b := by
    rw [habneq0]
    norm_num [a, b]
  refine ⟨a, b, hab, ?_⟩
  apply le_antisymm (hub a b hab)
  set S := {s : Fin 4 → ℝ | ∃ x : Fin 4 → ℝ, (∀ i : Fin 4, x i ≠ 0) ∧
    (∑ i : Fin 4, a i * x i) = 0 ∧ (∑ i : Fin 4, b i * x i) = 0 ∧
    (∀ i : Fin 4, s i = Real.sign (x i))}
  let xs : Fin 8 → Fin 4 → ℝ :=
    ![ ![-6, -2, -4, 2],
       ![-3, 1, -1, 2],
       ![-1, 3, 1, 2],
       ![2, 6, 4, 2],
       ![6, 2, 4, -2],
       ![3, -1, 1, -2],
       ![1, -3, -1, -2],
       ![-2, -6, -4, -2] ]
  let sigsZ : Fin 8 → Fin 4 → ℤ :=
    ![ ![-1, -1, -1, 1],
       ![-1, 1, -1, 1],
       ![-1, 1, 1, 1],
       ![1, 1, 1, 1],
       ![1, 1, 1, -1],
       ![1, -1, 1, -1],
       ![1, -1, -1, -1],
       ![-1, -1, -1, -1] ]
  let sigs : Fin 8 → Fin 4 → ℝ := fun k i => (sigsZ k i : ℝ)
  have hmem : ∀ k : Fin 8, sigs k ∈ S := by
    intro k
    refine ⟨xs k, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases k <;> fin_cases i <;> simp [xs]
    · fin_cases k <;> (simp [Fin.sum_univ_four, a, xs]; norm_num)
    · fin_cases k <;> (simp [Fin.sum_univ_four, b, xs]; norm_num)
    · intro i
      fin_cases k <;> fin_cases i <;> simp [sigs, sigsZ, xs, Real.sign_of_pos, Real.sign_of_neg]
  let ψ : Fin 8 → S := fun k => ⟨sigs k, hmem k⟩
  have hsigsZ_inj : ∀ j k : Fin 8, (∀ i : Fin 4, sigsZ j i = sigsZ k i) → j = k := by decide
  have hψ_inj : Function.Injective ψ := by
    intro j k hjk
    have hval : sigs j = sigs k := congrArg Subtype.val hjk
    apply hsigsZ_inj j k
    intro i
    have hi : (sigsZ j i : ℝ) = (sigsZ k i : ℝ) := congrFun hval i
    exact_mod_cast hi
  have hge : ENat.card (Fin 8) ≤ ENat.card S :=
    ENat.card_le_card_of_injective hψ_inj
  have h8 : ENat.card (Fin 8) = 8 := by simp
  rw [h8] at hge
  have hge' : (8 : ℕ∞) ≤ S.encard := hge
  rw [← hnumtuples a b] at hge'
  exact Nat.cast_le.mp hge'
