import Mathlib

theorem putnam_1998_a3 (f : ℝ → ℝ)
(hf : ContDiff ℝ 3 f)
: ∃ a : ℝ, (f a) * (deriv f a) * (iteratedDeriv 2 f a) * (iteratedDeriv 3 f a) ≥ 0 := by
  by_contra h
  push_neg at h
  have hf0_diff : Differentiable ℝ f := by
    have h0 := hf.differentiable_iteratedDeriv 0 (by norm_num)
    rwa [iteratedDeriv_zero] at h0
  have hf1_diff : Differentiable ℝ (deriv f) := by
    have h1 := hf.differentiable_iteratedDeriv 1 (by norm_num)
    rwa [iteratedDeriv_one] at h1
  have hf2_diff : Differentiable ℝ (iteratedDeriv 2 f) :=
    hf.differentiable_iteratedDeriv 2 (by norm_num)
  have hf3_cont : Continuous (iteratedDeriv 3 f) :=
    hf.continuous_iteratedDeriv 3 (by norm_num)
  have hf0_hasDeriv : ∀ x, HasDerivAt f (deriv f x) x := fun x => (hf0_diff x).hasDerivAt
  have hf1_hasDeriv : ∀ x, HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hf1_diff x).hasDerivAt
  have hf2_hasDeriv : ∀ x, HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
    intro x
    have h3 : iteratedDeriv 3 f x = deriv (iteratedDeriv 2 f) x := by
      rw [iteratedDeriv_succ]
    rw [h3]
    exact (hf2_diff x).hasDerivAt
  have hconst_sign : ∀ g : ℝ → ℝ, Continuous g → (∀ x, g x ≠ 0) →
      (∀ x, 0 < g x) ∨ (∀ x, g x < 0) := by
    intro g hg hne
    rcases lt_or_gt_of_ne (hne 0) with h0 | h0
    · right
      intro x
      by_contra hx
      push_neg at hx
      have hpos : 0 < g x := lt_of_le_of_ne hx (hne x).symm
      rcases le_total 0 x with hle | hle
      · obtain ⟨c, _, hc⟩ :=
          intermediate_value_Icc hle hg.continuousOn ⟨le_of_lt h0, le_of_lt hpos⟩
        exact hne c hc
      · obtain ⟨c, _, hc⟩ :=
          intermediate_value_Icc' hle hg.continuousOn ⟨le_of_lt h0, le_of_lt hpos⟩
        exact hne c hc
    · left
      intro x
      by_contra hx
      push_neg at hx
      have hneg : g x < 0 := lt_of_le_of_ne hx (hne x)
      rcases le_total 0 x with hle | hle
      · obtain ⟨c, _, hc⟩ :=
          intermediate_value_Icc' hle hg.continuousOn ⟨le_of_lt hneg, le_of_lt h0⟩
        exact hne c hc
      · obtain ⟨c, _, hc⟩ :=
          intermediate_value_Icc hle hg.continuousOn ⟨le_of_lt hneg, le_of_lt h0⟩
        exact hne c hc
  have hright_pos : ∀ (g g' : ℝ → ℝ) (c : ℝ),
      (∀ x, HasDerivAt g (g' x) x) → 0 < c → (∀ x ≥ 0, c ≤ g' x) → ∃ x, 0 < g x := by
    intro g g' c hg hc hge
    set b := max 1 ((-g 0 + 1) / c)
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope g g' hb_pos hg_cont.continuousOn (fun x _ => hg x)
    have hξ_ge : c ≤ g' ξ := hge ξ (le_of_lt hξ.1)
    have hgb : g b - g 0 = g' ξ * b := by
      have hne : b - 0 ≠ 0 := by linarith
      have := (eq_div_iff hne).mp hslope
      linarith
    have hcb : -g 0 + 1 ≤ c * b := by
      have h1 : (-g 0 + 1) / c ≤ b := le_max_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
      rwa [mul_div_cancel₀ (-g 0 + 1) (ne_of_gt hc)] at h2
    refine ⟨b, ?_⟩
    nlinarith
  have hleft_neg : ∀ (g g' : ℝ → ℝ) (c : ℝ),
      (∀ x, HasDerivAt g (g' x) x) → 0 < c → (∀ x ≤ 0, c ≤ g' x) → ∃ x, g x < 0 := by
    intro g g' c hg hc hge
    set a := -(max 1 ((g 0 + 1) / c))
    have ha_neg : a < 0 := by
      have : (1 : ℝ) ≤ max 1 ((g 0 + 1) / c) := le_max_left _ _
      linarith
    have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_hasDerivAt_eq_slope g g' ha_neg hg_cont.continuousOn (fun x _ => hg x)
    have hξ_ge : c ≤ g' ξ := hge ξ (le_of_lt hξ.2)
    have hga : g 0 - g a = g' ξ * (-a) := by
      have hne : 0 - a ≠ 0 := by linarith
      have := (eq_div_iff hne).mp hslope
      linarith
    have hca : g 0 + 1 ≤ c * (-a) := by
      have h1 : (g 0 + 1) / c ≤ -a := by
        have : (g 0 + 1) / c ≤ max 1 ((g 0 + 1) / c) := le_max_right _ _
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
      rwa [mul_div_cancel₀ (g 0 + 1) (ne_of_gt hc)] at h2
    refine ⟨a, ?_⟩
    nlinarith
  have hne0 : ∀ x, f x ≠ 0 := fun x hx => by
    have := h x
    rw [hx, zero_mul, zero_mul, zero_mul] at this
    exact lt_irrefl 0 this
  have hne1 : ∀ x, deriv f x ≠ 0 := fun x hx => by
    have := h x
    rw [hx, mul_zero, zero_mul, zero_mul] at this
    exact lt_irrefl 0 this
  have hne2 : ∀ x, iteratedDeriv 2 f x ≠ 0 := fun x hx => by
    have := h x
    rw [hx, mul_zero, zero_mul] at this
    exact lt_irrefl 0 this
  have hne3 : ∀ x, iteratedDeriv 3 f x ≠ 0 := fun x hx => by
    have := h x
    rw [hx, mul_zero] at this
    exact lt_irrefl 0 this
  have hs0 := hconst_sign f hf0_diff.continuous hne0
  have hs1 := hconst_sign (deriv f) hf1_diff.continuous hne1
  have hs2 := hconst_sign (iteratedDeriv 2 f) hf2_diff.continuous hne2
  have hs3 := hconst_sign (iteratedDeriv 3 f) hf3_cont hne3
  have h0 := h 0
  rcases hs3 with h3pos | h3neg <;> rcases hs2 with h2pos | h2neg
  · have h2mono : Monotone (iteratedDeriv 2 f) :=
      monotone_of_deriv_nonneg hf2_diff fun x => by
        rw [(hf2_hasDeriv x).deriv]
        exact le_of_lt (h3pos x)
    obtain ⟨x1, hx1⟩ := hright_pos (deriv f) (iteratedDeriv 2 f) (iteratedDeriv 2 f 0)
      hf1_hasDeriv (h2pos 0) (fun x hx => h2mono hx)
    have h1pos : ∀ x, 0 < deriv f x := hs1.resolve_right fun hneg => by linarith [hneg x1]
    have h1mono : Monotone (deriv f) :=
      monotone_of_deriv_nonneg hf1_diff fun x => by
        rw [(hf1_hasDeriv x).deriv]
        exact le_of_lt (h2pos x)
    obtain ⟨x0, hx0⟩ := hright_pos f (deriv f) (deriv f 0)
      hf0_hasDeriv (h1pos 0) (fun x hx => h1mono hx)
    have h0pos : ∀ x, 0 < f x := hs0.resolve_right fun hneg => by linarith [hneg x0]
    have hpos : 0 < f 0 * deriv f 0 * iteratedDeriv 2 f 0 * iteratedDeriv 3 f 0 :=
      mul_pos (mul_pos (mul_pos (h0pos 0) (h1pos 0)) (h2pos 0)) (h3pos 0)
    linarith
  · have h2mono : Monotone (iteratedDeriv 2 f) :=
      monotone_of_deriv_nonneg hf2_diff fun x => by
        rw [(hf2_hasDeriv x).deriv]
        exact le_of_lt (h3pos x)
    obtain ⟨x1, hx1⟩ := hleft_neg (fun x => -deriv f x) (fun x => -iteratedDeriv 2 f x)
      (-iteratedDeriv 2 f 0) (fun x => (hf1_hasDeriv x).neg) (neg_pos.mpr (h2neg 0))
      (fun x hx => neg_le_neg (h2mono hx))
    have h1pos : ∀ x, 0 < deriv f x := hs1.resolve_right fun hneg => by linarith [hneg x1]
    have h1anti : Antitone (deriv f) :=
      antitone_of_deriv_nonpos hf1_diff fun x => by
        rw [(hf1_hasDeriv x).deriv]
        exact le_of_lt (h2neg x)
    obtain ⟨x0, hx0⟩ := hleft_neg f (deriv f) (deriv f 0)
      hf0_hasDeriv (h1pos 0) (fun x hx => h1anti hx)
    have h0neg : ∀ x, f x < 0 := hs0.resolve_left fun hpos => by linarith [hpos x0]
    have hpos : 0 < f 0 * deriv f 0 * iteratedDeriv 2 f 0 * iteratedDeriv 3 f 0 :=
      mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (h0neg 0) (h1pos 0)) (h2neg 0))
        (h3pos 0)
    linarith
  · have h2anti : Antitone (iteratedDeriv 2 f) :=
      antitone_of_deriv_nonpos hf2_diff fun x => by
        rw [(hf2_hasDeriv x).deriv]
        exact le_of_lt (h3neg x)
    obtain ⟨x1, hx1⟩ := hleft_neg (deriv f) (iteratedDeriv 2 f) (iteratedDeriv 2 f 0)
      hf1_hasDeriv (h2pos 0) (fun x hx => h2anti hx)
    have h1neg : ∀ x, deriv f x < 0 := hs1.resolve_left fun hpos => by linarith [hpos x1]
    have h1mono : Monotone (deriv f) :=
      monotone_of_deriv_nonneg hf1_diff fun x => by
        rw [(hf1_hasDeriv x).deriv]
        exact le_of_lt (h2pos x)
    obtain ⟨x0, hx0⟩ := hleft_neg (fun x => -f x) (fun x => -deriv f x) (-deriv f 0)
      (fun x => (hf0_hasDeriv x).neg) (neg_pos.mpr (h1neg 0))
      (fun x hx => neg_le_neg (h1mono hx))
    have h0pos : ∀ x, 0 < f x := hs0.resolve_right fun hneg => by linarith [hneg x0]
    have hpos : 0 < f 0 * deriv f 0 * iteratedDeriv 2 f 0 * iteratedDeriv 3 f 0 :=
      mul_pos_of_neg_of_neg
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (h0pos 0) (h1neg 0)) (h2pos 0))
        (h3neg 0)
    linarith
  · have h2anti : Antitone (iteratedDeriv 2 f) :=
      antitone_of_deriv_nonpos hf2_diff fun x => by
        rw [(hf2_hasDeriv x).deriv]
        exact le_of_lt (h3neg x)
    obtain ⟨x1, hx1⟩ := hright_pos (fun x => -deriv f x) (fun x => -iteratedDeriv 2 f x)
      (-iteratedDeriv 2 f 0) (fun x => (hf1_hasDeriv x).neg) (neg_pos.mpr (h2neg 0))
      (fun x hx => neg_le_neg (h2anti hx))
    have h1neg : ∀ x, deriv f x < 0 := hs1.resolve_left fun hpos => by linarith [hpos x1]
    have h1anti : Antitone (deriv f) :=
      antitone_of_deriv_nonpos hf1_diff fun x => by
        rw [(hf1_hasDeriv x).deriv]
        exact le_of_lt (h2neg x)
    obtain ⟨x0, hx0⟩ := hright_pos (fun x => -f x) (fun x => -deriv f x) (-deriv f 0)
      (fun x => (hf0_hasDeriv x).neg) (neg_pos.mpr (h1neg 0))
      (fun x hx => neg_le_neg (h1anti hx))
    have h0neg : ∀ x, f x < 0 := hs0.resolve_left fun hpos => by linarith [hpos x0]
    have hpos : 0 < f 0 * deriv f 0 * iteratedDeriv 2 f 0 * iteratedDeriv 3 f 0 :=
      mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (h0neg 0) (h1neg 0)) (h2neg 0))
        (h3neg 0)
    linarith
