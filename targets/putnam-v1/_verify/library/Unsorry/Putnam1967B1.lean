import Mathlib

open Nat Topology Filter

private def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private lemma circle_det2_trig (a b c : ℝ) :
    (Real.cos b - Real.cos a) * (Real.sin c - Real.sin a) -
    (Real.sin b - Real.sin a) * (Real.cos c - Real.cos a) =
    4 * Real.sin ((b - a) / 2) * Real.sin ((c - b) / 2) * Real.sin ((c - a) / 2) := by
  have h1 : (Real.cos b - Real.cos a) * (Real.sin c - Real.sin a) -
      (Real.sin b - Real.sin a) * (Real.cos c - Real.cos a) =
      Real.sin (b - a) + Real.sin (c - b) - Real.sin (c - a) := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]
    ring
  rw [h1]
  set x := (b - a) / 2
  set y := (c - b) / 2
  have hba : b - a = 2 * x := by dsimp only [x]; ring
  have hcb : c - b = 2 * y := by dsimp only [y]; ring
  have hca : c - a = 2 * (x + y) := by dsimp only [x, y]; ring
  have hca2 : (c - a) / 2 = x + y := by dsimp only [x, y]; ring
  rw [hca2, hba, hcb, hca, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul,
      Real.sin_add, Real.cos_add]
  have hx := Real.sin_sq_add_cos_sq x
  have hy := Real.sin_sq_add_cos_sq y
  linear_combination
    -2 * Real.sin x * Real.cos x * hy - 2 * Real.sin y * Real.cos y * hx

private lemma exp_I_eq_omega_iff {δ : ℝ} (hlo : 0 < δ) (hhi : δ < 2 * Real.pi) :
    Complex.exp (δ * Complex.I) = ⟨1 / 2, Real.sqrt 3 / 2⟩ → δ = Real.pi / 3 := by
  intro h
  have hω : (⟨1 / 2, Real.sqrt 3 / 2⟩ : ℂ) = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp
  rw [hω, Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨k, hk⟩
  have him := congrArg Complex.im hk
  simp at him
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
  have hk_lt_z : k < 1 := by exact_mod_cast hk_lt
  have hk_gt_z : -1 < k := by exact_mod_cast hk_gt
  have hk0 : k = 0 := by omega
  subst hk0
  simpa using him

private lemma exp_I_eq_omegaBar_iff {δ : ℝ} (hlo : 0 < δ) (hhi : δ < 2 * Real.pi) :
    Complex.exp (δ * Complex.I) = ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ → δ = 5 * Real.pi / 3 := by
  intro h
  have hω : (⟨1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) = Complex.exp ((5 * Real.pi / 3 : ℝ) * Complex.I) := by
    have hcos : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
      have : 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_two_pi_sub, Real.cos_pi_div_three]
    have hsin : Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      have : 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_two_pi_sub, Real.sin_pi_div_three]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    apply Complex.ext <;> simp
  rw [hω, Complex.exp_eq_exp_iff_exists_int] at h
  rcases h with ⟨k, hk⟩
  have him := congrArg Complex.im hk
  simp at him
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
  have hk_lt_z : k < 1 := by exact_mod_cast hk_lt
  have hk_gt_z : -1 < k := by exact_mod_cast hk_gt
  have hk0 : k = 0 := by omega
  subst hk0
  simpa using him

private lemma zmod6_adj_perm (σ : ZMod 6 ≃ ZMod 6)
    (hadj : ∀ k : ZMod 6, σ k + 1 = σ (k + 1) ∨ σ k = σ (k + 1) + 1) :
    (∀ k : ZMod 6, σ (k + 1) = σ k + 1) ∨ (∀ k : ZMod 6, σ (k + 1) = σ k - 1) := by
  have hstep_pos : ∀ k : ZMod 6, σ (k + 1) = σ k + 1 → σ (k + 1 + 1) = σ (k + 1) + 1 := by
    intro k hk
    rcases hadj (k + 1) with h | h
    · exact h.symm
    · exfalso
      have heq : σ (k + 1 + 1) = σ k := by
        have h1 : σ (k + 1 + 1) + 1 = σ k + 1 := by rw [← h, hk]
        exact add_right_cancel h1
      have h2 : k + 1 + 1 = k := σ.injective heq
      have h20 : (2 : ZMod 6) = 0 := by linear_combination h2
      exact absurd h20 (by decide)
  have hstep_neg : ∀ k : ZMod 6, σ (k + 1) = σ k - 1 → σ (k + 1 + 1) = σ (k + 1) - 1 := by
    intro k hk
    rcases hadj (k + 1) with h | h
    · exfalso
      have heq : σ (k + 1 + 1) = σ k := by rw [← h, hk, sub_add_cancel]
      have h2 : k + 1 + 1 = k := σ.injective heq
      have h20 : (2 : ZMod 6) = 0 := by linear_combination h2
      exact absurd h20 (by decide)
    · exact eq_sub_of_add_eq h.symm
  rcases hadj 0 with h0 | h0
  · left
    have h0' : σ (0 + 1) = σ 0 + 1 := h0.symm
    have h1 : σ (1 + 1) = σ 1 + 1 := hstep_pos 0 h0'
    have h2 : σ (2 + 1) = σ 2 + 1 := hstep_pos 1 h1
    have h3 : σ (3 + 1) = σ 3 + 1 := hstep_pos 2 h2
    have h4 : σ (4 + 1) = σ 4 + 1 := hstep_pos 3 h3
    have h5 : σ (5 + 1) = σ 5 + 1 := hstep_pos 4 h4
    intro k; fin_cases k <;> assumption
  · right
    have h0' : σ (0 + 1) = σ 0 - 1 := eq_sub_of_add_eq h0.symm
    have h1 : σ (1 + 1) = σ 1 - 1 := hstep_neg 0 h0'
    have h2 : σ (2 + 1) = σ 2 - 1 := hstep_neg 1 h1
    have h3 : σ (3 + 1) = σ 3 - 1 := hstep_neg 2 h2
    have h4 : σ (4 + 1) = σ 4 - 1 := hstep_neg 3 h3
    have h5 : σ (5 + 1) = σ 5 - 1 := hstep_neg 4 h4
    intro k; fin_cases k <;> assumption

private lemma not_mem_interior_of_halfplane {S : Set (EuclideanSpace ℝ (Fin 2))}
    {u v X : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v)
    (hS : ∀ Y ∈ S, 0 ≤ det2 (v - u) (Y - u))
    (hX : det2 (v - u) (X - u) = 0) :
    X ∉ interior (convexHull ℝ S) := by
  intro hint
  have hconv_sub : convexHull ℝ S ⊆ {Y | 0 ≤ det2 (v - u) (Y - u)} := by
    apply convexHull_min hS
    intro A hA B hB s t hs ht hst
    show 0 ≤ det2 (v - u) ((s • A + t • B) - u)
    have hlin : det2 (v - u) ((s • A + t • B) - u) =
        s * det2 (v - u) (A - u) + t * det2 (v - u) (B - u) := by
      simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hs' : s = 1 - t := by linarith
      rw [hs']; ring
    rw [hlin]
    exact add_nonneg (mul_nonneg hs hA) (mul_nonneg ht hB)
  have hX_int : X ∈ interior {Y | 0 ≤ det2 (v - u) (Y - u)} :=
    interior_mono hconv_sub hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hX_int
  rcases hX_int with ⟨ε, hε, hball⟩
  let n : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(v - u) 1, -((v - u) 0)]
  have hn_sq : ‖n‖ ^ 2 = (v - u) 0 ^ 2 + (v - u) 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [n]
    ring
  have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hn_pos : 0 < ‖n‖ := by
    have hsq_pos : 0 < ‖n‖ ^ 2 := by
      rw [hn_sq]
      by_contra hle
      push_neg at hle
      have h0 : (v - u) 0 = 0 := by nlinarith
      have h1 : (v - u) 1 = 0 := by nlinarith
      apply hvu_ne; ext i; fin_cases i <;> assumption
    nlinarith [norm_nonneg n]
  let Y : EuclideanSpace ℝ (Fin 2) := X + (ε / (2 * ‖n‖)) • n
  have hY_ball : Y ∈ Metric.ball X ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : Y - X = (ε / (2 * ‖n‖)) • n := by simp [Y]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ε / (2 * ‖n‖) * ‖n‖ = ε / 2 := by field_simp [hn_pos.ne']
    linarith
  have hY_ge : 0 ≤ det2 (v - u) (Y - u) := hball hY_ball
  have hdet_Y : det2 (v - u) (Y - u) = -(ε / (2 * ‖n‖)) * ((v - u) 0 ^ 2 + (v - u) 1 ^ 2) := by
    have hYX : Y - u = (X - u) + (ε / (2 * ‖n‖)) • n := by simp [Y]; abel
    rw [hYX]
    have hexp : det2 (v - u) ((X - u) + (ε / (2 * ‖n‖)) • n) =
        det2 (v - u) (X - u) + (ε / (2 * ‖n‖)) * det2 (v - u) n := by
      simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hexp, hX, zero_add]
    simp only [det2, n, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hdet_Y, ← hn_sq] at hY_ge
  have hneg : -(ε / (2 * ‖n‖)) * ‖n‖ ^ 2 < 0 := by
    have : 0 < ε / (2 * ‖n‖) * ‖n‖ ^ 2 := by positivity
    linarith
  linarith

private lemma circle_chord_sin_nonneg {α : Fin 6 → ℝ}
    (hα_strict : StrictMono α)
    (hα_bounds : ∀ k : Fin 6, -Real.pi < α k ∧ α k ≤ Real.pi)
    (kf kf1 mf : Fin 6) (hkf1_val : kf1.val = (kf.val + 1) % 6) :
    0 ≤ 4 * Real.sin ((α kf1 - α kf) / 2) *
      Real.sin ((α mf - α kf1) / 2) * Real.sin ((α mf - α kf) / 2) := by
  have hb_kf := hα_bounds kf
  have hb_kf1 := hα_bounds kf1
  have hb_mf := hα_bounds mf
  by_cases hlt5 : kf.val < 5
  · have hkf1_eq : kf1.val = kf.val + 1 := by rw [hkf1_val, Nat.mod_eq_of_lt (by omega)]
    have hα_lt : α kf < α kf1 := hα_strict (show kf.val < kf1.val by omega)
    have hs1 : 0 < Real.sin ((α kf1 - α kf) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    by_cases hcase : mf.val ≤ kf.val
    · have hle1 : α mf ≤ α kf := hα_strict.monotone hcase
      have hlt2 : α mf < α kf1 := lt_of_le_of_lt hle1 hα_lt
      have hs2 : Real.sin ((α mf - α kf1) / 2) < 0 := by
        have hpos : 0 < Real.sin ((α kf1 - α mf) / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have hneg : (α mf - α kf1) / 2 = -((α kf1 - α mf) / 2) := by ring
        rw [hneg, Real.sin_neg]; linarith
      have hs3 : Real.sin ((α mf - α kf) / 2) ≤ 0 := by
        have hnn : 0 ≤ Real.sin ((α kf - α mf) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hneg : (α mf - α kf) / 2 = -((α kf - α mf) / 2) := by ring
        rw [hneg, Real.sin_neg]; linarith
      have h23 : 0 ≤ Real.sin ((α mf - α kf1) / 2) * Real.sin ((α mf - α kf) / 2) :=
        mul_nonneg_of_nonpos_of_nonpos hs2.le hs3
      have h1 : 0 ≤ 4 * Real.sin ((α kf1 - α kf) / 2) := by linarith
      rw [mul_assoc]
      exact mul_nonneg h1 h23
    · have hge2 : kf1.val ≤ mf.val := by omega
      have hge_α : α kf1 ≤ α mf := hα_strict.monotone hge2
      have hs2 : 0 ≤ Real.sin ((α mf - α kf1) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hs3 : 0 ≤ Real.sin ((α mf - α kf) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      exact mul_nonneg (mul_nonneg (by linarith) hs2) hs3
  · have hkf_eq : kf.val = 5 := by have := kf.isLt; omega
    have hkf1_eq : kf1.val = 0 := by rw [hkf1_val, hkf_eq]
    have hα_lt : α kf1 < α kf := hα_strict (show kf1.val < kf.val by omega)
    have hle_kf : α mf ≤ α kf := hα_strict.monotone (show mf.val ≤ kf.val by have := mf.isLt; omega)
    have hge_kf1 : α kf1 ≤ α mf := hα_strict.monotone (show kf1.val ≤ mf.val by omega)
    have hs1 : Real.sin ((α kf1 - α kf) / 2) < 0 := by
      have hpos : 0 < Real.sin ((α kf - α kf1) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hneg : (α kf1 - α kf) / 2 = -((α kf - α kf1) / 2) := by ring
      rw [hneg, Real.sin_neg]; linarith
    have hs2 : 0 ≤ Real.sin ((α mf - α kf1) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hs3 : Real.sin ((α mf - α kf) / 2) ≤ 0 := by
      have hnn : 0 ≤ Real.sin ((α kf - α mf) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hneg : (α mf - α kf) / 2 = -((α kf - α mf) / 2) := by ring
      rw [hneg, Real.sin_neg]; linarith
    have h13 : 0 ≤ Real.sin ((α kf1 - α kf) / 2) * Real.sin ((α mf - α kf) / 2) :=
      mul_nonneg_of_nonpos_of_nonpos hs1.le hs3
    have hrew : 4 * Real.sin ((α kf1 - α kf) / 2) * Real.sin ((α mf - α kf1) / 2) *
        Real.sin ((α mf - α kf) / 2) =
        (4 * Real.sin ((α mf - α kf1) / 2)) *
        (Real.sin ((α kf1 - α kf) / 2) * Real.sin ((α mf - α kf) / 2)) := by ring
    rw [hrew]
    exact mul_nonneg (by linarith) h13

private lemma det2_segment_zero (A B : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) (hst : s + t = 1) :
    det2 (B - A) ((s • A + t • B) - A) = 0 := by
  simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hs' : s = 1 - t := by linarith
  rw [hs']; ring

private noncomputable def ω6 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
private noncomputable def ω6bar : ℂ := ⟨1 / 2, -(Real.sqrt 3 / 2)⟩

private lemma ω6_sq : ω6 ^ 2 = ω6 - 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [ω6, sq, Complex.mul_re, Complex.sub_re, Complex.one_re]; linarith
  · simp only [ω6, sq, Complex.mul_im, Complex.sub_im, Complex.one_im]; ring

private lemma ω6_norm : ‖ω6‖ = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq : ‖ω6‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [ω6]; linarith
  nlinarith [norm_nonneg ω6]

private lemma one_sub_ω6_norm : ‖1 - ω6‖ = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq : ‖1 - ω6‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [ω6, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linarith
  nlinarith [norm_nonneg (1 - ω6)]

private lemma ω6bar_sq : ω6bar ^ 2 = ω6bar - 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [ω6bar, sq, Complex.mul_re, Complex.sub_re, Complex.one_re]; linarith
  · simp only [ω6bar, sq, Complex.mul_im, Complex.sub_im, Complex.one_im]; ring

private lemma ω6bar_norm : ‖ω6bar‖ = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq : ‖ω6bar‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [ω6bar]; linarith
  nlinarith [norm_nonneg ω6bar]

private lemma one_sub_ω6bar_norm : ‖1 - ω6bar‖ = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq : ‖1 - ω6bar‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [ω6bar, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linarith
  nlinarith [norm_nonneg (1 - ω6bar)]

private lemma ω6bar_mul_ω6 : ω6bar * ω6 = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [ω6, ω6bar, Complex.mul_re, Complex.one_re]; linarith
  · simp only [ω6, ω6bar, Complex.mul_im, Complex.one_im]; ring

private lemma unit_chord_ratio_cases {u : ℂ} (hu1 : ‖u‖ = 1) (hu2 : ‖u - 1‖ = 1) :
    u = ω6 ∨ u = ω6bar := by
  have hsq1 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu1, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    simpa [sq] using h1
  have hsq2 : (u.re - 1) ^ 2 + u.im ^ 2 = 1 := by
    have h2 : ‖u - 1‖ ^ 2 = 1 := by rw [hu2, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2
    simpa [sq] using h2
  have hre : u.re = 1 / 2 := by linarith
  have him_sq : u.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · left; exact Complex.ext hre him
  · right; exact Complex.ext hre him

private lemma arc_diffs_triple_pi_div_3 {δ : Fin 6 → ℝ}
    (hδ_pos : ∀ k : Fin 6, 0 < δ k) (hδ_sum : ∑ k : Fin 6, δ k = 2 * Real.pi)
    {k1 k2 k3 : Fin 6} (h12 : k1 ≠ k2) (h23 : k2 ≠ k3) (h31 : k3 ≠ k1)
    (hc1 : δ k1 = Real.pi / 3 ∨ δ k1 = 5 * Real.pi / 3)
    (hc2 : δ k2 = Real.pi / 3 ∨ δ k2 = 5 * Real.pi / 3)
    (hc3 : δ k3 = Real.pi / 3 ∨ δ k3 = 5 * Real.pi / 3) :
    δ k1 = Real.pi / 3 ∧ δ k2 = Real.pi / 3 ∧ δ k3 = Real.pi / 3 := by
  have hsum_le : δ k1 + δ k2 + δ k3 ≤ 2 * Real.pi := by
    rw [← hδ_sum]
    let s : Finset (Fin 6) := {k1, k2, k3}
    have hsub : s ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (hδ_pos j).le)
    have hs_sum : ∑ j ∈ s, δ j = δ k1 + δ k2 + δ k3 := by
      dsimp only [s]
      rw [Finset.sum_insert, Finset.sum_pair h23, add_assoc]
      simp [h12, h31.symm]
    linarith
  have hpi := Real.pi_pos
  rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> rcases hc3 with h3 | h3 <;>
    first | exact ⟨h1, h2, h3⟩ | (exfalso; linarith)

private lemma equilateral_of_rot
    (L : ZMod 6 → EuclideanSpace ℝ (Fin 2))
    (O P Q R : EuclideanSpace ℝ (Fin 2))
    (hP : P = midpoint ℝ (L 1) (L 2))
    (hQ : Q = midpoint ℝ (L 3) (L 4))
    (hR : R = midpoint ℝ (L 5) (L 0))
    (w : ℂ) (hw_sq : w ^ 2 = w - 1) (hw_norm : ‖w‖ = 1) (h1w_norm : ‖1 - w‖ = 1)
    (h10 : (⟨(L 1) 0 - O 0, (L 1) 1 - O 1⟩ : ℂ) = w * ⟨(L 0) 0 - O 0, (L 0) 1 - O 1⟩)
    (h32 : (⟨(L 3) 0 - O 0, (L 3) 1 - O 1⟩ : ℂ) = w * ⟨(L 2) 0 - O 0, (L 2) 1 - O 1⟩)
    (h54 : (⟨(L 5) 0 - O 0, (L 5) 1 - O 1⟩ : ℂ) = w * ⟨(L 4) 0 - O 0, (L 4) 1 - O 1⟩) :
    dist P Q = dist R P ∧ dist Q R = dist P Q := by
  let z : ZMod 6 → ℂ := fun i => ⟨(L i) 0 - O 0, (L i) 1 - O 1⟩
  have hdist_eq_c : ∀ A B : EuclideanSpace ℝ (Fin 2),
      dist A B = ‖(⟨A 0 - O 0, A 1 - O 1⟩ : ℂ) - ⟨B 0 - O 0, B 1 - O 1⟩‖ := by
    intro A B
    have h1 : dist A B ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [Real.dist_eq]
    have h2 : ‖(⟨A 0 - O 0, A 1 - O 1⟩ : ℂ) - ⟨B 0 - O 0, B 1 - O 1⟩‖ ^ 2 =
        (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    nlinarith [dist_nonneg (x := A) (y := B), norm_nonneg ((⟨A 0 - O 0, A 1 - O 1⟩ : ℂ) - ⟨B 0 - O 0, B 1 - O 1⟩)]
  let zP : ℂ := ⟨P 0 - O 0, P 1 - O 1⟩
  let zQ : ℂ := ⟨Q 0 - O 0, Q 1 - O 1⟩
  let zR : ℂ := ⟨R 0 - O 0, R 1 - O 1⟩
  have hmid : ∀ (M A B : EuclideanSpace ℝ (Fin 2)), M = midpoint ℝ A B →
      (⟨M 0 - O 0, M 1 - O 1⟩ : ℂ) =
      ((⟨A 0 - O 0, A 1 - O 1⟩ : ℂ) + ⟨B 0 - O 0, B 1 - O 1⟩) / 2 := by
    intro M A B hM
    rw [hM, midpoint_eq_smul_add, invOf_eq_inv]
    apply Complex.ext
    · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Complex.div_ofNat_re, Complex.add_re]
      ring
    · simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Complex.div_ofNat_im, Complex.add_im]
      ring
  have hzP : zP = (z 1 + z 2) / 2 := hmid P (L 1) (L 2) hP
  have hzQ : zQ = (z 3 + z 4) / 2 := hmid Q (L 3) (L 4) hQ
  have hzR : zR = (z 5 + z 0) / 2 := hmid R (L 5) (L 0) hR
  have hRP_eq : zR - zP = w * (zQ - zP) := by
    rw [hzP, hzQ, hzR]
    have h10' : z 1 = w * z 0 := h10
    have h32' : z 3 = w * z 2 := h32
    have h54' : z 5 = w * z 4 := h54
    rw [h10', h32', h54']
    linear_combination ((z 0 - z 2) / 2) * hw_sq
  have hQR_eq : zQ - zR = (1 - w) * (zQ - zP) := by
    linear_combination -hRP_eq
  rw [hdist_eq_c P Q, hdist_eq_c R P, hdist_eq_c Q R]
  change ‖zP - zQ‖ = ‖zR - zP‖ ∧ ‖zQ - zR‖ = ‖zP - zQ‖
  rw [norm_sub_rev zP zQ, hRP_eq, hQR_eq, norm_mul, norm_mul, hw_norm, h1w_norm, one_mul]
  exact ⟨rfl, rfl⟩

theorem putnam_1967_b1 (r : ℝ)
(L : ZMod 6 → (EuclideanSpace ℝ (Fin 2)))
(P Q R: EuclideanSpace ℝ (Fin 2))
(hP : P = midpoint ℝ (L 1) (L 2))
(hQ : Q = midpoint ℝ (L 3) (L 4))
(hR : R = midpoint ℝ (L 5) (L 0))
(hr : r > 0)
(hcyclic : ∃ (O : EuclideanSpace ℝ (Fin 2)), ∀ i : ZMod 6, dist O (L i) = r)
(horder : ∀ i j : ZMod 6, i ≠ j → i + 1 = j ∨ i = j + 1 ∨ segment ℝ (L i) (L j) ∩ interior (convexHull ℝ {L k | k : ZMod 6}) ≠ ∅)
(hlens : dist (L 0) (L 1) = r ∧ dist (L 2) (L 3) = r ∧ dist (L 4) (L 5) = r)
(hdist : L 1 ≠ L 2 ∧ L 3 ≠ L 4 ∧ L 5 ≠ L 0)
: dist P Q = dist R P ∧ dist Q R = dist P Q := by
  rcases hcyclic with ⟨O, hO⟩
  let z : ZMod 6 → ℂ := fun i => ⟨(L i) 0 - O 0, (L i) 1 - O 1⟩
  have hdist_eq_c : ∀ A B : EuclideanSpace ℝ (Fin 2),
      dist A B = ‖(⟨A 0 - O 0, A 1 - O 1⟩ : ℂ) - ⟨B 0 - O 0, B 1 - O 1⟩‖ := by
    intro A B
    have h1 : dist A B ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [Real.dist_eq]
    have h2 : ‖(⟨A 0 - O 0, A 1 - O 1⟩ : ℂ) - ⟨B 0 - O 0, B 1 - O 1⟩‖ ^ 2 =
        (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp; ring
    nlinarith [dist_nonneg (x := A) (y := B), norm_nonneg ((⟨A 0 - O 0, A 1 - O 1⟩ : ℂ) - ⟨B 0 - O 0, B 1 - O 1⟩)]
  have hnorm_z : ∀ i : ZMod 6, ‖z i‖ = r := by
    intro i
    have h1 : dist O (L i) ^ 2 = (O 0 - (L i) 0) ^ 2 + (O 1 - (L i) 1) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
      simp [Real.dist_eq]
    have h2 : ‖z i‖ ^ 2 = (O 0 - (L i) 0) ^ 2 + (O 1 - (L i) 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring
    rw [hO i] at h1
    nlinarith [norm_nonneg (z i)]
  have hz_ne : ∀ i : ZMod 6, z i ≠ 0 := by
    intro i h0; have := hnorm_z i; rw [h0, norm_zero] at this; linarith
  -- Step 1: L is injective
  have hL_inj : Function.Injective L := by
    intro i j hij
    by_contra hne
    have hadj_ne : ∀ k : ZMod 6, L k ≠ L (k + 1) := by
      intro k
      fin_cases k
      · change L 0 ≠ L 1; intro h; have := hlens.1; rw [h, _root_.dist_self] at this; linarith
      · exact hdist.1
      · change L 2 ≠ L 3; intro h; have := hlens.2.1; rw [h, _root_.dist_self] at this; linarith
      · exact hdist.2.1
      · change L 4 ≠ L 5; intro h; have := hlens.2.2; rw [h, _root_.dist_self] at this; linarith
      · exact hdist.2.2
    rcases horder i j hne with h1 | h1 | hseg
    · rw [← h1] at hij; exact hadj_ne i hij
    · rw [h1] at hij; exact hadj_ne j hij.symm
    · exfalso
      have hsub_ball : convexHull ℝ {L k | k : ZMod 6} ⊆ Metric.closedBall O r := by
        apply convexHull_min _ (convex_closedBall O r)
        rintro _ ⟨k, rfl⟩
        rw [Metric.mem_closedBall, _root_.dist_comm, hO k]
      have hne_pt : ∃ X, X ∈ segment ℝ (L i) (L j) ∩ interior (convexHull ℝ {L k | k : ZMod 6}) :=
        Set.nonempty_iff_ne_empty.mpr hseg
      rcases hne_pt with ⟨X, hX_seg, hX_int⟩
      rw [hij, segment_same] at hX_seg
      have hX_eq : X = L j := Set.mem_singleton_iff.mp hX_seg
      subst hX_eq
      have hLj_int : L j ∈ interior (Metric.closedBall O r) :=
        interior_mono hsub_ball hX_int
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hLj_int
      rcases hLj_int with ⟨ε, hε, hball⟩
      let Y := L j + (ε / (2 * r)) • (L j - O)
      have hdist_LO : ‖L j - O‖ = r := by rw [← dist_eq_norm, _root_.dist_comm, hO j]
      have hY_ball : Y ∈ Metric.ball (L j) ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : Y - L j = (ε / (2 * r)) • (L j - O) := by simp [Y]
        rw [this, norm_smul, Real.norm_of_nonneg (by positivity), hdist_LO]
        have : ε / (2 * r) * r = ε / 2 := by field_simp [hr.ne']
        linarith
      have hY_cb : dist Y O ≤ r := hball hY_ball
      have hYO : Y - O = (1 + ε / (2 * r)) • (L j - O) := by
        simp only [Y]; rw [add_smul, one_smul]; abel
      have hdist_YO : dist Y O = r + ε / 2 := by
        rw [dist_eq_norm, hYO, norm_smul, Real.norm_of_nonneg (by positivity), hdist_LO]
        field_simp [hr.ne']
      linarith
  -- Step 2: Argument sorting of z i
  let θ : ZMod 6 → ℝ := fun i => (z i).arg
  have hz_polar : ∀ i : ZMod 6, z i = (r : ℂ) * Complex.exp ((θ i : ℝ) * Complex.I) := by
    intro i
    have h := Complex.norm_mul_exp_arg_mul_I (z i)
    rw [hnorm_z i] at h
    exact h.symm
  have hθ_inj : Function.Injective θ := by
    intro i j hij
    apply hL_inj
    have hz_eq : z i = z j := by rw [hz_polar i, hz_polar j, hij]
    have hre : (L i) 0 - O 0 = (L j) 0 - O 0 := congrArg Complex.re hz_eq
    have him : (L i) 1 - O 1 = (L j) 1 - O 1 := congrArg Complex.im hz_eq
    ext idx
    fin_cases idx
    · change (L i) 0 = (L j) 0; linarith
    · change (L i) 1 = (L j) 1; linarith
  let img : Finset ℝ := Finset.univ.image θ
  have himg_card : img.card = 6 := by
    rw [Finset.card_image_of_injective _ hθ_inj, Finset.card_univ, ZMod.card]
  let eord : Fin 6 ≃o img := img.orderIsoOfFin himg_card
  have hex_pre : ∀ k : Fin 6, ∃ i : ZMod 6, θ i = (eord k).1 := by
    intro k
    rcases Finset.mem_image.mp (eord k).2 with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let σ_fin : Fin 6 → ZMod 6 := fun k => Classical.choose (hex_pre k)
  have hσ_θ : ∀ k : Fin 6, θ (σ_fin k) = (eord k).1 :=
    fun k => Classical.choose_spec (hex_pre k)
  have hσ_fin_inj : Function.Injective σ_fin := by
    intro a b hab
    apply eord.injective
    apply Subtype.ext
    rw [← hσ_θ a, ← hσ_θ b, hab]
  have hσ_fin_bij : Function.Bijective σ_fin :=
    (Fintype.bijective_iff_injective_and_card σ_fin).mpr ⟨hσ_fin_inj, by simp⟩
  let σ : ZMod 6 ≃ ZMod 6 := (ZMod.finEquiv 6).symm.toEquiv.trans (Equiv.ofBijective σ_fin hσ_fin_bij)
  let α : Fin 6 → ℝ := fun k => θ (σ_fin k)
  have hα_strict : StrictMono α := by
    intro a b hab
    dsimp only [α]
    rw [hσ_θ a, hσ_θ b]
    exact eord.strictMono hab
  have hα_bounds : ∀ k : Fin 6, -Real.pi < α k ∧ α k ≤ Real.pi :=
    fun k => ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hL_coords : ∀ i : ZMod 6,
      (L i) 0 = O 0 + r * Real.cos (θ i) ∧ (L i) 1 = O 1 + r * Real.sin (θ i) := by
    intro i
    have hp := hz_polar i
    rw [Complex.exp_mul_I] at hp
    have hre := congrArg Complex.re hp
    have him := congrArg Complex.im hp
    simp only [z, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero] at hre him
    exact ⟨by linarith, by linarith⟩
  -- Step 3: Consecutive circular chords are boundary edges, so σ preserves ZMod 6 adjacency
  have hσ_adj : ∀ k : ZMod 6, σ k + 1 = σ (k + 1) ∨ σ k = σ (k + 1) + 1 := by
    intro k
    have hne : σ k ≠ σ (k + 1) := by
      intro h
      have h1 := σ.injective h
      have h10 : (1 : ZMod 6) = 0 := by
        have := congrArg (fun x : ZMod 6 => x - k) h1
        simpa using this.symm
      exact absurd h10 (by decide)
    rcases horder (σ k) (σ (k + 1)) hne with h1 | h1 | hseg
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso
      let kf : Fin 6 := (ZMod.finEquiv 6).symm k
      let kf1 : Fin 6 := (ZMod.finEquiv 6).symm (k + 1)
      have hσk : σ k = σ_fin kf := rfl
      have hσk1 : σ (k + 1) = σ_fin kf1 := rfl
      have hhalf : ∀ m : ZMod 6, 0 ≤ det2 (L (σ (k + 1)) - L (σ k)) (L m - L (σ k)) := by
        intro m
        obtain ⟨mf, hmf⟩ := hσ_fin_bij.2 m
        rw [← hmf, hσk, hσk1]
        have h1 := hL_coords (σ_fin kf)
        have h2 := hL_coords (σ_fin kf1)
        have h3 := hL_coords (σ_fin mf)
        have hdet : det2 (L (σ_fin kf1) - L (σ_fin kf)) (L (σ_fin mf) - L (σ_fin kf)) =
            r ^ 2 * (4 * Real.sin ((α kf1 - α kf) / 2) *
              Real.sin ((α mf - α kf1) / 2) * Real.sin ((α mf - α kf) / 2)) := by
          rw [← circle_det2_trig (α kf) (α kf1) (α mf)]
          simp only [det2, PiLp.sub_apply, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, α]
          ring
        rw [hdet]
        apply mul_nonneg (sq_nonneg r)
        have hkf1_val : kf1.val = (kf.val + 1) % 6 := by
          dsimp only [kf, kf1]
          change (k + 1).val = (k.val + 1) % 6
          rw [ZMod.val_add]; rfl
        exact circle_chord_sin_nonneg hα_strict hα_bounds kf kf1 mf hkf1_val
      rcases Set.nonempty_iff_ne_empty.mpr hseg with ⟨X, hX_seg, hX_int⟩
      rcases hX_seg with ⟨s, t, _, _, hst, hXeq⟩
      have hdetX : det2 (L (σ (k + 1)) - L (σ k)) (X - L (σ k)) = 0 := by
        rw [← hXeq]
        exact det2_segment_zero (L (σ k)) (L (σ (k + 1))) s t hst
      have hS_half : ∀ Y ∈ {L m | m : ZMod 6}, 0 ≤ det2 (L (σ (k + 1)) - L (σ k)) (Y - L (σ k)) := by
        rintro _ ⟨m, rfl⟩; exact hhalf m
      exact not_mem_interior_of_halfplane (fun h => hne (hL_inj h)) hS_half hdetX hX_int
  -- Step 4: Each chord of length r gives ratio ω6 or ω6bar
  have hratio_cases : ∀ a b : ZMod 6, dist (L a) (L b) = r →
      z b / z a = ω6 ∨ z b / z a = ω6bar := by
    intro a b hab
    apply unit_chord_ratio_cases
    · rw [norm_div, hnorm_z b, hnorm_z a, div_self hr.ne']
    · have : z b / z a - 1 = (z b - z a) / z a := by field_simp [hz_ne a]
      rw [this, norm_div, hnorm_z a]
      have hba : ‖z b - z a‖ = r := by
        rw [← hab, _root_.dist_comm, hdist_eq_c (L b) (L a)]
      rw [hba, div_self hr.ne']
  -- Step 5: Compute the 6 positive CCW arcs δ k summing to 2π
  let δ : Fin 6 → ℝ := fun k =>
    if h : k.val < 5 then α ⟨k.val + 1, by omega⟩ - α k
    else (α 0 + 2 * Real.pi) - α 5
  have hδ_pos : ∀ k : Fin 6, 0 < δ k := by
    intro k
    by_cases h : k.val < 5
    · simp only [δ, h, ↓reduceDIte]
      have hlt := hα_strict (show k < ⟨k.val + 1, by omega⟩ from Nat.lt_succ_self _)
      linarith
    · simp only [δ, h, ↓reduceDIte]
      have h0 := hα_bounds 0
      have h5 := hα_bounds 5
      linarith
  have hδ_sum : ∑ k : Fin 6, δ k = 2 * Real.pi := by
    rw [Fin.sum_univ_six]
    simp only [δ, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  have hδ_lt : ∀ k : Fin 6, δ k < 2 * Real.pi := by
    intro k
    have hother : ∃ m : Fin 6, m ≠ k := by
      by_cases hk0 : k = 0
      · exact ⟨1, by rw [hk0]; decide⟩
      · exact ⟨0, Ne.symm hk0⟩
    rcases hother with ⟨m, hm⟩
    have hle : δ k + δ m ≤ ∑ j : Fin 6, δ j := by
      have hsub : ({k, m} : Finset (Fin 6)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (hδ_pos j).le)
      rwa [Finset.sum_pair (Ne.symm hm)] at this
    linarith [hδ_pos m, hδ_sum]
  have hδ_exp : ∀ k : ZMod 6,
      z (σ (k + 1)) / z (σ k) = Complex.exp ((δ ((ZMod.finEquiv 6).symm k) : ℝ) * Complex.I) := by
    intro k
    let kf : Fin 6 := (ZMod.finEquiv 6).symm k
    let kf1 : Fin 6 := (ZMod.finEquiv 6).symm (k + 1)
    have hkf1_val : kf1.val = (kf.val + 1) % 6 := by
      dsimp only [kf, kf1]; change (k + 1).val = (k.val + 1) % 6; rw [ZMod.val_add]; rfl
    have hσk : σ k = σ_fin kf := rfl
    have hσk1 : σ (k + 1) = σ_fin kf1 := rfl
    rw [hσk, hσk1, hz_polar (σ_fin kf1), hz_polar (σ_fin kf)]
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [mul_div_mul_left _ _ hr_c, ← Complex.exp_sub]
    change Complex.exp ((θ (σ_fin kf1) : ℝ) * Complex.I - (θ (σ_fin kf) : ℝ) * Complex.I) =
      Complex.exp ((δ kf : ℝ) * Complex.I)
    by_cases h : kf.val < 5
    · have hkf1_eq : kf1 = ⟨kf.val + 1, by omega⟩ := Fin.ext (by rw [hkf1_val, Nat.mod_eq_of_lt (by omega)])
      have hδ_eq : δ kf = θ (σ_fin kf1) - θ (σ_fin kf) := by
        dsimp only [δ]
        rw [dif_pos h, ← hkf1_eq]
      rw [hδ_eq]
      congr 1; push_cast; ring
    · have hkf_eq : kf = 5 := Fin.ext (by have := kf.isLt; omega)
      have hkf1_eq : kf1 = 0 := Fin.ext (by rw [hkf1_val, hkf_eq]; rfl)
      have hδ_eq : δ kf = (θ (σ_fin 0) + 2 * Real.pi) - θ (σ_fin 5) := by
        dsimp only [δ]
        rw [dif_neg h]
      rw [hδ_eq, hkf_eq, hkf1_eq]
      have hdiff : ((θ (σ_fin 0) + 2 * Real.pi - θ (σ_fin 5) : ℝ) : ℂ) * Complex.I =
          ((θ (σ_fin 0) : ℂ) * Complex.I - (θ (σ_fin 5) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hexp_ω : Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) = ω6 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp [ω6]
  -- Step 6: Apply zmod6_adj_perm
  rcases zmod6_adj_perm σ hσ_adj with hpos | hneg
  · let k0 := σ.symm 0
    let k2 := σ.symm 2
    let k4 := σ.symm 4
    have hk_ratio : ∀ a : ZMod 6, dist (L a) (L (a + 1)) = r →
        δ ((ZMod.finEquiv 6).symm (σ.symm a)) = Real.pi / 3 ∨
        δ ((ZMod.finEquiv 6).symm (σ.symm a)) = 5 * Real.pi / 3 := by
      intro a ha
      have hstep : σ (σ.symm a + 1) = a + 1 := by rw [hpos, σ.apply_symm_apply]
      have hexp := hδ_exp (σ.symm a)
      rw [hstep, σ.apply_symm_apply] at hexp
      rcases hratio_cases a (a + 1) ha with hω' | hωb'
      · left; exact exp_I_eq_omega_iff (hδ_pos _) (hδ_lt _) (hexp.symm.trans hω')
      · right; exact exp_I_eq_omegaBar_iff (hδ_pos _) (hδ_lt _) (hexp.symm.trans hωb')
    have hd02 : (ZMod.finEquiv 6).symm k0 ≠ (ZMod.finEquiv 6).symm k2 := fun h =>
      absurd (σ.symm.injective ((ZMod.finEquiv 6).symm.injective h)) (by decide)
    have hd24 : (ZMod.finEquiv 6).symm k2 ≠ (ZMod.finEquiv 6).symm k4 := fun h =>
      absurd (σ.symm.injective ((ZMod.finEquiv 6).symm.injective h)) (by decide)
    have hd40 : (ZMod.finEquiv 6).symm k4 ≠ (ZMod.finEquiv 6).symm k0 := fun h =>
      absurd (σ.symm.injective ((ZMod.finEquiv 6).symm.injective h)) (by decide)
    rcases arc_diffs_triple_pi_div_3 hδ_pos hδ_sum hd02 hd24 hd40
      (hk_ratio 0 hlens.1) (hk_ratio 2 hlens.2.1) (hk_ratio 4 hlens.2.2) with ⟨he0, he2, he4⟩
    have hz_mul : ∀ a : ZMod 6, δ ((ZMod.finEquiv 6).symm (σ.symm a)) = Real.pi / 3 →
        z (a + 1) = ω6 * z a := by
      intro a ha
      have hstep : σ (σ.symm a + 1) = a + 1 := by rw [hpos, σ.apply_symm_apply]
      have hexp := hδ_exp (σ.symm a)
      rw [hstep, σ.apply_symm_apply, ha, hexp_ω] at hexp
      exact (div_eq_iff (hz_ne a)).mp hexp
    exact equilateral_of_rot L O P Q R hP hQ hR ω6 ω6_sq ω6_norm one_sub_ω6_norm
      (hz_mul 0 he0) (hz_mul 2 he2) (hz_mul 4 he4)
  · let k1 := σ.symm 1
    let k3 := σ.symm 3
    let k5 := σ.symm 5
    have hk_ratio : ∀ a : ZMod 6, dist (L a) (L (a + 1)) = r →
        δ ((ZMod.finEquiv 6).symm (σ.symm (a + 1))) = Real.pi / 3 ∨
        δ ((ZMod.finEquiv 6).symm (σ.symm (a + 1))) = 5 * Real.pi / 3 := by
      intro a ha
      have hstep : σ (σ.symm (a + 1) + 1) = a := by
        rw [hneg, σ.apply_symm_apply, add_sub_cancel_right]
      have hexp := hδ_exp (σ.symm (a + 1))
      rw [hstep, σ.apply_symm_apply] at hexp
      have ha' : dist (L (a + 1)) (L a) = r := (_root_.dist_comm (L (a + 1)) (L a)).trans ha
      rcases hratio_cases (a + 1) a ha' with hω' | hωb'
      · left; exact exp_I_eq_omega_iff (hδ_pos _) (hδ_lt _) (hexp.symm.trans hω')
      · right; exact exp_I_eq_omegaBar_iff (hδ_pos _) (hδ_lt _) (hexp.symm.trans hωb')
    have hd13 : (ZMod.finEquiv 6).symm k1 ≠ (ZMod.finEquiv 6).symm k3 := fun h =>
      absurd (σ.symm.injective ((ZMod.finEquiv 6).symm.injective h)) (by decide)
    have hd35 : (ZMod.finEquiv 6).symm k3 ≠ (ZMod.finEquiv 6).symm k5 := fun h =>
      absurd (σ.symm.injective ((ZMod.finEquiv 6).symm.injective h)) (by decide)
    have hd51 : (ZMod.finEquiv 6).symm k5 ≠ (ZMod.finEquiv 6).symm k1 := fun h =>
      absurd (σ.symm.injective ((ZMod.finEquiv 6).symm.injective h)) (by decide)
    rcases arc_diffs_triple_pi_div_3 hδ_pos hδ_sum hd13 hd35 hd51
      (hk_ratio 0 hlens.1) (hk_ratio 2 hlens.2.1) (hk_ratio 4 hlens.2.2) with ⟨he1, he3, he5⟩
    have hz_mul : ∀ a : ZMod 6, δ ((ZMod.finEquiv 6).symm (σ.symm (a + 1))) = Real.pi / 3 →
        z (a + 1) = ω6bar * z a := by
      intro a ha
      have hstep : σ (σ.symm (a + 1) + 1) = a := by
        rw [hneg, σ.apply_symm_apply, add_sub_cancel_right]
      have hexp := hδ_exp (σ.symm (a + 1))
      rw [hstep, σ.apply_symm_apply, ha, hexp_ω] at hexp
      have hza : z a = ω6 * z (a + 1) := (div_eq_iff (hz_ne (a + 1))).mp hexp
      calc z (a + 1) = 1 * z (a + 1) := (one_mul _).symm
        _ = (ω6bar * ω6) * z (a + 1) := by rw [ω6bar_mul_ω6]
        _ = ω6bar * (ω6 * z (a + 1)) := by ring
        _ = ω6bar * z a := by rw [← hza]
    exact equilateral_of_rot L O P Q R hP hQ hR ω6bar ω6bar_sq ω6bar_norm one_sub_ω6bar_norm
      (hz_mul 0 he1) (hz_mul 2 he3) (hz_mul 4 he5)
