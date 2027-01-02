import Mathlib

open Topology Filter

theorem putnam_2000_a5 (r : ℝ)
  (z : EuclideanSpace ℝ (Fin 2))
  (p : Fin 3 → (EuclideanSpace ℝ (Fin 2)))
  (rpos : r > 0)
  (pdiff : ∀ n m, (n ≠ m) → (p n ≠ p m))
  (pint : ∀ n i, p n i = round (p n i))
  (pcirc : ∀ n, p n ∈ Metric.sphere z r) :
  ∃ n m, (n ≠ m) ∧ (dist (p n) (p m) ≥ r ^ ((1 : ℝ) / 3)) := by
  let c : Fin 3 → ℂ := fun k => ⟨p k 0 - z 0, p k 1 - z 1⟩
  have hnorm : ∀ k : Fin 3, Complex.normSq (c k) = r ^ 2 := by
    intro k
    have hk : dist (p k) z = r := Metric.mem_sphere.mp (pcirc k)
    have hsq : ‖p k - z‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, hk]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hsq
    rw [Complex.normSq_apply]
    dsimp only [c]
    linarith [show (p k 0 - z 0) * (p k 0 - z 0) + (p k 1 - z 1) * (p k 1 - z 1) =
      (p k 0 - z 0) ^ 2 + (p k 1 - z 1) ^ 2 by ring]
  have hconj : ∀ k : Fin 3, c k * starRingEnd ℂ (c k) = (r : ℂ) ^ 2 := by
    intro k
    rw [Complex.mul_conj, hnorm k]
    push_cast
    rfl
  have hdist_sq : ∀ j k : Fin 3, dist (p j) (p k) ^ 2 = Complex.normSq (c j - c k) := by
    intro j k
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, c]
    ring
  let D : ℝ := (p 1 0 - p 0 0) * (p 2 1 - p 0 1) - (p 1 1 - p 0 1) * (p 2 0 - p 0 0)
  have hD_eq : starRingEnd ℂ (c 1 - c 0) * (c 2 - c 0) -
      (c 1 - c 0) * starRingEnd ℂ (c 2 - c 0) = 2 * Complex.I * (D : ℂ) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, c]
      ring
    · simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, c, D]
      ring
  have hkey : c 0 * c 1 * c 2 * (2 * Complex.I * (D : ℂ)) =
      (r : ℂ) ^ 2 * (c 0 - c 1) * (c 2 - c 0) * (c 2 - c 1) := by
    rw [← hD_eq]
    simp only [map_sub]
    linear_combination
      c 0 * c 2 * (c 2 - c 0) * hconj 1 - c 1 * c 2 * (c 2 - c 0) * hconj 0
      - c 0 * c 1 * (c 1 - c 0) * hconj 2 + c 1 * c 2 * (c 1 - c 0) * hconj 0
  have hnorm_key := congrArg Complex.normSq hkey
  simp only [map_mul, map_pow, Complex.normSq_ofNat, Complex.normSq_I, Complex.normSq_ofReal,
    hnorm] at hnorm_key
  have hr4_pos : 0 < r ^ 4 := pow_pos rpos 4
  have hprod_sq : (dist (p 0) (p 1) * dist (p 2) (p 0) * dist (p 2) (p 1)) ^ 2 =
      4 * r ^ 2 * D ^ 2 := by
    have h1 : Complex.normSq (c 0 - c 1) = dist (p 0) (p 1) ^ 2 := (hdist_sq 0 1).symm
    have h2 : Complex.normSq (c 2 - c 0) = dist (p 2) (p 0) ^ 2 := (hdist_sq 2 0).symm
    have h3 : Complex.normSq (c 2 - c 1) = dist (p 2) (p 1) ^ 2 := (hdist_sq 2 1).symm
    rw [h1, h2, h3] at hnorm_key
    have hmul : r ^ 4 * (dist (p 0) (p 1) * dist (p 2) (p 0) * dist (p 2) (p 1)) ^ 2 =
        r ^ 4 * (4 * r ^ 2 * D ^ 2) := by
      linarith [show r ^ 2 * r ^ 2 * r ^ 2 * (4 * 1 * (D * D)) =
        r ^ 4 * (4 * r ^ 2 * D ^ 2) by ring,
        show (r * r) ^ 2 * dist (p 0) (p 1) ^ 2 * dist (p 2) (p 0) ^ 2 * dist (p 2) (p 1) ^ 2 =
        r ^ 4 * (dist (p 0) (p 1) * dist (p 2) (p 0) * dist (p 2) (p 1)) ^ 2 by ring]
    exact mul_left_cancel₀ (ne_of_gt hr4_pos) hmul
  have hd01_pos : 0 < dist (p 0) (p 1) := dist_pos.mpr (pdiff 0 1 (by decide))
  have hd20_pos : 0 < dist (p 2) (p 0) := dist_pos.mpr (pdiff 2 0 (by decide))
  have hd21_pos : 0 < dist (p 2) (p 1) := dist_pos.mpr (pdiff 2 1 (by decide))
  have hD_ne : D ≠ 0 := by
    intro h0
    rw [h0] at hprod_sq
    have hpos : 0 < (dist (p 0) (p 1) * dist (p 2) (p 0) * dist (p 2) (p 1)) ^ 2 := by positivity
    linarith
  let Dint : ℤ :=
    (round (p 1 0) - round (p 0 0)) * (round (p 2 1) - round (p 0 1)) -
    (round (p 1 1) - round (p 0 1)) * (round (p 2 0) - round (p 0 0))
  have hD_cast : (Dint : ℝ) = D := by
    dsimp only [Dint, D]
    push_cast
    rw [← pint 0 0, ← pint 0 1, ← pint 1 0, ← pint 1 1, ← pint 2 0, ← pint 2 1]
  have hDint_ne : Dint ≠ 0 := by
    intro h0
    apply hD_ne
    rw [← hD_cast, h0, Int.cast_zero]
  have hD2_ge1 : (1 : ℝ) ≤ D ^ 2 := by
    have h1 : (1 : ℤ) ≤ Dint ^ 2 := by
      have habs : (1 : ℤ) ≤ |Dint| := Int.one_le_abs hDint_ne
      have hsq : (1 : ℤ) * 1 ≤ |Dint| * |Dint| := mul_le_mul habs habs (by decide) (by omega)
      rw [← sq, ← sq, sq_abs] at hsq
      linarith
    have h2 : (1 : ℝ) ≤ (Dint : ℝ) ^ 2 := by exact_mod_cast h1
    rwa [hD_cast] at h2
  have hprod_ge : r ≤ dist (p 0) (p 1) * dist (p 2) (p 0) * dist (p 2) (p 1) := by
    have hsq_ge : r ^ 2 ≤ (dist (p 0) (p 1) * dist (p 2) (p 0) * dist (p 2) (p 1)) ^ 2 := by
      nlinarith [sq_pos_of_pos rpos]
    nlinarith [mul_pos (mul_pos hd01_pos hd20_pos) hd21_pos]
  by_contra hcon
  push_neg at hcon
  have hlt01 : dist (p 0) (p 1) < r ^ ((1 : ℝ) / 3) := hcon 0 1 (by decide)
  have hlt20 : dist (p 2) (p 0) < r ^ ((1 : ℝ) / 3) := hcon 2 0 (by decide)
  have hlt21 : dist (p 2) (p 1) < r ^ ((1 : ℝ) / 3) := hcon 2 1 (by decide)
  have hcube : (r ^ ((1 : ℝ) / 3)) ^ 3 = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt rpos)]
    norm_num
  have hmul1 : dist (p 0) (p 1) * dist (p 2) (p 0) <
      r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) :=
    mul_lt_mul'' hlt01 hlt20 (le_of_lt hd01_pos) (le_of_lt hd20_pos)
  have hmul2 : dist (p 0) (p 1) * dist (p 2) (p 0) * dist (p 2) (p 1) <
      r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) :=
    mul_lt_mul'' hmul1 hlt21 (le_of_lt (mul_pos hd01_pos hd20_pos)) (le_of_lt hd21_pos)
  have hcube' : r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) = r := by
    linarith [show r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) =
      (r ^ ((1 : ℝ) / 3)) ^ 3 by ring]
  linarith
