import Mathlib

open Polynomial
noncomputable abbrev putnam_1975_a3_solution : ((ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) × ((ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) := (fun (a, b, _c) => ((a/b)^(1/(b - a)), (1 - ((a/b)^(1/(b - a)))^b)^(1/b), 0), fun (_a, b, c) => (0, (1 - ((b/c)^(1/(c - b)))^b)^(1/b), (b/c)^(1/(c - b))))

private lemma putnam_1975_a3_rpow_max {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    let t0 : ℝ := (u / v) ^ (1 / (v - u))
    (0 < t0 ∧ t0 < 1) ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ^ u - t ^ v ≤ t0 ^ u - t0 ^ v := by
  intro t0
  have hv : 0 < v := hu.trans huv
  have hvu : 0 < v - u := by linarith
  have hdiv_pos : 0 < u / v := div_pos hu hv
  have hdiv_lt : u / v < 1 := (div_lt_one hv).mpr huv
  have ht0_pos : 0 < t0 := Real.rpow_pos_of_pos hdiv_pos _
  have ht0_lt : t0 < 1 := Real.rpow_lt_one hdiv_pos.le hdiv_lt (by positivity)
  have ht0_pow : t0 ^ (v - u) = u / v := by
    dsimp only [t0]
    rw [← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel hvu.ne', Real.rpow_one]
  refine ⟨⟨ht0_pos, ht0_lt⟩, fun t ht0 ht1 => ?_⟩
  let g : ℝ → ℝ := fun s => s ^ u - s ^ v
  have hg_cont : Continuous g :=
    (Real.continuous_rpow_const hu.le).sub (Real.continuous_rpow_const hv.le)
  have hg_deriv : ∀ s : ℝ, 0 < s →
      HasDerivAt g (s ^ (u - 1) * (u - v * s ^ (v - u))) s := by
    intro s hs
    have hd1 : HasDerivAt (fun r : ℝ => r ^ u) (u * s ^ (u - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hd2 : HasDerivAt (fun r : ℝ => r ^ v) (v * s ^ (v - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    convert hd1.sub hd2 using 1
    have hexp : s ^ (v - 1) = s ^ (u - 1) * s ^ (v - u) := by
      rw [← Real.rpow_add hs]
      congr 1
      ring
    rw [hexp]
    ring
  by_cases hle : t ≤ t0
  · have hmono : MonotoneOn g (Set.Icc 0 t0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
      · exact hg_cont.continuousOn
      · intro s hs
        rw [interior_Icc] at hs
        exact (hg_deriv s hs.1).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hg_deriv s hs.1).deriv]
        have hspow : s ^ (v - u) ≤ u / v := by
          rw [← ht0_pow]
          exact Real.rpow_le_rpow hs.1.le hs.2.le hvu.le
        have h1 : v * s ^ (v - u) ≤ u := by
          calc v * s ^ (v - u) ≤ v * (u / v) := mul_le_mul_of_nonneg_left hspow hv.le
            _ = u := mul_div_cancel₀ u hv.ne'
        exact mul_nonneg (Real.rpow_nonneg hs.1.le _) (by linarith)
    exact hmono ⟨ht0, hle⟩ ⟨ht0_pos.le, le_rfl⟩ hle
  · push_neg at hle
    have hanti : AntitoneOn g (Set.Icc t0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t0 1)
      · exact hg_cont.continuousOn
      · intro s hs
        rw [interior_Icc] at hs
        exact (hg_deriv s (ht0_pos.trans hs.1)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs0 : 0 < s := ht0_pos.trans hs.1
        rw [(hg_deriv s hs0).deriv]
        have hspow : u / v ≤ s ^ (v - u) := by
          rw [← ht0_pow]
          exact Real.rpow_le_rpow ht0_pos.le hs.1.le hvu.le
        have h1 : u ≤ v * s ^ (v - u) := by
          calc u = v * (u / v) := (mul_div_cancel₀ u hv.ne').symm
            _ ≤ v * s ^ (v - u) := mul_le_mul_of_nonneg_left hspow hv.le
        exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hs0.le _) (by linarith)
    exact hanti ⟨le_rfl, ht0_lt.le⟩ ⟨hle.le, ht1⟩ hle.le

private lemma putnam_1975_a3_rpow_ge {u v t : ℝ} (hu : 0 < u) (huv : u < v)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t ^ v ≤ t ^ u := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rw [Real.zero_rpow (hu.trans huv).ne', Real.zero_rpow hu.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge htpos ht1 huv.le

theorem putnam_1975_a3 (a b c : ℝ)
(hi : 0 < a ∧ a < b ∧ b < c)
(P : (ℝ × ℝ × ℝ) → Prop)
(f : (ℝ × ℝ × ℝ) → ℝ)
(hP : P = fun (x, y, z) => x ≥ 0 ∧ y ≥ 0 ∧ z ≥ 0 ∧ x^b + y^b + z^b = 1)
(hf : f = fun (x, y, z) => x^a + y^b + z^c)
: (P (putnam_1975_a3_solution.1 (a, b, c)) ∧ ∀ x y z : ℝ, P (x, y, z) →
f (x, y, z) ≤ f (putnam_1975_a3_solution.1 (a, b, c))) ∧
(P (putnam_1975_a3_solution.2 (a, b, c)) ∧ ∀ x y z : ℝ, P (x, y, z) →
f (x, y, z) ≥ f (putnam_1975_a3_solution.2 (a, b, c))) := by
  subst hP hf
  obtain ⟨ha, hab, hbc⟩ := hi
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have hmax_ab := putnam_1975_a3_rpow_max ha hab
  have hmax_bc := putnam_1975_a3_rpow_max hb hbc
  have hle_one : ∀ x y z : ℝ, x ≥ 0 ∧ y ≥ 0 ∧ z ≥ 0 ∧ x ^ b + y ^ b + z ^ b = 1 →
      x ≤ 1 ∧ z ≤ 1 := by
    intro x y z ⟨hx, hy, hz, hsum⟩
    have hyb : 0 ≤ y ^ b := Real.rpow_nonneg hy b
    have hzb : 0 ≤ z ^ b := Real.rpow_nonneg hz b
    have hxb : 0 ≤ x ^ b := Real.rpow_nonneg hx b
    constructor
    · by_contra hx1
      push_neg at hx1
      have : 1 < x ^ b := Real.one_lt_rpow hx1 hb
      linarith
    · by_contra hz1
      push_neg at hz1
      have : 1 < z ^ b := Real.one_lt_rpow hz1 hb
      linarith
  constructor
  · let x0 : ℝ := (a / b) ^ (1 / (b - a))
    let y0 : ℝ := (1 - x0 ^ b) ^ (1 / b)
    have hx0_pos : 0 < x0 := hmax_ab.1.1
    have hx0_lt : x0 < 1 := hmax_ab.1.2
    have hx0b_lt : x0 ^ b < 1 := Real.rpow_lt_one hx0_pos.le hx0_lt hb
    have hy0b : y0 ^ b = 1 - x0 ^ b := by
      dsimp only [y0]
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hb.ne', Real.rpow_one]
    have hP0 : x0 ≥ 0 ∧ y0 ≥ 0 ∧ (0 : ℝ) ≥ 0 ∧ x0 ^ b + y0 ^ b + (0 : ℝ) ^ b = 1 := by
      refine ⟨hx0_pos.le, Real.rpow_nonneg (by linarith) _, le_rfl, ?_⟩
      rw [hy0b, Real.zero_rpow hb.ne']
      ring
    refine ⟨hP0, fun x y z hPxyz => ?_⟩
    obtain ⟨hx1, hz1⟩ := hle_one x y z hPxyz
    dsimp only [putnam_1975_a3_solution]
    have hf0 : x0 ^ a + y0 ^ b + (0 : ℝ) ^ c = 1 + (x0 ^ a - x0 ^ b) := by
      rw [hy0b, Real.zero_rpow hc.ne']
      ring
    have hfxyz : x ^ a + y ^ b + z ^ c = 1 + (x ^ a - x ^ b) - (z ^ b - z ^ c) := by
      linarith [hPxyz.2.2.2]
    have h1 : x ^ a - x ^ b ≤ x0 ^ a - x0 ^ b := hmax_ab.2 x hPxyz.1 hx1
    have h2 : z ^ c ≤ z ^ b := putnam_1975_a3_rpow_ge hb hbc hPxyz.2.2.1 hz1
    change x ^ a + y ^ b + z ^ c ≤ x0 ^ a + y0 ^ b + (0 : ℝ) ^ c
    linarith
  · let z1 : ℝ := (b / c) ^ (1 / (c - b))
    let y1 : ℝ := (1 - z1 ^ b) ^ (1 / b)
    have hz1_pos : 0 < z1 := hmax_bc.1.1
    have hz1_lt : z1 < 1 := hmax_bc.1.2
    have hz1b_lt : z1 ^ b < 1 := Real.rpow_lt_one hz1_pos.le hz1_lt hb
    have hy1b : y1 ^ b = 1 - z1 ^ b := by
      dsimp only [y1]
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hb.ne', Real.rpow_one]
    have hP1 : (0 : ℝ) ≥ 0 ∧ y1 ≥ 0 ∧ z1 ≥ 0 ∧ (0 : ℝ) ^ b + y1 ^ b + z1 ^ b = 1 := by
      refine ⟨le_rfl, Real.rpow_nonneg (by linarith) _, hz1_pos.le, ?_⟩
      rw [hy1b, Real.zero_rpow hb.ne']
      ring
    refine ⟨hP1, fun x y z hPxyz => ?_⟩
    obtain ⟨hx1, hz1⟩ := hle_one x y z hPxyz
    dsimp only [putnam_1975_a3_solution]
    have hf1 : (0 : ℝ) ^ a + y1 ^ b + z1 ^ c = 1 - (z1 ^ b - z1 ^ c) := by
      rw [hy1b, Real.zero_rpow ha.ne']
      ring
    have hfxyz : x ^ a + y ^ b + z ^ c = 1 + (x ^ a - x ^ b) - (z ^ b - z ^ c) := by
      linarith [hPxyz.2.2.2]
    have h1 : x ^ b ≤ x ^ a := putnam_1975_a3_rpow_ge ha hab hPxyz.1 hx1
    have h2 : z ^ b - z ^ c ≤ z1 ^ b - z1 ^ c := hmax_bc.2 z hPxyz.2.2.1 hz1
    change x ^ a + y ^ b + z ^ c ≥ (0 : ℝ) ^ a + y1 ^ b + z1 ^ c
    linarith
