import Mathlib

open Set Real
abbrev putnam_1978_b2_solution : ℚ := 7 / 4

private def harm (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, (1 : ℚ) / (k + 1)

private lemma harm_zero : harm 0 = 0 := by
  simp [harm]

private lemma harm_succ (n : ℕ) : harm (n + 1) = harm n + (1 : ℚ) / (n + 1) := by
  simp [harm, Finset.sum_range_succ]

private lemma harm_nonneg (n : ℕ) : 0 ≤ harm n :=
  Finset.sum_nonneg fun _ _ => by positivity

private def natEquivPNat : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun m := m.1 - 1
  left_inv _ := Nat.add_sub_cancel _ 1
  right_inv m := Subtype.ext (Nat.sub_add_cancel m.2)

private lemma hasSum_rat_iff_real {α : Type*} {f : α → ℚ} {L : ℚ} :
    HasSum f L ↔ HasSum (fun x => (f x : ℝ)) (L : ℝ) := by
  rw [HasSum, HasSum, Metric.tendsto_nhds, Metric.tendsto_nhds]
  have hdist : ∀ s : Finset α, dist (∑ b ∈ s, f b) L =
      dist (∑ b ∈ s, (f b : ℝ)) (L : ℝ) := fun s => by
    rw [Rat.dist_eq, Real.dist_eq]
    push_cast
    rfl
  simp only [hdist]

private lemma tendsto_div_add_one_zero (C : ℝ) (hC : 0 ≤ C) :
    Filter.Tendsto (fun N : ℕ => C / ((N : ℝ) + 1)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  refine ⟨M, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hn' : (M : ℝ) ≤ n := Nat.cast_le.mpr hn
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have h1 : C < ε * (M : ℝ) := by
    have := (div_lt_iff₀ hε).mp hM
    linarith
  nlinarith

private lemma sum_inv_sub_shift (d N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 : ℚ) / (k + 1) - 1 / (k + 1 + d)) =
      harm d - (harm (N + d) - harm N) := by
  induction N with
  | zero => simp [harm_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show N + 1 + d = (N + d) + 1 by omega,
      harm_succ (N + d), harm_succ N]
    push_cast
    ring

private lemma harm_diff_bound (N d : ℕ) :
    0 ≤ ((harm (N + d) - harm N : ℚ) : ℝ) ∧
      ((harm (N + d) - harm N : ℚ) : ℝ) ≤ (d : ℝ) / ((N : ℝ) + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show N + (d + 1) = (N + d) + 1 by omega, harm_succ (N + d)]
    push_cast at ih ⊢
    have hterm_nn : (0 : ℝ) ≤ 1 / ((N : ℝ) + (d : ℝ) + 1) := by positivity
    have hterm_le : (1 : ℝ) / ((N : ℝ) + (d : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hdiv : ((d : ℝ) + 1) / ((N : ℝ) + 1) =
        (d : ℝ) / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_div _ _ _
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

private lemma harm_diff_tendsto_zero (d : ℕ) :
    Filter.Tendsto (fun N : ℕ => ((harm (N + d) - harm N : ℚ) : ℝ)) Filter.atTop (nhds 0) :=
  squeeze_zero (fun N => (harm_diff_bound N d).1) (fun N => (harm_diff_bound N d).2)
    (tendsto_div_add_one_zero d (Nat.cast_nonneg d))

private lemma harm_add_le (K m : ℕ) (hK : 0 < K) :
    ((harm (K + m) : ℚ) : ℝ) ≤ ((harm K : ℚ) : ℝ) + (m : ℝ) / (K : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show K + (m + 1) = (K + m) + 1 by omega, harm_succ (K + m)]
    push_cast
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hterm : (1 : ℝ) / ((K : ℝ) + (m : ℝ) + 1) ≤ 1 / (K : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hKpos (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hdiv : ((m : ℝ) + 1) / (K : ℝ) = (m : ℝ) / (K : ℝ) + 1 / (K : ℝ) := add_div _ _ _
    linarith

private lemma harm_succ_div_tendsto_zero :
    Filter.Tendsto (fun n : ℕ => ((harm (n + 1) : ℚ) : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hKposR : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hKpos : 0 < K := by exact_mod_cast hKposR
  have hK_inv : (1 : ℝ) / (K : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hKposR]
    have h1 : 2 < ε * (K : ℝ) := by
      have := (div_lt_iff₀ hε).mp hK
      linarith
    linarith
  obtain ⟨M0, hM0⟩ := exists_nat_gt (2 * ((harm K : ℚ) : ℝ) / ε)
  refine ⟨max K M0, fun n hn => ?_⟩
  have hnn : (0 : ℝ) ≤ ((harm (n + 1) : ℚ) : ℝ) := by exact_mod_cast harm_nonneg (n + 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hnK_nat : K ≤ n := le_trans (le_max_left K M0) hn
  have hnM_nat : M0 ≤ n := le_trans (le_max_right K M0) hn
  have hnK1 : K ≤ n + 1 := by omega
  have hhm := harm_add_le K (n + 1 - K) hKpos
  rw [Nat.add_sub_cancel' hnK1] at hhm
  have hsub_le : ((n + 1 - K : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    have : n + 1 - K ≤ n + 1 := Nat.sub_le (n + 1) K
    exact_mod_cast this
  have hdiv_le : ((harm (n + 1) : ℚ) : ℝ) / ((n : ℝ) + 1) ≤
      ((harm K : ℚ) : ℝ) / ((n : ℝ) + 1) + 1 / (K : ℝ) := by
    have h1 : ((harm (n + 1) : ℚ) : ℝ) / ((n : ℝ) + 1) ≤
        (((harm K : ℚ) : ℝ) + ((n + 1 - K : ℕ) : ℝ) / (K : ℝ)) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right hhm (by positivity)
    have h2 : (((n + 1 - K : ℕ) : ℝ) / (K : ℝ)) / ((n : ℝ) + 1) ≤ 1 / (K : ℝ) := by
      rw [div_div, div_le_div_iff₀ (by positivity) hKposR]
      nlinarith
    rw [add_div] at h1
    linarith
  have hfirst_lt : ((harm K : ℚ) : ℝ) / ((n : ℝ) + 1) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hM0_lt : 2 * ((harm K : ℚ) : ℝ) < ε * (M0 : ℝ) := by
      have := (div_lt_iff₀ hε).mp hM0
      linarith
    have hnM : (M0 : ℝ) ≤ n := Nat.cast_le.mpr hnM_nat
    nlinarith
  linarith

private lemma inner_term_eq (m k : ℕ) (hm : 0 < m) :
    (1 : ℚ) / ((m : ℚ) ^ 2 * ((k : ℚ) + 1) + 2 * (m : ℚ) * ((k : ℚ) + 1) +
        (m : ℚ) * ((k : ℚ) + 1) ^ 2) =
      (1 / ((m : ℚ) * ((m : ℚ) + 2))) *
        ((1 : ℚ) / ((k : ℚ) + 1) - 1 / ((k : ℚ) + 1 + ((m + 2 : ℕ) : ℚ))) := by
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have hkm : (k : ℚ) + 1 + ((m : ℚ) + 2) ≠ 0 := by positivity
  have hD : (m : ℚ) * ((m : ℚ) + 2) * ((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2)) ≠ 0 := by
    positivity
  have hden_eq : (m : ℚ) ^ 2 * ((k : ℚ) + 1) + 2 * (m : ℚ) * ((k : ℚ) + 1) +
      (m : ℚ) * ((k : ℚ) + 1) ^ 2 =
      (m : ℚ) * ((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2)) := by ring
  rw [hden_eq]
  push_cast
  apply mul_right_cancel₀ hD
  have hL : (1 : ℚ) / ((m : ℚ) * ((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2))) *
      ((m : ℚ) * ((m : ℚ) + 2) * ((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2))) =
      (m : ℚ) + 2 := by
    have hd : (m : ℚ) * ((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2)) ≠ 0 := by positivity
    rw [show (1 : ℚ) / ((m : ℚ) * ((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2))) *
        ((m : ℚ) * ((m : ℚ) + 2) * ((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2))) =
        ((m : ℚ) + 2) * (((m : ℚ) * ((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2))) /
          ((m : ℚ) * ((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2)))) by ring,
      div_self hd, mul_one]
  have hR : (1 / ((m : ℚ) * ((m : ℚ) + 2))) *
      ((1 : ℚ) / ((k : ℚ) + 1) - 1 / ((k : ℚ) + 1 + ((m : ℚ) + 2))) *
      ((m : ℚ) * ((m : ℚ) + 2) * ((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2))) =
      (m : ℚ) + 2 := by
    have h1 : (1 / ((m : ℚ) * ((m : ℚ) + 2))) * ((m : ℚ) * ((m : ℚ) + 2)) = 1 :=
      one_div_mul_cancel (by positivity)
    rw [show (1 / ((m : ℚ) * ((m : ℚ) + 2))) *
        ((1 : ℚ) / ((k : ℚ) + 1) - 1 / ((k : ℚ) + 1 + ((m : ℚ) + 2))) *
        ((m : ℚ) * ((m : ℚ) + 2) * ((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2))) =
        ((1 / ((m : ℚ) * ((m : ℚ) + 2))) * ((m : ℚ) * ((m : ℚ) + 2))) *
          (((1 : ℚ) / ((k : ℚ) + 1) - 1 / ((k : ℚ) + 1 + ((m : ℚ) + 2))) *
            (((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2)))) by ring,
      h1, one_mul, sub_mul]
    rw [show (1 : ℚ) / ((k : ℚ) + 1) * (((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2))) =
        ((k : ℚ) + 1 + ((m : ℚ) + 2)) * (((k : ℚ) + 1) / ((k : ℚ) + 1)) by ring,
      div_self hk1, mul_one]
    rw [show (1 : ℚ) / ((k : ℚ) + 1 + ((m : ℚ) + 2)) *
        (((k : ℚ) + 1) * ((k : ℚ) + 1 + ((m : ℚ) + 2))) =
        ((k : ℚ) + 1) * (((k : ℚ) + 1 + ((m : ℚ) + 2)) / ((k : ℚ) + 1 + ((m : ℚ) + 2))) by ring,
      div_self hkm, mul_one]
    ring
  rw [hL, hR]

private lemma inner_tsum (i : ℕ+) :
    (∑' j : ℕ+, (1 : ℚ) / (i ^ 2 * j + 2 * i * j + i * j ^ 2)) =
      harm (i.1 + 2) / ((i.1 : ℚ) * ((i.1 : ℚ) + 2)) := by
  apply HasSum.tsum_eq
  rw [← Equiv.hasSum_iff natEquivPNat, hasSum_rat_iff_real]
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k => ?_) _).mpr ?_
  · dsimp only [Function.comp_def, natEquivPNat]
    push_cast
    positivity
  · have hsum_eq : ∀ N : ℕ,
        (∑ k ∈ Finset.range N,
          (((1 : ℚ) / (i ^ 2 * natEquivPNat k + 2 * i * natEquivPNat k + i * natEquivPNat k ^ 2) : ℚ) : ℝ)) =
        (1 / ((i.1 : ℝ) * ((i.1 : ℝ) + 2))) *
          (((harm (i.1 + 2) : ℚ) : ℝ) - ((harm (N + (i.1 + 2)) - harm N : ℚ) : ℝ)) := by
      intro N
      have hQ :
          (∑ k ∈ Finset.range N,
            (1 : ℚ) / (i ^ 2 * natEquivPNat k + 2 * i * natEquivPNat k + i * natEquivPNat k ^ 2)) =
          (1 / ((i.1 : ℚ) * ((i.1 : ℚ) + 2))) *
            (harm (i.1 + 2) - (harm (N + (i.1 + 2)) - harm N)) := by
        rw [← sum_inv_sub_shift (i.1 + 2) N, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcast : ((natEquivPNat k : ℕ) : ℚ) = (k : ℚ) + 1 := by
          simp [natEquivPNat]
        have hi_cast : ((i : ℕ) : ℚ) = (i.1 : ℚ) := rfl
        rw [hcast, hi_cast]
        exact inner_term_eq i.1 k i.2
      have hR := congrArg (Rat.cast (K := ℝ)) hQ
      push_cast at hR ⊢
      exact hR
    have hlim : Filter.Tendsto
        (fun N : ℕ => (1 / ((i.1 : ℝ) * ((i.1 : ℝ) + 2))) *
          (((harm (i.1 + 2) : ℚ) : ℝ) - ((harm (N + (i.1 + 2)) - harm N : ℚ) : ℝ)))
        Filter.atTop
        (nhds ((1 / ((i.1 : ℝ) * ((i.1 : ℝ) + 2))) * (((harm (i.1 + 2) : ℚ) : ℝ) - 0))) :=
      (harm_diff_tendsto_zero (i.1 + 2)).const_sub _ |>.const_mul _
    have hlim_eq : ((harm (i.1 + 2) / ((i.1 : ℚ) * ((i.1 : ℚ) + 2)) : ℚ) : ℝ) =
        (1 / ((i.1 : ℝ) * ((i.1 : ℝ) + 2))) * (((harm (i.1 + 2) : ℚ) : ℝ) - 0) := by
      push_cast
      ring
    rw [hlim_eq]
    exact hlim.congr (fun N => (hsum_eq N).symm)

private def tailF (n : ℕ) : ℚ :=
  harm (n + 1) / (2 * ((n : ℚ) + 1)) + harm (n + 2) / (2 * ((n : ℚ) + 2)) +
    3 / (4 * ((n : ℚ) + 1)) + 1 / (4 * ((n : ℚ) + 2))

private lemma tailF_zero : tailF 0 = 7 / 4 := by
  norm_num [tailF, harm, Finset.sum_range_succ]

private lemma tailF_step (n : ℕ) :
    tailF n - tailF (n + 1) = harm (n + 3) / (((n : ℚ) + 1) * ((n : ℚ) + 3)) := by
  dsimp only [tailF]
  have h12 : harm (n + 2) = harm (n + 1) + 1 / ((n : ℚ) + 2) := by
    rw [harm_succ (n + 1)]
    push_cast
    ring
  have h23 : harm (n + 3) = harm (n + 2) + 1 / ((n : ℚ) + 3) := by
    rw [harm_succ (n + 2)]
    push_cast
    ring
  have h13 : harm (n + 1) = harm (n + 3) - 1 / ((n : ℚ) + 2) - 1 / ((n : ℚ) + 3) := by
    linarith
  set x : ℚ := (n : ℚ) + 1
  have hx_pos : (0 : ℚ) < x := by dsimp [x]; positivity
  have hx0 : x ≠ 0 := hx_pos.ne'
  have hx1 : x + 1 ≠ 0 := by linarith
  have hx2 : x + 2 ≠ 0 := by linarith
  have h2x : 2 * x ≠ 0 := by linarith
  have h2x2 : 2 * (x + 2) ≠ 0 := by linarith
  have h4x : 4 * x ≠ 0 := by linarith
  have h4x1 : 4 * (x + 1) ≠ 0 := by linarith
  have h4x2 : 4 * (x + 2) ≠ 0 := by linarith
  have hD : 4 * x * (x + 1) * (x + 2) ≠ 0 := by positivity
  push_cast
  have hx_eq2 : (n : ℚ) + 2 = x + 1 := by dsimp [x]; ring
  have hx_eq3 : (n : ℚ) + 3 = x + 2 := by dsimp [x]; ring
  have hx_eq11 : (n : ℚ) + 1 + 1 = x + 1 := rfl
  have hx_eq12 : (n : ℚ) + 1 + 2 = x + 2 := rfl
  rw [h13, hx_eq11, hx_eq12, hx_eq2, hx_eq3]
  have hcancel :
      ((harm (n + 3) - 1 / (x + 1) - 1 / (x + 2)) / (2 * x) +
          harm (n + 2) / (2 * (x + 1)) + 3 / (4 * x) + 1 / (4 * (x + 1))) -
        (harm (n + 2) / (2 * (x + 1)) + harm (n + 3) / (2 * (x + 2)) +
          3 / (4 * (x + 1)) + 1 / (4 * (x + 2))) =
      (harm (n + 3) - 1 / (x + 1) - 1 / (x + 2)) / (2 * x) -
        harm (n + 3) / (2 * (x + 2)) + 3 / (4 * x) + 1 / (4 * (x + 1)) -
        3 / (4 * (x + 1)) - 1 / (4 * (x + 2)) := by ring
  rw [hcancel]
  apply mul_right_cancel₀ hD
  have hA : (harm (n + 3) - 1 / (x + 1) - 1 / (x + 2)) / (2 * x) *
      (4 * x * (x + 1) * (x + 2)) =
      2 * (x + 1) * (x + 2) * harm (n + 3) - 2 * (x + 2) - 2 * (x + 1) := by
    rw [sub_div, sub_div, sub_mul, sub_mul]
    rw [show harm (n + 3) / (2 * x) * (4 * x * (x + 1) * (x + 2)) =
        2 * (x + 1) * (x + 2) * harm (n + 3) * ((2 * x) / (2 * x)) by ring,
      div_self h2x, mul_one]
    rw [show 1 / (x + 1) / (2 * x) * (4 * x * (x + 1) * (x + 2)) =
        2 * (x + 2) * ((x + 1) / (x + 1)) * ((2 * x) / (2 * x)) by ring,
      div_self hx1, div_self h2x, mul_one, mul_one]
    rw [show 1 / (x + 2) / (2 * x) * (4 * x * (x + 1) * (x + 2)) =
        2 * (x + 1) * ((x + 2) / (x + 2)) * ((2 * x) / (2 * x)) by ring,
      div_self hx2, div_self h2x, mul_one, mul_one]
  have hB : harm (n + 3) / (2 * (x + 2)) * (4 * x * (x + 1) * (x + 2)) =
      2 * x * (x + 1) * harm (n + 3) := by
    rw [show harm (n + 3) / (2 * (x + 2)) * (4 * x * (x + 1) * (x + 2)) =
        2 * x * (x + 1) * harm (n + 3) * ((2 * (x + 2)) / (2 * (x + 2))) by ring,
      div_self h2x2, mul_one]
  have hC1 : (3 : ℚ) / (4 * x) * (4 * x * (x + 1) * (x + 2)) = 3 * (x + 1) * (x + 2) := by
    rw [show (3 : ℚ) / (4 * x) * (4 * x * (x + 1) * (x + 2)) =
        3 * (x + 1) * (x + 2) * ((4 * x) / (4 * x)) by ring,
      div_self h4x, mul_one]
  have hD1 : (1 : ℚ) / (4 * (x + 1)) * (4 * x * (x + 1) * (x + 2)) = x * (x + 2) := by
    rw [show (1 : ℚ) / (4 * (x + 1)) * (4 * x * (x + 1) * (x + 2)) =
        x * (x + 2) * ((4 * (x + 1)) / (4 * (x + 1))) by ring,
      div_self h4x1, mul_one]
  have hC2 : (3 : ℚ) / (4 * (x + 1)) * (4 * x * (x + 1) * (x + 2)) = 3 * x * (x + 2) := by
    rw [show (3 : ℚ) / (4 * (x + 1)) * (4 * x * (x + 1) * (x + 2)) =
        3 * x * (x + 2) * ((4 * (x + 1)) / (4 * (x + 1))) by ring,
      div_self h4x1, mul_one]
  have hD2 : (1 : ℚ) / (4 * (x + 2)) * (4 * x * (x + 1) * (x + 2)) = x * (x + 1) := by
    rw [show (1 : ℚ) / (4 * (x + 2)) * (4 * x * (x + 1) * (x + 2)) =
        x * (x + 1) * ((4 * (x + 2)) / (4 * (x + 2))) by ring,
      div_self h4x2, mul_one]
  have hR : harm (n + 3) / (x * (x + 2)) * (4 * x * (x + 1) * (x + 2)) =
      4 * (x + 1) * harm (n + 3) := by
    rw [show harm (n + 3) / (x * (x + 2)) * (4 * x * (x + 1) * (x + 2)) =
        4 * (x + 1) * harm (n + 3) * ((x * (x + 2)) / (x * (x + 2))) by ring,
      div_self (mul_ne_zero hx0 hx2), mul_one]
  rw [sub_mul, sub_mul, add_mul, add_mul, sub_mul, hA, hB, hC1, hD1, hC2, hD2, hR]
  ring

private lemma sum_outer (N : ℕ) :
    (∑ n ∈ Finset.range N, harm (n + 3) / (((n : ℚ) + 1) * ((n : ℚ) + 3))) =
      7 / 4 - tailF N := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, tailF_zero]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← tailF_step N]
    ring

private lemma tailF_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => (tailF N : ℝ)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto
      (fun N : ℕ => ((harm (N + 1) : ℚ) : ℝ) / (2 * ((N : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have h := harm_succ_div_tendsto_zero.const_mul ((1 : ℝ) / 2)
    rw [mul_zero] at h
    refine h.congr fun N => ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have h2 : Filter.Tendsto
      (fun N : ℕ => ((harm (N + 2) : ℚ) : ℝ) / (2 * ((N : ℝ) + 2))) Filter.atTop (nhds 0) := by
    have h := (harm_succ_div_tendsto_zero.comp (Filter.tendsto_add_atTop_nat 1)).const_mul ((1 : ℝ) / 2)
    rw [mul_zero] at h
    refine h.congr fun N => ?_
    dsimp only [Function.comp_def]
    push_cast
    rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have h3 : Filter.Tendsto
      (fun N : ℕ => (3 : ℝ) / (4 * ((N : ℝ) + 1))) Filter.atTop (nhds 0) := by
    refine (tendsto_div_add_one_zero (3 / 4) (by norm_num)).congr fun N => ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have h4 : Filter.Tendsto
      (fun N : ℕ => (1 : ℝ) / (4 * ((N : ℝ) + 2))) Filter.atTop (nhds 0) := by
    refine ((tendsto_div_add_one_zero (1 / 4) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)).congr fun N => ?_
    dsimp only [Function.comp_def]
    push_cast
    rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hsum := ((h1.add h2).add h3).add h4
  simp only [add_zero] at hsum
  refine hsum.congr fun N => ?_
  dsimp only [tailF]
  push_cast
  rfl

theorem putnam_1978_b2 : (∑' i : ℕ+, ∑' j : ℕ+, (1 : ℚ) / (i ^ 2 * j + 2 * i * j + i * j ^ 2) = putnam_1978_b2_solution) := by
  simp_rw [inner_tsum]
  apply HasSum.tsum_eq
  rw [← Equiv.hasSum_iff natEquivPNat, hasSum_rat_iff_real]
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => ?_) _).mpr ?_
  · dsimp only [Function.comp_def, natEquivPNat]
    have hnn : (0 : ℝ) ≤ ((harm (n + 1 + 2) : ℚ) : ℝ) := by exact_mod_cast harm_nonneg (n + 1 + 2)
    push_cast
    positivity
  · have hsum_eq : ∀ N : ℕ,
        (∑ n ∈ Finset.range N,
          ((harm ((natEquivPNat n).1 + 2) /
            (((natEquivPNat n).1 : ℚ) * (((natEquivPNat n).1 : ℚ) + 2)) : ℚ) : ℝ)) =
        (7 : ℝ) / 4 - (tailF N : ℝ) := by
      intro N
      have hQ :
          (∑ n ∈ Finset.range N,
            harm ((natEquivPNat n).1 + 2) /
              (((natEquivPNat n).1 : ℚ) * (((natEquivPNat n).1 : ℚ) + 2))) =
          7 / 4 - tailF N := by
        rw [← sum_outer N]
        refine Finset.sum_congr rfl fun n _ => ?_
        change harm (n + 1 + 2) / (((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) + 2)) =
          harm (n + 3) / (((n : ℚ) + 1) * ((n : ℚ) + 3))
        push_cast
        rw [show (n : ℚ) + 1 + 2 = (n : ℚ) + 3 by ring]
      have hR := congrArg (Rat.cast (K := ℝ)) hQ
      push_cast at hR ⊢
      exact hR
    simp_rw [Function.comp_def, hsum_eq]
    have hlim := tailF_tendsto_zero.const_sub ((7 : ℝ) / 4)
    rw [sub_zero] at hlim
    simpa [putnam_1978_b2_solution] using hlim
