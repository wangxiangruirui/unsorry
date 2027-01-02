import Mathlib

open Topology Filter Set Polynomial Function
noncomputable abbrev putnam_1981_a1_solution : ℝ := 1/8

private lemma sum_Icc_nat_real (q : ℕ) :
    ∑ r ∈ Finset.Icc 1 q, (r : ℝ) = (q : ℝ) * ((q : ℝ) + 1) / 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : q + 1 ∉ Finset.Icc 1 q := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

private lemma sum_Icc_fifth_pow (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (5 : ℝ) ^ j = (1 - (1 / 5 : ℝ) ^ J) / 4 := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hsplit : Finset.Icc 1 (J + 1) = insert (J + 1) (Finset.Icc 1 J) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : J + 1 ∉ Finset.Icc 1 J := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    have h1 : (1 : ℝ) / (5 : ℝ) ^ (J + 1) = (1 / 5 : ℝ) ^ J * (1 / 5 : ℝ) := by
      rw [pow_succ, one_div, one_div, inv_pow, mul_inv]
    have h2 : (1 / 5 : ℝ) ^ (J + 1) = (1 / 5 : ℝ) ^ J * (1 / 5 : ℝ) := by
      rw [pow_succ]
    linarith

private lemma factorization_five_eq_sum {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    m.factorization 5 = ∑ j ∈ Finset.Icc 1 n, if 5 ^ j ∣ m then 1 else 0 := by
  rw [← Finset.card_filter]
  set v := m.factorization 5
  have hv_le : v ≤ n := by
    have hdvd : 5 ^ v ∣ m := Nat.ordProj_dvd m 5
    have hle : 5 ^ v ≤ m := Nat.le_of_dvd (by omega) hdvd
    have h1 : v < 2 ^ v := Nat.lt_two_pow_self
    have h2 : 2 ^ v ≤ 5 ^ v := Nat.pow_le_pow_left (by decide) v
    omega
  have hset : (Finset.Icc 1 n).filter (fun j => 5 ^ j ∣ m) = Finset.Icc 1 v := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, _⟩, hdvd⟩
      exact ⟨hj1, (Nat.prime_five.pow_dvd_iff_le_factorization (by omega)).mp hdvd⟩
    · rintro ⟨hj1, hjv⟩
      exact ⟨⟨hj1, le_trans hjv hv_le⟩,
        (Nat.prime_five.pow_dvd_iff_le_factorization (by omega)).mpr hjv⟩
  rw [hset, Nat.card_Icc]
  omega

theorem putnam_1981_a1 (P : ℕ → ℕ → Prop)
    (hP : ∀ n k, P n k ↔ 5^k ∣ ∏ m ∈ Finset.Icc 1 n, (m^m : ℤ))
    (E : ℕ → ℕ)
    (hE : ∀ n ∈ Ici 1, P n (E n) ∧ ∀ k : ℕ, P n k → k ≤ E n) :
    Tendsto (fun n : ℕ => ((E n) : ℝ)/n^2) atTop (𝓝 putnam_1981_a1_solution) := by
  have hE_eq : ∀ n : ℕ, 1 ≤ n →
      ((E n : ℕ) : ℝ) =
      ∑ j ∈ Finset.Icc 1 n, (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) *
        (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2 := by
    intro n hn
    let M : ℕ := ∏ m ∈ Finset.Icc 1 n, m ^ m
    have hM_ne : M ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      exact pow_ne_zero m (by omega)
    have hM_cast : (M : ℤ) = ∏ m ∈ Finset.Icc 1 n, ((m : ℤ) ^ m) := by
      dsimp only [M]
      push_cast
      rfl
    have hP_iff : ∀ k : ℕ, P n k ↔ k ≤ M.factorization 5 := by
      intro k
      rw [hP n k, ← hM_cast]
      have hdvd : ((5 : ℤ) ^ k ∣ (M : ℤ)) ↔ 5 ^ k ∣ M := by
        exact_mod_cast Int.ofNat_dvd (m := 5 ^ k) (n := M)
      rw [hdvd, Nat.prime_five.pow_dvd_iff_le_factorization hM_ne]
    have hE_nat : E n = M.factorization 5 := by
      have h1 := (hE n hn).1
      have h2 := (hE n hn).2
      have hle1 : E n ≤ M.factorization 5 := (hP_iff (E n)).mp h1
      have hle2 : M.factorization 5 ≤ E n := h2 (M.factorization 5) ((hP_iff _).mpr le_rfl)
      omega
    have hM_fac : M.factorization 5 = ∑ m ∈ Finset.Icc 1 n, m * m.factorization 5 := by
      dsimp only [M]
      rw [Nat.factorization_prod (fun m hm => pow_ne_zero m (by have := (Finset.mem_Icc.mp hm).1; omega)),
        Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hswap : M.factorization 5 =
        ∑ j ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 n, if 5 ^ j ∣ m then m else 0 := by
      rw [hM_fac]
      have hterm : ∀ m ∈ Finset.Icc 1 n,
          m * m.factorization 5 = ∑ j ∈ Finset.Icc 1 n, if 5 ^ j ∣ m then m else 0 := by
        intro m hm
        rw [factorization_five_eq_sum (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    rw [hE_nat, hswap, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner_nat : (∑ m ∈ Finset.Icc 1 n, if 5 ^ j ∣ m then m else 0) =
        5 ^ j * ∑ r ∈ Finset.Icc 1 (n / 5 ^ j), r := by
      rw [← Finset.sum_filter]
      have h5pos : 0 < 5 ^ j := pow_pos (by decide) j
      have himg : (Finset.Icc 1 n).filter (fun m => 5 ^ j ∣ m) =
          (Finset.Icc 1 (n / 5 ^ j)).image (fun r => 5 ^ j * r) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hm1, hmn⟩, ⟨r, rfl⟩⟩
          refine ⟨r, ⟨?_, ?_⟩, rfl⟩
          · by_contra h0
            have hr0 : r = 0 := by omega
            subst hr0
            omega
          · exact (Nat.le_div_iff_mul_le h5pos).mpr (by rw [mul_comm]; exact hmn)
        · rintro ⟨r, ⟨hr1, hrd⟩, rfl⟩
          have hmul : r * 5 ^ j ≤ n := (Nat.le_div_iff_mul_le h5pos).mp hrd
          refine ⟨⟨?_, by rw [mul_comm]; exact hmul⟩, ⟨r, rfl⟩⟩
          exact Nat.mul_pos h5pos (by omega)
      rw [himg, Finset.sum_image (fun r1 _ r2 _ h => Nat.eq_of_mul_eq_mul_left h5pos h),
        ← Finset.mul_sum]
    rw [hinner_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum, sum_Icc_nat_real]
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow0 : Tendsto (fun J : ℕ => (1 / 5 : ℝ) ^ J) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rcases (Metric.tendsto_atTop.mp hpow0) (2 * ε) (by linarith) with ⟨J, hJ⟩
  have hJ_bound : (1 / 5 : ℝ) ^ J < 2 * ε := by
    have h1 := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  rcases exists_nat_gt (2 * (J : ℝ) / ε) with ⟨N0, hN0⟩
  refine ⟨max (max N0 J) 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnJ : J ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnN0 : N0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hJn : (J : ℝ) / (n : ℝ) < ε / 2 := by
    have h1 : 2 * (J : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hnN0)
    rw [div_lt_iff₀ hn_pos]
    have h2 : 2 * (J : ℝ) < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  rw [Real.dist_eq, hE_eq n hn1]
  dsimp only [putnam_1981_a1_solution]
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 J ∪ Finset.Icc (J + 1) n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 J) (Finset.Icc (J + 1) n) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have a := (Finset.mem_Icc.mp h1).2
    have b := (Finset.mem_Icc.mp h2).1
    omega
  -- Upper bound
  have hupper : (∑ j ∈ Finset.Icc 1 n,
      (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2) / (n : ℝ) ^ 2 <
      1 / 8 + ε := by
    rw [hsplit, Finset.sum_union hdisj]
    have hpart1 : ∑ j ∈ Finset.Icc 1 J,
        (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2 ≤
        ((n : ℝ) ^ 2 / 2) * (∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (5 : ℝ) ^ j) +
        (J : ℝ) * (n : ℝ) / 2 := by
      have hterm : ∀ j ∈ Finset.Icc 1 J,
          (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2 ≤
          ((n : ℝ) ^ 2 / 2) * ((1 : ℝ) / (5 : ℝ) ^ j) + (n : ℝ) / 2 := by
        intro j _
        have h5pos : (0 : ℝ) < (5 : ℝ) ^ j := by positivity
        have hq_le : (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.mul_div_le n (5 ^ j)
        have hq_nn : (0 : ℝ) ≤ ((n / 5 ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
        have hsq : (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / (5 : ℝ) ^ j := by
          rw [le_div_iff₀ h5pos]
          have : (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) ^ 2 * (5 : ℝ) ^ j =
              ((5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ)) ^ 2 := by ring
          rw [this]
          nlinarith [mul_nonneg (le_of_lt h5pos) hq_nn]
        have hrew : ((n : ℝ) ^ 2 / 2) * ((1 : ℝ) / (5 : ℝ) ^ j) =
            ((n : ℝ) ^ 2 / (5 : ℝ) ^ j) / 2 := by ring
        rw [hrew]
        linarith [show (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2 =
          ((5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) ^ 2) / 2 +
          ((5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ)) / 2 by ring]
      calc ∑ j ∈ Finset.Icc 1 J,
            (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2
          ≤ ∑ j ∈ Finset.Icc 1 J, (((n : ℝ) ^ 2 / 2) * ((1 : ℝ) / (5 : ℝ) ^ j) + (n : ℝ) / 2) :=
            Finset.sum_le_sum hterm
        _ = ((n : ℝ) ^ 2 / 2) * (∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (5 : ℝ) ^ j) +
            ∑ _j ∈ Finset.Icc 1 J, ((n : ℝ) / 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = ((n : ℝ) ^ 2 / 2) * (∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (5 : ℝ) ^ j) +
            (J : ℝ) * (n : ℝ) / 2 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : J + 1 - 1 = J := by omega
            rw [this]
            ring
    have hpart2 : ∑ j ∈ Finset.Icc (J + 1) n,
        (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2 ≤
        (n : ℝ) ^ 2 * (∑ j ∈ Finset.Icc (J + 1) n, (1 : ℝ) / (5 : ℝ) ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h5pos : (0 : ℝ) < (5 : ℝ) ^ j := by positivity
      have hq_nat : (n / 5 ^ j) * (n / 5 ^ j + 1) ≤ 2 * (n / 5 ^ j) ^ 2 := by
        rcases Nat.eq_zero_or_pos (n / 5 ^ j) with h0 | hpos
        · simp [h0]
        · nlinarith
      have hq_real : ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) ≤
          2 * ((n / 5 ^ j : ℕ) : ℝ) ^ 2 := by exact_mod_cast hq_nat
      have hq_le : (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.mul_div_le n (5 ^ j)
      have hstep1 : (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2 ≤
          (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hq_real (le_of_lt h5pos)
        linarith
      have hstep2 : (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ((1 : ℝ) / (5 : ℝ) ^ j) := by
        rw [mul_one_div, le_div_iff₀ h5pos]
        have : (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) ^ 2 * (5 : ℝ) ^ j =
            ((5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ)) ^ 2 := by ring
        rw [this]
        nlinarith [mul_nonneg (le_of_lt h5pos) (Nat.cast_nonneg (n / 5 ^ j))]
      exact le_trans hstep1 hstep2
    have hgeo_tail : ∑ j ∈ Finset.Icc (J + 1) n, (1 : ℝ) / (5 : ℝ) ^ j ≤ (1 / 5 : ℝ) ^ J / 4 := by
      have hsum_all := sum_Icc_fifth_pow n
      rw [hsplit, Finset.sum_union hdisj, sum_Icc_fifth_pow J] at hsum_all
      have h5n_nn : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ n := by positivity
      linarith
    have hgeo_head : ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (5 : ℝ) ^ j ≤ 1 / 4 := by
      rw [sum_Icc_fifth_pow J]
      have : (0 : ℝ) ≤ (1 / 5 : ℝ) ^ J := by positivity
      linarith
    have hsum_tot : (∑ j ∈ Finset.Icc 1 J,
          (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2) +
        (∑ j ∈ Finset.Icc (J + 1) n,
          (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2) ≤
        (n : ℝ) ^ 2 * (1 / 8 + (J : ℝ) / (2 * (n : ℝ)) + (1 / 5 : ℝ) ^ J / 4) := by
      have h1 : ((n : ℝ) ^ 2 / 2) * (∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (5 : ℝ) ^ j) ≤
          (n : ℝ) ^ 2 / 8 := by nlinarith [sq_nonneg (n : ℝ)]
      have h2 : (n : ℝ) ^ 2 * (∑ j ∈ Finset.Icc (J + 1) n, (1 : ℝ) / (5 : ℝ) ^ j) ≤
          (n : ℝ) ^ 2 * ((1 / 5 : ℝ) ^ J / 4) :=
        mul_le_mul_of_nonneg_left hgeo_tail (sq_nonneg _)
      have h3 : (n : ℝ) ^ 2 * ((J : ℝ) / (2 * (n : ℝ))) = (J : ℝ) * (n : ℝ) / 2 := by
        field_simp [ne_of_gt hn_pos]
      linarith
    have hdiv : ((∑ j ∈ Finset.Icc 1 J,
          (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2) +
        (∑ j ∈ Finset.Icc (J + 1) n,
          (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2)) / (n : ℝ) ^ 2 ≤
        1 / 8 + (J : ℝ) / (2 * (n : ℝ)) + (1 / 5 : ℝ) ^ J / 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
      linarith
    have hJn2 : (J : ℝ) / (2 * (n : ℝ)) = ((J : ℝ) / (n : ℝ)) / 2 := by ring
    linarith
  -- Lower bound
  have hlower : 1 / 8 - ε <
      (∑ j ∈ Finset.Icc 1 n,
        (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2) / (n : ℝ) ^ 2 := by
    have hsub : ∑ j ∈ Finset.Icc 1 J,
        (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2 ≤
        ∑ j ∈ Finset.Icc 1 n,
        (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnJ)
        (fun j _ _ => by positivity)
    have hhead_ge : ((n : ℝ) ^ 2 / 2) * (∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (5 : ℝ) ^ j) -
        (J : ℝ) * (n : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 J,
          (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2 := by
      have hterm : ∀ j ∈ Finset.Icc 1 J,
          ((n : ℝ) ^ 2 / 2) * ((1 : ℝ) / (5 : ℝ) ^ j) - (n : ℝ) ≤
          (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2 := by
        intro j _
        have h5pos : (0 : ℝ) < (5 : ℝ) ^ j := by positivity
        set x : ℝ := (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ)
        have hx_nn : 0 ≤ x := by positivity
        have hx_gt : (n : ℝ) - (5 : ℝ) ^ j < x := by
          have hlt : n < 5 ^ j * (n / 5 ^ j + 1) := by
            have := Nat.lt_div_mul_add (a := n) (b := 5 ^ j) (pow_pos (by decide) j)
            linarith [show 5 ^ j * (n / 5 ^ j + 1) = n / 5 ^ j * 5 ^ j + 5 ^ j by ring]
          have hltR : (n : ℝ) < (5 : ℝ) ^ j * (((n / 5 ^ j : ℕ) : ℝ) + 1) := by
            exact_mod_cast hlt
          linarith [show (5 : ℝ) ^ j * (((n / 5 ^ j : ℕ) : ℝ) + 1) = x + (5 : ℝ) ^ j by
            dsimp only [x]; ring]
        have hx2 : (n : ℝ) ^ 2 - 2 * (n : ℝ) * (5 : ℝ) ^ j ≤ x ^ 2 := by
          rcases le_or_gt ((5 : ℝ) ^ j) (n : ℝ) with hle | hgt
          · have : ((n : ℝ) - (5 : ℝ) ^ j) ^ 2 ≤ x ^ 2 := by nlinarith
            nlinarith [sq_nonneg ((5 : ℝ) ^ j)]
          · nlinarith [sq_nonneg x]
        have hdiv2 : ((n : ℝ) ^ 2 / 2) * ((1 : ℝ) / (5 : ℝ) ^ j) - (n : ℝ) ≤
            x ^ 2 / (2 * (5 : ℝ) ^ j) := by
          have hrew : ((n : ℝ) ^ 2 / 2) * ((1 : ℝ) / (5 : ℝ) ^ j) - (n : ℝ) =
              ((n : ℝ) ^ 2 - 2 * (n : ℝ) * (5 : ℝ) ^ j) / (2 * (5 : ℝ) ^ j) := by
            field_simp [ne_of_gt h5pos]
          rw [hrew]
          exact div_le_div_of_nonneg_right hx2 (by positivity)
        have hxeq : x ^ 2 / (2 * (5 : ℝ) ^ j) =
            (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) ^ 2 / 2 := by
          dsimp only [x]
          field_simp [ne_of_gt h5pos]
        rw [hxeq] at hdiv2
        have hq_nn : (0 : ℝ) ≤ (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) := by positivity
        linarith [show (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2 =
          (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) ^ 2 / 2 +
          (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) / 2 by ring]
      calc ((n : ℝ) ^ 2 / 2) * (∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (5 : ℝ) ^ j) - (J : ℝ) * (n : ℝ)
          = ∑ j ∈ Finset.Icc 1 J, (((n : ℝ) ^ 2 / 2) * ((1 : ℝ) / (5 : ℝ) ^ j) - (n : ℝ)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
              nsmul_eq_mul]
            have : J + 1 - 1 = J := by omega
            rw [this]
        _ ≤ ∑ j ∈ Finset.Icc 1 J,
              (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2 :=
            Finset.sum_le_sum hterm
    rw [sum_Icc_fifth_pow J] at hhead_ge
    have hdiv : (1 - (1 / 5 : ℝ) ^ J) / 8 - (J : ℝ) / (n : ℝ) ≤
        (∑ j ∈ Finset.Icc 1 n,
          (5 : ℝ) ^ j * ((n / 5 ^ j : ℕ) : ℝ) * (((n / 5 ^ j : ℕ) : ℝ) + 1) / 2) / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
      have hrew : ((1 - (1 / 5 : ℝ) ^ J) / 8 - (J : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 =
          ((n : ℝ) ^ 2 / 2) * ((1 - (1 / 5 : ℝ) ^ J) / 4) - (J : ℝ) * (n : ℝ) := by
        field_simp [ne_of_gt hn_pos]
        ring
      rw [hrew]
      exact le_trans hhead_ge hsub
    linarith
  rw [abs_lt]
  constructor <;> linarith
