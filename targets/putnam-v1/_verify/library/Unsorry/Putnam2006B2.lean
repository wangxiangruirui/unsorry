import Mathlib

theorem putnam_2006_b2 (n : ℕ)
(npos : n > 0)
(X : Finset ℝ)
(hXcard : X.card = n)
: (∃ S ⊆ X, S ≠ ∅ ∧ ∃ m : ℤ, |m + ∑ s ∈ S, s| ≤ 1 / (n + 1)) := by
  let e : Fin n ≃ X := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hXcard])).symm
  let x : Fin n → ℝ := fun i => (e i).1
  have hx_inj : Function.Injective x := Subtype.val_injective.comp e.injective
  have hx_mem : ∀ i : Fin n, x i ∈ X := fun i => (e i).2
  let P (k : ℕ) : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), x i
  have hP0 : P 0 = 0 := by simp [P]
  have hmid : ∀ k₁ k₂ : ℕ, k₁ < k₂ → k₂ ≤ n →
      ∃ S ⊆ X, S ≠ ∅ ∧ ∑ s ∈ S, s = P k₂ - P k₁ := by
    intro k₁ k₂ hk12 hk2n
    let I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k₁ ≤ i.1 ∧ i.1 < k₂)
    refine ⟨I.image x, ?_, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
      exact hx_mem i
    · intro hemp
      have hi : (⟨k₁, by omega⟩ : Fin n) ∈ I := by
        simp [I, hk12]
      have hmem : x ⟨k₁, by omega⟩ ∈ I.image x := Finset.mem_image_of_mem x hi
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    · rw [Finset.sum_image (fun a _ b _ h => hx_inj h)]
      let I1 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < k₁)
      let I2 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < k₂)
      have hdisj : Disjoint I1 I := by
        rw [Finset.disjoint_left]
        intro i hi1 hi
        simp only [I1, I, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi
        omega
      have hunion : I2 = I1 ∪ I := by
        ext i
        simp only [I1, I2, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hsum : P k₂ = P k₁ + ∑ i ∈ I, x i := by
        dsimp only [P]
        change ∑ i ∈ I2, x i = (∑ i ∈ I1, x i) + ∑ i ∈ I, x i
        rw [hunion, Finset.sum_union hdisj]
      linarith
  let f (k : ℕ) : ℝ := Int.fract (P k)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases hlow : ∃ k : Fin n, f (k.1 + 1) ≤ 1 / ((n : ℝ) + 1)
  · rcases hlow with ⟨k, hk⟩
    rcases hmid 0 (k.1 + 1) (by omega) (by omega) with ⟨S, hSX, hSne, hSsum⟩
    refine ⟨S, hSX, hSne, -⌊P (k.1 + 1)⌋, ?_⟩
    rw [hSsum, hP0, sub_zero]
    have hval : ((-⌊P (k.1 + 1)⌋ : ℤ) : ℝ) + P (k.1 + 1) = f (k.1 + 1) := by
      simp only [f, Int.fract, Int.cast_neg]
      ring
    rw [hval, abs_of_nonneg (Int.fract_nonneg _)]
    exact hk
  · by_cases hhigh : ∃ k : Fin n, (n : ℝ) / ((n : ℝ) + 1) ≤ f (k.1 + 1)
    · rcases hhigh with ⟨k, hk⟩
      rcases hmid 0 (k.1 + 1) (by omega) (by omega) with ⟨S, hSX, hSne, hSsum⟩
      refine ⟨S, hSX, hSne, -(⌊P (k.1 + 1)⌋ + 1), ?_⟩
      rw [hSsum, hP0, sub_zero]
      have hval : ((-(⌊P (k.1 + 1)⌋ + 1) : ℤ) : ℝ) + P (k.1 + 1) = f (k.1 + 1) - 1 := by
        simp only [f, Int.fract, Int.cast_neg, Int.cast_add, Int.cast_one]
        ring
      rw [hval, abs_of_nonpos (by linarith [Int.fract_lt_one (P (k.1 + 1))])]
      have h1 : 1 - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
        field_simp [ne_of_gt hn1_pos]
        ring
      linarith
    · push_neg at hlow hhigh
      have hmid_bd : ∀ k : Fin n,
          (1 : ℝ) < f (k.1 + 1) * ((n : ℝ) + 1) ∧ f (k.1 + 1) * ((n : ℝ) + 1) < (n : ℝ) := by
        intro k
        constructor
        · exact (div_lt_iff₀ hn1_pos).mp (hlow k)
        · exact (lt_div_iff₀ hn1_pos).mp (hhigh k)
      have hfl_bd : ∀ k : Fin n,
          (1 : ℤ) ≤ ⌊f (k.1 + 1) * ((n : ℝ) + 1)⌋ ∧ ⌊f (k.1 + 1) * ((n : ℝ) + 1)⌋ < (n : ℤ) := by
        intro k
        rcases hmid_bd k with ⟨h1, h2⟩
        constructor
        · exact Int.le_floor.mpr (by exact_mod_cast le_of_lt h1)
        · exact Int.floor_lt.mpr (by exact_mod_cast h2)
      let bin : Fin n → Fin (n - 1) := fun k =>
        ⟨(⌊f (k.1 + 1) * ((n : ℝ) + 1)⌋ - 1).toNat, by
          have hb := hfl_bd k
          omega⟩
      have hcard_lt : Fintype.card (Fin (n - 1)) < Fintype.card (Fin n) := by
        simp only [Fintype.card_fin]
        omega
      rcases Fintype.exists_ne_map_eq_of_card_lt bin hcard_lt with ⟨k₁, k₂, hne, hbin⟩
      have hval_ne : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
      have hpair : ∀ (u v : Fin n), u.1 < v.1 → bin u = bin v →
          ∃ S ⊆ X, S ≠ ∅ ∧ ∃ m : ℤ, |m + ∑ s ∈ S, s| ≤ 1 / ((n : ℝ) + 1) := by
        intro u v huv hbuv
        have hfl_eq : ⌊f (u.1 + 1) * ((n : ℝ) + 1)⌋ = ⌊f (v.1 + 1) * ((n : ℝ) + 1)⌋ := by
          have h1 := congrArg Fin.val hbuv
          dsimp only [bin] at h1
          have hbu := hfl_bd u
          have hbv := hfl_bd v
          omega
        set b : ℤ := ⌊f (u.1 + 1) * ((n : ℝ) + 1)⌋
        have hu1 : (b : ℝ) ≤ f (u.1 + 1) * ((n : ℝ) + 1) := Int.floor_le _
        have hu2 : f (u.1 + 1) * ((n : ℝ) + 1) < (b : ℝ) + 1 := Int.lt_floor_add_one _
        have hv1 : (b : ℝ) ≤ f (v.1 + 1) * ((n : ℝ) + 1) := by rw [hfl_eq]; exact Int.floor_le _
        have hv2 : f (v.1 + 1) * ((n : ℝ) + 1) < (b : ℝ) + 1 := by
          rw [hfl_eq]; exact Int.lt_floor_add_one _
        have habs_mul : |(f (v.1 + 1) - f (u.1 + 1)) * ((n : ℝ) + 1)| ≤ 1 := by
          rw [sub_mul, abs_le]
          constructor <;> linarith
        have habs : |f (v.1 + 1) - f (u.1 + 1)| ≤ 1 / ((n : ℝ) + 1) := by
          rw [abs_mul, abs_of_pos hn1_pos] at habs_mul
          exact (le_div_iff₀ hn1_pos).mpr habs_mul
        rcases hmid (u.1 + 1) (v.1 + 1) (by omega) (by omega) with ⟨S, hSX, hSne, hSsum⟩
        refine ⟨S, hSX, hSne, ⌊P (u.1 + 1)⌋ - ⌊P (v.1 + 1)⌋, ?_⟩
        rw [hSsum]
        have hdiff : ((⌊P (u.1 + 1)⌋ - ⌊P (v.1 + 1)⌋ : ℤ) : ℝ) + (P (v.1 + 1) - P (u.1 + 1)) =
            f (v.1 + 1) - f (u.1 + 1) := by
          simp only [f, Int.fract, Int.cast_sub]
          ring
        rw [hdiff]
        exact habs
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact hpair k₁ k₂ hlt hbin
      · exact hpair k₂ k₁ hgt hbin.symm
