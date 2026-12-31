import Mathlib

structure goodPairs (s : Fin 100 ↪ ℕ+) where
    (i j : Fin 100)
    (ratio : s i = 2 * s j ∨ s i = 3 * s j)
deriving Fintype

private def v2 (x : ℕ+) : ℕ := (x : ℕ).factorization 2

private def v3 (x : ℕ+) : ℕ := (x : ℕ).factorization 3

private def part6 (x : ℕ+) : ℕ := (x : ℕ) / (2 ^ v2 x * 3 ^ v3 x)

private lemma mul_part6_eq (x : ℕ+) : 2 ^ v2 x * 3 ^ v3 x * part6 x = (x : ℕ) := by
  have h2 : 2 ^ v2 x ∣ (x : ℕ) := Nat.ordProj_dvd (x : ℕ) 2
  have h3 : 3 ^ v3 x ∣ (x : ℕ) := Nat.ordProj_dvd (x : ℕ) 3
  have hcop : Nat.Coprime (2 ^ v2 x) (3 ^ v3 x) :=
    (by decide : Nat.Coprime 2 3).pow (v2 x) (v3 x)
  have hdvd : 2 ^ v2 x * 3 ^ v3 x ∣ (x : ℕ) := hcop.mul_dvd_of_dvd_of_dvd h2 h3
  exact Nat.mul_div_cancel' hdvd

private lemma eq_of_v2_v3_part6 {x y : ℕ+} (h2 : v2 x = v2 y) (h3 : v3 x = v3 y)
    (h6 : part6 x = part6 y) : x = y := by
  apply Subtype.ext
  change (x : ℕ) = (y : ℕ)
  rw [← mul_part6_eq x, ← mul_part6_eq y, h2, h3, h6]

private lemma v2_two_mul (y : ℕ+) : v2 (2 * y) = v2 y + 1 := by
  simp only [v2, PNat.mul_coe, PNat.val_ofNat]
  rw [Nat.factorization_mul (by norm_num) y.ne_zero, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, add_comm]

private lemma v3_two_mul (y : ℕ+) : v3 (2 * y) = v3 y := by
  simp only [v3, PNat.mul_coe, PNat.val_ofNat]
  rw [Nat.factorization_mul (by norm_num) y.ne_zero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add]

private lemma part6_two_mul (y : ℕ+) : part6 (2 * y) = part6 y := by
  have h1 := mul_part6_eq (2 * y)
  have h2 := mul_part6_eq y
  rw [v2_two_mul, v3_two_mul, PNat.mul_coe, PNat.val_ofNat] at h1
  have hpos : 0 < 2 ^ (v2 y + 1) * 3 ^ v3 y := by positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc 2 ^ (v2 y + 1) * 3 ^ v3 y * part6 (2 * y)
      = 2 * (y : ℕ) := h1
    _ = 2 * (2 ^ v2 y * 3 ^ v3 y * part6 y) := by rw [h2]
    _ = 2 ^ (v2 y + 1) * 3 ^ v3 y * part6 y := by rw [pow_succ]; ring

private lemma v2_three_mul (y : ℕ+) : v2 (3 * y) = v2 y := by
  simp only [v2, PNat.mul_coe, PNat.val_ofNat]
  rw [Nat.factorization_mul (by norm_num) y.ne_zero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add]

private lemma v3_three_mul (y : ℕ+) : v3 (3 * y) = v3 y + 1 := by
  simp only [v3, PNat.mul_coe, PNat.val_ofNat]
  rw [Nat.factorization_mul (by norm_num) y.ne_zero, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_three, add_comm]

private lemma part6_three_mul (y : ℕ+) : part6 (3 * y) = part6 y := by
  have h1 := mul_part6_eq (3 * y)
  have h2 := mul_part6_eq y
  rw [v2_three_mul, v3_three_mul, PNat.mul_coe, PNat.val_ofNat] at h1
  have hpos : 0 < 2 ^ v2 y * 3 ^ (v3 y + 1) := by positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc 2 ^ v2 y * 3 ^ (v3 y + 1) * part6 (3 * y)
      = 3 * (y : ℕ) := h1
    _ = 3 * (2 ^ v2 y * 3 ^ v3 y * part6 y) := by rw [h2]
    _ = 2 ^ v2 y * 3 ^ (v3 y + 1) * part6 y := by rw [pow_succ]; ring

private lemma card_A2_union_A3 (n : ℕ) (s : Fin n ↪ ℕ+) :
    ((Finset.univ.filter fun p : Fin n × Fin n => s p.1 = 2 * s p.2) ∪
      (Finset.univ.filter fun p : Fin n × Fin n => s p.1 = 3 * s p.2)).card =
      (Finset.univ.filter fun i : Fin n => ∃ j : Fin n, s i = 2 * s j).card +
      (Finset.univ.filter fun i : Fin n => ∃ j : Fin n, s i = 3 * s j).card := by
  let A2 : Finset (Fin n × Fin n) := Finset.univ.filter fun p => s p.1 = 2 * s p.2
  let A3 : Finset (Fin n × Fin n) := Finset.univ.filter fun p => s p.1 = 3 * s p.2
  let P2 : Finset (Fin n) := Finset.univ.filter fun i => ∃ j, s i = 2 * s j
  let P3 : Finset (Fin n) := Finset.univ.filter fun i => ∃ j, s i = 3 * s j
  have hdisj : Disjoint A2 A3 := by
    rw [Finset.disjoint_left]
    intro p h2 h3
    have e2 : (s p.1 : ℕ) = 2 * (s p.2 : ℕ) := by
      simpa [A2] using congr_arg Subtype.val (Finset.mem_filter.mp h2).2
    have e3 : (s p.1 : ℕ) = 3 * (s p.2 : ℕ) := by
      simpa [A3] using congr_arg Subtype.val (Finset.mem_filter.mp h3).2
    have hpos : 0 < (s p.2 : ℕ) := (s p.2).pos
    omega
  have hA2 : A2.card = P2.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.2, (Finset.mem_filter.mp hp).2⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have e1 := (Finset.mem_filter.mp hp₁).2
      have e2 := (Finset.mem_filter.mp hp₂).2
      rw [heq] at e1
      have hval : (s p₁.2 : ℕ) = (s p₂.2 : ℕ) := by
        have h : ((2 * s p₁.2 : ℕ+) : ℕ) = ((2 * s p₂.2 : ℕ+) : ℕ) :=
          congr_arg (fun z : ℕ+ => (z : ℕ)) (e1.symm.trans e2)
        change 2 * (s p₁.2 : ℕ) = 2 * (s p₂.2 : ℕ) at h
        omega
      exact Prod.ext heq (s.injective (Subtype.ext hval))
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj⟩
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  have hA3 : A3.card = P3.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.2, (Finset.mem_filter.mp hp).2⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have e1 := (Finset.mem_filter.mp hp₁).2
      have e2 := (Finset.mem_filter.mp hp₂).2
      rw [heq] at e1
      have hval : (s p₁.2 : ℕ) = (s p₂.2 : ℕ) := by
        have h : ((3 * s p₁.2 : ℕ+) : ℕ) = ((3 * s p₂.2 : ℕ+) : ℕ) :=
          congr_arg (fun z : ℕ+ => (z : ℕ)) (e1.symm.trans e2)
        change 3 * (s p₁.2 : ℕ) = 3 * (s p₂.2 : ℕ) at h
        omega
      exact Prod.ext heq (s.injective (Subtype.ext hval))
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj⟩
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  change (A2 ∪ A3).card = P2.card + P3.card
  rw [Finset.card_union_of_disjoint hdisj, hA2, hA3]

private lemma card_subtype_pairs (n : ℕ) (s : Fin n ↪ ℕ+) :
    Fintype.card { p : Fin n × Fin n // s p.1 = 2 * s p.2 ∨ s p.1 = 3 * s p.2 } =
      (Finset.univ.filter fun i : Fin n => ∃ j : Fin n, s i = 2 * s j).card +
      (Finset.univ.filter fun i : Fin n => ∃ j : Fin n, s i = 3 * s j).card := by
  rw [Fintype.card_subtype, ← card_A2_union_A3 n s]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_goodPairs_eq (s : Fin 100 ↪ ℕ+) :
    Fintype.card (goodPairs s) =
      (Finset.univ.filter fun i : Fin 100 => ∃ j : Fin 100, s i = 2 * s j).card +
      (Finset.univ.filter fun i : Fin 100 => ∃ j : Fin 100, s i = 3 * s j).card := by
  rw [← card_subtype_pairs 100 s]
  exact Fintype.card_congr
    { toFun := fun p => ⟨(p.i, p.j), p.ratio⟩
      invFun := fun ⟨p, hp⟩ => ⟨p.1, p.2, hp⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }

private lemma sum_sq_le_sq_sum {ι : Type*} [DecidableEq ι] (t : Finset ι) (f : ι → ℕ) :
    ∑ u ∈ t, (f u) ^ 2 ≤ (∑ u ∈ t, f u) ^ 2 := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    omega

private lemma four_mul_le_add_sq (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

private lemma card_pairs_sum_le (n : ℕ) (hn : 0 < n) (s : Fin n ↪ ℕ+) :
    ∃ k : ℕ, 4 * n ≤ k ^ 2 ∧
      (Finset.univ.filter fun i : Fin n => ∃ j : Fin n, s i = 2 * s j).card +
      (Finset.univ.filter fun i : Fin n => ∃ j : Fin n, s i = 3 * s j).card + k ≤ 2 * n := by
  set P2 := Finset.univ.filter fun i : Fin n => ∃ j : Fin n, s i = 2 * s j
  set P3 := Finset.univ.filter fun i : Fin n => ∃ j : Fin n, s i = 3 * s j
  let Rows : Finset (ℕ × ℕ) := (Finset.univ : Finset (Fin n)).image fun i => (v3 (s i), part6 (s i))
  let Cols : Finset (ℕ × ℕ) := (Finset.univ : Finset (Fin n)).image fun i => (v2 (s i), part6 (s i))
  have hP2_le : P2.card + Rows.card ≤ n := by
    have hcomp : P2.card + (Finset.univ \ P2).card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hle : P2.card ≤ n := by
        simpa using Finset.card_le_univ P2
      omega
    have hR_le : Rows.card ≤ (Finset.univ \ P2).card := by
      have hex : ∀ r ∈ Rows, ∃ i : Fin n,
          (v3 (s i), part6 (s i)) = r ∧ i ∈ Finset.univ \ P2 := by
        intro r hr
        let F := Finset.univ.filter fun i : Fin n => (v3 (s i), part6 (s i)) = r
        have hne : F.Nonempty := by
          rcases Finset.mem_image.mp hr with ⟨i, _, hi⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        obtain ⟨i₀, hi₀F, hmin⟩ := Finset.exists_min_image F (fun i => v2 (s i)) hne
        have hir : (v3 (s i₀), part6 (s i₀)) = r := (Finset.mem_filter.mp hi₀F).2
        refine ⟨i₀, hir, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro hi₀P2
        rcases (Finset.mem_filter.mp hi₀P2).2 with ⟨j, hj⟩
        have hjF : j ∈ F := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hir, hj, v3_two_mul, part6_two_mul]
        have hle := hmin j hjF
        rw [hj, v2_two_mul] at hle
        omega
      classical
      let pick : (ℕ × ℕ) → Fin n := fun r =>
        if hr : r ∈ Rows then (hex r hr).choose else ⟨0, hn⟩
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro r hr
        have hr' : r ∈ Rows := Finset.mem_coe.mp hr
        simp only [pick, dif_pos hr']
        exact Finset.mem_coe.mpr (hex r hr').choose_spec.2
      · intro r₁ hr₁ r₂ hr₂ heq
        have hr₁' : r₁ ∈ Rows := Finset.mem_coe.mp hr₁
        have hr₂' : r₂ ∈ Rows := Finset.mem_coe.mp hr₂
        simp only [pick, dif_pos hr₁', dif_pos hr₂'] at heq
        have h1 := (hex r₁ hr₁').choose_spec.1
        have h2 := (hex r₂ hr₂').choose_spec.1
        rw [heq] at h1
        exact h1.symm.trans h2
    omega
  have hP3_le : P3.card + Cols.card ≤ n := by
    have hcomp : P3.card + (Finset.univ \ P3).card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      have hle : P3.card ≤ n := by
        simpa using Finset.card_le_univ P3
      omega
    have hC_le : Cols.card ≤ (Finset.univ \ P3).card := by
      have hex : ∀ c ∈ Cols, ∃ i : Fin n,
          (v2 (s i), part6 (s i)) = c ∧ i ∈ Finset.univ \ P3 := by
        intro c hc
        let F := Finset.univ.filter fun i : Fin n => (v2 (s i), part6 (s i)) = c
        have hne : F.Nonempty := by
          rcases Finset.mem_image.mp hc with ⟨i, _, hi⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        obtain ⟨i₀, hi₀F, hmin⟩ := Finset.exists_min_image F (fun i => v3 (s i)) hne
        have hic : (v2 (s i₀), part6 (s i₀)) = c := (Finset.mem_filter.mp hi₀F).2
        refine ⟨i₀, hic, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        intro hi₀P3
        rcases (Finset.mem_filter.mp hi₀P3).2 with ⟨j, hj⟩
        have hjF : j ∈ F := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hic, hj, v2_three_mul, part6_three_mul]
        have hle := hmin j hjF
        rw [hj, v3_three_mul] at hle
        omega
      classical
      let pick : (ℕ × ℕ) → Fin n := fun c =>
        if hc : c ∈ Cols then (hex c hc).choose else ⟨0, hn⟩
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro c hc
        have hc' : c ∈ Cols := Finset.mem_coe.mp hc
        simp only [pick, dif_pos hc']
        exact Finset.mem_coe.mpr (hex c hc').choose_spec.2
      · intro c₁ hc₁ c₂ hc₂ heq
        have hc₁' : c₁ ∈ Cols := Finset.mem_coe.mp hc₁
        have hc₂' : c₂ ∈ Cols := Finset.mem_coe.mp hc₂
        simp only [pick, dif_pos hc₁', dif_pos hc₂'] at heq
        have h1 := (hex c₁ hc₁').choose_spec.1
        have h2 := (hex c₂ hc₂').choose_spec.1
        rw [heq] at h1
        exact h1.symm.trans h2
    omega
  let M : Finset ℕ := (Finset.univ : Finset (Fin n)).image fun i => part6 (s i)
  have hsumS : ∑ u ∈ M, (Finset.univ.filter fun i : Fin n => part6 (s i) = u).card = n := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n))) (t := M) (f := fun i => part6 (s i))
      (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [← hfib, Finset.card_univ, Fintype.card_fin]
  have hsumR : ∑ u ∈ M, (Rows.filter fun p => p.2 = u).card = Rows.card := by
    symm
    refine Finset.card_eq_sum_card_fiberwise (s := Rows) (t := M) (f := Prod.snd) ?_
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hsumC : ∑ u ∈ M, (Cols.filter fun p => p.2 = u).card = Cols.card := by
    symm
    refine Finset.card_eq_sum_card_fiberwise (s := Cols) (t := M) (f := Prod.snd) ?_
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hfiber_le : ∀ u ∈ M,
      4 * (Finset.univ.filter fun i : Fin n => part6 (s i) = u).card ≤
        ((Rows.filter fun p => p.2 = u).card + (Cols.filter fun p => p.2 = u).card) ^ 2 := by
    intro u _
    have hprod : (Finset.univ.filter fun i : Fin n => part6 (s i) = u).card ≤
        ((Rows.filter fun p => p.2 = u) ×ˢ (Cols.filter fun p => p.2 = u)).card := by
      refine Finset.card_le_card_of_injOn
        (fun i => ((v3 (s i), part6 (s i)), (v2 (s i), part6 (s i)))) ?_ ?_
      · intro i hi
        have hiu : part6 (s i) = u := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hiu⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hiu⟩
      · intro i₁ _ i₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact s.injective (eq_of_v2_v3_part6 heq.2.1 heq.1.1 heq.1.2)
    rw [Finset.card_product] at hprod
    exact le_trans (Nat.mul_le_mul_left 4 hprod) (four_mul_le_add_sq _ _)
  have h4n : 4 * n ≤ (Rows.card + Cols.card) ^ 2 := by
    calc 4 * n
        = 4 * ∑ u ∈ M, (Finset.univ.filter fun i : Fin n => part6 (s i) = u).card := by rw [hsumS]
      _ = ∑ u ∈ M, 4 * (Finset.univ.filter fun i : Fin n => part6 (s i) = u).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ u ∈ M, ((Rows.filter fun p => p.2 = u).card + (Cols.filter fun p => p.2 = u).card) ^ 2 :=
          Finset.sum_le_sum hfiber_le
      _ ≤ (∑ u ∈ M, ((Rows.filter fun p => p.2 = u).card + (Cols.filter fun p => p.2 = u).card)) ^ 2 :=
          sum_sq_le_sq_sum M _
      _ = (Rows.card + Cols.card) ^ 2 := by rw [Finset.sum_add_distrib, hsumR, hsumC]
  exact ⟨Rows.card + Cols.card, h4n, by omega⟩

private lemma card_goodPairs_le (s : Fin 100 ↪ ℕ+) : Fintype.card (goodPairs s) ≤ 180 := by
  rw [card_goodPairs_eq]
  obtain ⟨k, hk1, hk2⟩ := card_pairs_sum_le 100 (by decide) s
  have hk20 : 20 ≤ k := by nlinarith
  omega

private def gridVal (i : Fin 100) : ℕ+ :=
  ⟨2 ^ (i.val / 10) * 3 ^ (i.val % 10), by positivity⟩

private lemma v2_gridVal (i : Fin 100) : v2 (gridVal i) = i.val / 10 := by
  change (2 ^ (i.val / 10) * 3 ^ (i.val % 10)).factorization 2 = i.val / 10
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
    Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  simp

private lemma v3_gridVal (i : Fin 100) : v3 (gridVal i) = i.val % 10 := by
  change (2 ^ (i.val / 10) * 3 ^ (i.val % 10)).factorization 3 = i.val % 10
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
    Nat.Prime.factorization_self Nat.prime_three]
  simp

private def gridEmb : Fin 100 ↪ ℕ+ :=
  ⟨gridVal, by
    intro i j hij
    have h2 : i.val / 10 = j.val / 10 := by
      rw [← v2_gridVal i, ← v2_gridVal j, hij]
    have h3 : i.val % 10 = j.val % 10 := by
      rw [← v3_gridVal i, ← v3_gridVal j, hij]
    exact Fin.ext (by omega)⟩

private lemma card_grid_P2 :
    (Finset.univ.filter fun i : Fin 100 => 1 ≤ i.val / 10).card = 90 := by decide

private lemma card_grid_P3 :
    (Finset.univ.filter fun i : Fin 100 => 1 ≤ i.val % 10).card = 90 := by decide

private lemma card_goodPairs_gridEmb : Fintype.card (goodPairs gridEmb) = 180 := by
  rw [card_goodPairs_eq]
  have hP2 : (Finset.univ.filter fun i : Fin 100 => ∃ j : Fin 100, gridEmb i = 2 * gridEmb j) =
      Finset.univ.filter fun i : Fin 100 => 1 ≤ i.val / 10 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, hj⟩
      have h := congr_arg v2 hj
      rw [v2_gridVal, v2_two_mul, v2_gridVal] at h
      omega
    · intro hi
      refine ⟨⟨i.val - 10, by omega⟩, ?_⟩
      apply Subtype.ext
      change 2 ^ (i.val / 10) * 3 ^ (i.val % 10) =
        2 * (2 ^ ((i.val - 10) / 10) * 3 ^ ((i.val - 10) % 10))
      have hd : i.val / 10 = (i.val - 10) / 10 + 1 := by omega
      have hm : i.val % 10 = (i.val - 10) % 10 := by omega
      rw [hd, hm, pow_succ]
      ring
  have hP3 : (Finset.univ.filter fun i : Fin 100 => ∃ j : Fin 100, gridEmb i = 3 * gridEmb j) =
      Finset.univ.filter fun i : Fin 100 => 1 ≤ i.val % 10 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, hj⟩
      have h := congr_arg v3 hj
      rw [v3_gridVal, v3_three_mul, v3_gridVal] at h
      omega
    · intro hi
      refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      apply Subtype.ext
      change 2 ^ (i.val / 10) * 3 ^ (i.val % 10) =
        3 * (2 ^ ((i.val - 1) / 10) * 3 ^ ((i.val - 1) % 10))
      have hd : i.val / 10 = (i.val - 1) / 10 := by omega
      have hm : i.val % 10 = (i.val - 1) % 10 + 1 := by omega
      rw [hd, hm, pow_succ]
      ring
  rw [hP2, hP3, card_grid_P2, card_grid_P3]

theorem izho_2014_p3 :
    IsGreatest (Set.range fun x => Fintype.card (goodPairs x)) ((180) : ℕ ) := by
  refine ⟨⟨gridEmb, card_goodPairs_gridEmb⟩, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact card_goodPairs_le s
