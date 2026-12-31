import Mathlib

private lemma prefix_equal_sum {m n : ℕ} (hm : 0 < m) (a : Fin m → ℤ) (b : Fin n → ℤ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j ∧ b j ≤ m)
    (hle : (∑ i : Fin m, a i) ≤ (∑ j : Fin n, b j)) :
    ∃ (is : Finset (Fin m)) (js : Finset (Fin n)),
      is.Nonempty ∧ js.Nonempty ∧ (∑ i ∈ is, a i) = (∑ j ∈ js, b j) := by
  let A : ℕ → ℤ := fun k => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), a i
  let B : ℕ → ℤ := fun l => ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < l), b j
  have hA0 : A 0 = 0 := by
    dsimp only [A]
    simp
  have hB0 : B 0 = 0 := by
    dsimp only [B]
    simp
  have hAm : A m = ∑ i : Fin m, a i := by
    dsimp only [A]
    congr 1
    ext i
    simp
  have hBn : B n = ∑ j : Fin n, b j := by
    dsimp only [B]
    congr 1
    ext j
    simp
  have hA_diff : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ →
      A k₂ - A k₁ = ∑ i ∈ Finset.univ.filter (fun i : Fin m => k₁ ≤ i.val ∧ i.val < k₂), a i := by
    intro k₁ k₂ hk
    have hunion : Finset.univ.filter (fun i : Fin m => i.val < k₂) =
        Finset.univ.filter (fun i : Fin m => i.val < k₁) ∪
        Finset.univ.filter (fun i : Fin m => k₁ ≤ i.val ∧ i.val < k₂) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => i.val < k₁))
        (Finset.univ.filter (fun i : Fin m => k₁ ≤ i.val ∧ i.val < k₂)) := by
      refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hsum : A k₂ = A k₁ +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => k₁ ≤ i.val ∧ i.val < k₂), a i := by
      dsimp only [A]
      rw [hunion, Finset.sum_union hdisj]
    linarith
  have hB_diff : ∀ l₁ l₂ : ℕ, l₁ ≤ l₂ →
      B l₂ - B l₁ = ∑ j ∈ Finset.univ.filter (fun j : Fin n => l₁ ≤ j.val ∧ j.val < l₂), b j := by
    intro l₁ l₂ hl
    have hunion : Finset.univ.filter (fun j : Fin n => j.val < l₂) =
        Finset.univ.filter (fun j : Fin n => j.val < l₁) ∪
        Finset.univ.filter (fun j : Fin n => l₁ ≤ j.val ∧ j.val < l₂) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => j.val < l₁))
        (Finset.univ.filter (fun j : Fin n => l₁ ≤ j.val ∧ j.val < l₂)) := by
      refine Finset.disjoint_left.mpr fun j h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hsum : B l₂ = B l₁ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => l₁ ≤ j.val ∧ j.val < l₂), b j := by
      dsimp only [B]
      rw [hunion, Finset.sum_union hdisj]
    linarith
  have hA_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → A k₁ ≤ A k₂ := by
    intro k₁ k₂ hk
    have hd := hA_diff k₁ k₂ hk
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => k₁ ≤ i.val ∧ i.val < k₂), a i :=
      Finset.sum_nonneg fun i _ => le_of_lt (ha i)
    linarith
  have hB_mono : ∀ l₁ l₂ : ℕ, l₁ ≤ l₂ → B l₁ ≤ B l₂ := by
    intro l₁ l₂ hl
    have hd := hB_diff l₁ l₂ hl
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => l₁ ≤ j.val ∧ j.val < l₂), b j :=
      Finset.sum_nonneg fun j _ => le_of_lt (hb j).1
    linarith
  have hA_strict : ∀ k₁ k₂ : ℕ, k₁ < k₂ → k₂ ≤ m → A k₁ < A k₂ := by
    intro k₁ k₂ hk hkm
    have hd := hA_diff k₁ k₂ (le_of_lt hk)
    have hmem : (⟨k₁, by omega⟩ : Fin m) ∈
        Finset.univ.filter (fun i : Fin m => k₁ ≤ i.val ∧ i.val < k₂) := by
      simp [hk]
    have hpos : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin m => k₁ ≤ i.val ∧ i.val < k₂), a i :=
      Finset.sum_pos (fun i _ => ha i) ⟨⟨k₁, by omega⟩, hmem⟩
    linarith
  have hB_step : ∀ (l : ℕ) (hl : l < n), B (l + 1) = B l + b ⟨l, hl⟩ := by
    intro l hl
    have hd := hB_diff l (l + 1) (Nat.le_succ l)
    have hfilt : Finset.univ.filter (fun j : Fin n => l ≤ j.val ∧ j.val < l + 1) = {⟨l, hl⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton] at hd
    linarith
  let S : Fin (m + 1) → Finset ℕ := fun k => (Finset.range (n + 1)).filter (fun l => B l ≤ A k.val)
  have hS_ne : ∀ k : Fin (m + 1), (S k).Nonempty := by
    intro k
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩⟩
    rw [hB0, ← hA0]
    exact hA_mono 0 k.val (Nat.zero_le _)
  let l : Fin (m + 1) → ℕ := fun k => (S k).max' (hS_ne k)
  have hl_mem : ∀ k : Fin (m + 1), l k ∈ S k := fun k => Finset.max'_mem (S k) (hS_ne k)
  have hl_le_n : ∀ k : Fin (m + 1), l k ≤ n := fun k =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hl_mem k)).1)
  have hBl_le : ∀ k : Fin (m + 1), B (l k) ≤ A k.val := fun k =>
    (Finset.mem_filter.mp (hl_mem k)).2
  have hdiff_lt : ∀ k : Fin (m + 1), A k.val - B (l k) < m := by
    intro k
    by_cases hln : l k = n
    · have hAk_le : A k.val ≤ A m := hA_mono k.val m (Nat.lt_succ_iff.mp k.isLt)
      have hAm_le : A m ≤ B n := by rw [hAm, hBn]; exact hle
      have hBl_eq : B (l k) = B n := by rw [hln]
      have hm_int : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      linarith
    · have hlt : l k < n := lt_of_le_of_ne (hl_le_n k) hln
      have hnot : l k + 1 ∉ S k := by
        intro hmem
        have hle' := Finset.le_max' (S k) (l k + 1) hmem
        change l k + 1 ≤ l k at hle'
        omega
      have hgt : A k.val < B (l k + 1) := by
        by_contra hcon
        push_neg at hcon
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcon⟩)
      rw [hB_step (l k) hlt] at hgt
      have hble := (hb ⟨l k, hlt⟩).2
      linarith
  let g : Fin (m + 1) → Fin m := fun k =>
    ⟨(A k.val - B (l k)).toNat, by
      have h0 : 0 ≤ A k.val - B (l k) := by linarith [hBl_le k]
      have hlt := hdiff_lt k
      omega⟩
  obtain ⟨k₁, k₂, hne, hgeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt g (by simp only [Fintype.card_fin]; omega)
  have hdiff_eq : A k₁.val - B (l k₁) = A k₂.val - B (l k₂) := by
    have hv : (g k₁).val = (g k₂).val := congrArg Fin.val hgeq
    dsimp only [g] at hv
    have h1 : 0 ≤ A k₁.val - B (l k₁) := by linarith [hBl_le k₁]
    have h2 : 0 ≤ A k₂.val - B (l k₂) := by linarith [hBl_le k₂]
    omega
  have hwlog : ∀ u v : Fin (m + 1), u.val < v.val → A u.val - B (l u) = A v.val - B (l v) →
      ∃ (is : Finset (Fin m)) (js : Finset (Fin n)),
        is.Nonempty ∧ js.Nonempty ∧ (∑ i ∈ is, a i) = (∑ j ∈ js, b j) := by
    intro u v huv heq
    have hA_lt : A u.val < A v.val := hA_strict u.val v.val huv (Nat.lt_succ_iff.mp v.isLt)
    have hB_lt : B (l u) < B (l v) := by linarith
    have hl_lt : l u < l v := by
      by_contra hcon
      push_neg at hcon
      linarith [hB_mono (l v) (l u) hcon]
    let is : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => u.val ≤ i.val ∧ i.val < v.val)
    let js : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => l u ≤ j.val ∧ j.val < l v)
    have his : is.Nonempty := ⟨⟨u.val, by omega⟩, by simp [is, huv]⟩
    have hjs : js.Nonempty := ⟨⟨l u, lt_of_lt_of_le hl_lt (hl_le_n v)⟩, by simp [js, hl_lt]⟩
    refine ⟨is, js, his, hjs, ?_⟩
    rw [← hA_diff u.val v.val (le_of_lt huv), ← hB_diff (l u) (l v) (le_of_lt hl_lt)]
    linarith
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hwlog k₁ k₂ hlt hdiff_eq
  · exact hwlog k₂ k₁ hgt hdiff_eq.symm

theorem putnam_1993_a4 (x : Fin 19 → ℤ)
  (y : Fin 93 → ℤ)
  (hx : ∀ i, 0 < x i ∧ x i ≤ 93)
  (hy : ∀ j, 0 < y j ∧ y j ≤ 19) :
  ∃ (is : Finset (Fin 19)) (js : Finset (Fin 93)),
    is ≠ ∅ ∧ (∑ i : is, x i) = (∑ j : js, y j) := by
  rcases le_total (∑ i : Fin 19, x i) (∑ j : Fin 93, y j) with hle | hle
  · obtain ⟨is, js, his, _, hsum⟩ :=
      prefix_equal_sum (by norm_num : 0 < 19) x y (fun i => (hx i).1) hy hle
    refine ⟨is, js, his.ne_empty, ?_⟩
    rw [Finset.sum_coe_sort is x, Finset.sum_coe_sort js y]
    exact hsum
  · obtain ⟨js, is, _, his, hsum⟩ :=
      prefix_equal_sum (by norm_num : 0 < 93) y x (fun j => (hy j).1) hx hle
    refine ⟨is, js, his.ne_empty, ?_⟩
    rw [Finset.sum_coe_sort is x, Finset.sum_coe_sort js y]
    exact hsum.symm
