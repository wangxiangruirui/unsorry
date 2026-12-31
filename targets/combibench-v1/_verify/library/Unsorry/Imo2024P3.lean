import Mathlib

open scoped Finset
def Condition (a : ℕ → ℕ) (N : ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∀ n, N < n → a n = #{i ∈ Finset.range n | a i = a (n - 1)}
def EventuallyPeriodic (b : ℕ → ℕ) : Prop := ∃ p M, 0 < p ∧ ∀ m, M ≤ m → b (m + p) = b m

private def cnt (a : ℕ → ℕ) (v n : ℕ) : ℕ :=
  #{i ∈ Finset.range n | a i = v}

private lemma cnt_succ (a : ℕ → ℕ) (v n : ℕ) :
    cnt a v (n + 1) = cnt a v n + if a n = v then 1 else 0 := by
  simp only [cnt, Finset.range_add_one, Finset.filter_insert]
  by_cases h : a n = v
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem]
    simp
  · rw [if_neg h, if_neg h, add_zero]

private lemma cnt_mono (a : ℕ → ℕ) (v : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    cnt a v n₁ ≤ cnt a v n₂ :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private lemma cnt_le (a : ℕ → ℕ) (v n : ℕ) : cnt a v n ≤ n := by
  calc cnt a v n ≤ (Finset.range n).card := Finset.card_filter_le _ _
    _ = n := Finset.card_range n

private lemma cnt_big_le {a : ℕ → ℕ} {N M : ℕ} (h : Condition a N)
    (hM : ∀ i ≤ N, a i ≤ M) :
    ∀ L v, M < v → cnt a v L ≤ M := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro v hv
    by_contra hgt
    have hge : M + 1 ≤ cnt a v L := by omega
    let occ : Finset ℕ := (Finset.range L).filter fun i => a i = v
    have hocc_gt_N : ∀ i ∈ occ, N < i := by
      intro i hi
      have hai : a i = v := (Finset.mem_filter.mp hi).2
      by_contra hle
      have := hM i (by omega)
      omega
    have hprev_eq : ∀ i ∈ occ, cnt a (a (i - 1)) i = v := by
      intro i hi
      have hiN := hocc_gt_N i hi
      have hai : a i = v := (Finset.mem_filter.mp hi).2
      have hcond := h.2 i hiN
      rw [hai] at hcond
      exact hcond.symm
    have hprev_inj : Set.InjOn (fun i => a (i - 1)) (occ : Set ℕ) := by
      intro i₁ hi₁ i₂ hi₂ heq
      by_contra hne
      wlog hlt : i₁ < i₂ generalizing i₁ i₂
      · exact this hi₂ hi₁ heq.symm (Ne.symm hne) (by omega)
      have hi₁' : i₁ ∈ occ := Finset.mem_coe.mp hi₁
      have hi₂' : i₂ ∈ occ := Finset.mem_coe.mp hi₂
      have h1 := hprev_eq i₁ hi₁'
      have h2 := hprev_eq i₂ hi₂'
      have hi₂N := hocc_gt_N i₂ hi₂'
      have hsub : (Finset.range i₁).filter (fun j => a j = a (i₂ - 1)) ⊂
          (Finset.range i₂).filter (fun j => a j = a (i₂ - 1)) := by
        rw [Finset.ssubset_iff_of_subset
          (Finset.filter_subset_filter _ (Finset.range_mono (le_of_lt hlt)))]
        refine ⟨i₂ - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
        intro hmem
        have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
        omega
      have hlt_card := Finset.card_lt_card hsub
      dsimp only at heq
      rw [heq] at h1
      change cnt a (a (i₂ - 1)) i₁ < cnt a (a (i₂ - 1)) i₂ at hlt_card
      omega
    let prevVals : Finset ℕ := occ.image fun i => a (i - 1)
    have hpv_card : M + 1 ≤ prevVals.card := by
      rw [Finset.card_image_of_injOn hprev_inj]
      exact hge
    have hex_big : ∃ x ∈ prevVals, M < x := by
      by_contra hall
      push_neg at hall
      have hsub : prevVals ⊆ Finset.Icc 1 M := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Finset.mem_Icc.mpr ⟨h.1 (i - 1), hall _ hx⟩
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      omega
    obtain ⟨x, hx_mem, hx_big⟩ := hex_big
    rcases Finset.mem_image.mp hx_mem with ⟨i, hi_occ, rfl⟩
    have hi_lt : i < L := Finset.mem_range.mp (Finset.mem_filter.mp hi_occ).1
    have hcnt_le : cnt a (a (i - 1)) i ≤ M := ih i hi_lt (a (i - 1)) hx_big
    have hcnt_eq := hprev_eq i hi_occ
    omega

private def ordStat (k : ℕ) (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  let S := (Finset.range ((Finset.Icc 1 k).sup f + 1)).filter fun v =>
    r ≤ #{y ∈ Finset.Icc 1 k | v ≤ f y}
  if h : S.Nonempty then S.max' h else 0

private lemma le_ordStat_iff {k r v : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) (f : ℕ → ℕ) :
    v ≤ ordStat k f r ↔ r ≤ #{y ∈ Finset.Icc 1 k | v ≤ f y} := by
  let S := (Finset.range ((Finset.Icc 1 k).sup f + 1)).filter fun w =>
    r ≤ #{y ∈ Finset.Icc 1 k | w ≤ f y}
  have h0S : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
    have hall : (Finset.Icc 1 k).filter (fun y => 0 ≤ f y) = Finset.Icc 1 k := by
      ext y; simp
    rw [hall, Nat.card_Icc]
    omega
  have hSne : S.Nonempty := ⟨0, h0S⟩
  have hord : ordStat k f r = S.max' hSne := by
    dsimp only [ordStat]
    exact dif_pos hSne
  rw [hord]
  constructor
  · intro hv
    have hmax := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    refine le_trans hmax (Finset.card_le_card ?_)
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyI, hfy⟩
    exact Finset.mem_filter.mpr ⟨hyI, le_trans hv hfy⟩
  · intro hcard
    have hne : ((Finset.Icc 1 k).filter fun y => v ≤ f y).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨y₀, hy₀⟩
    rcases Finset.mem_filter.mp hy₀ with ⟨hy₀I, hvy₀⟩
    have hv_le_sup : v ≤ (Finset.Icc 1 k).sup f := le_trans hvy₀ (Finset.le_sup (f := f) hy₀I)
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcard⟩
    exact Finset.le_max' S v hvS

private lemma ordStat_anti {k r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ k) (f : ℕ → ℕ) :
    ordStat k f r₂ ≤ ordStat k f r₁ := by
  rw [le_ordStat_iff h1 (le_trans h12 h2)]
  exact le_trans h12 ((le_ordStat_iff (le_trans h1 h12) h2 f).mp (le_refl _))

private lemma ordStat_mono_fun {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {f g : ℕ → ℕ}
    (hfg : ∀ y ∈ Finset.Icc 1 k, f y ≤ g y) :
    ordStat k f r ≤ ordStat k g r := by
  rw [le_ordStat_iff hr1 hrk]
  have h1 := (le_ordStat_iff hr1 hrk f).mp (le_refl _)
  refine le_trans h1 (Finset.card_le_card ?_)
  intro y hy
  rcases Finset.mem_filter.mp hy with ⟨hyI, hfy⟩
  exact Finset.mem_filter.mpr ⟨hyI, le_trans hfy (hfg y hyI)⟩

private lemma ordStat_le_of_step {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) {f g : ℕ → ℕ}
    (hfg : ∀ y ∈ Finset.Icc 1 k, g y ≤ f y + 1) :
    ordStat k g r ≤ ordStat k f r + 1 := by
  by_contra hgt
  have hge : ordStat k f r + 2 ≤ ordStat k g r := by omega
  have hcard := (le_ordStat_iff hr1 hrk g).mp hge
  have hcard_f : r ≤ #{y ∈ Finset.Icc 1 k | ordStat k f r + 1 ≤ f y} := by
    refine le_trans hcard (Finset.card_le_card ?_)
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyI, hgy⟩
    have := hfg y hyI
    exact Finset.mem_filter.mpr ⟨hyI, by omega⟩
  have hle := (le_ordStat_iff hr1 hrk f).mpr hcard_f
  omega

private lemma ordStat_one_ge {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℕ) {y : ℕ} (hy : y ∈ Finset.Icc 1 k) :
    f y ≤ ordStat k f 1 := by
  rw [le_ordStat_iff (le_refl 1) hk]
  exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, le_refl _⟩⟩

private lemma ordStat_k_le {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℕ) {y : ℕ} (hy : y ∈ Finset.Icc 1 k) :
    ordStat k f k ≤ f y := by
  have hcard := (le_ordStat_iff hk (le_refl k) f).mp (le_refl _)
  have heq : (Finset.Icc 1 k).filter (fun z => ordStat k f k ≤ f z) = Finset.Icc 1 k := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [Nat.card_Icc]
    omega
  have hy' : y ∈ (Finset.Icc 1 k).filter (fun z => ordStat k f k ≤ f z) := by rw [heq]; exact hy
  exact (Finset.mem_filter.mp hy').2

private lemma ordStat_step_point {k x r : ℕ} (hx : x ∈ Finset.Icc 1 k) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {f g : ℕ → ℕ} (hfg : ∀ y ∈ Finset.Icc 1 k, g y = f y + if x = y then 1 else 0) :
    ordStat k g r = ordStat k f r +
      if #{y ∈ Finset.Icc 1 k | g x ≤ g y} = r then 1 else 0 := by
  let u := f x
  have hgx : g x = u + 1 := by
    have := hfg x hx
    simp only [↓reduceIte] at this
    exact this
  let r₀ := #{y ∈ Finset.Icc 1 k | g x ≤ g y}
  have hcard_ne : ∀ v, v ≠ u + 1 →
      #{y ∈ Finset.Icc 1 k | v ≤ g y} = #{y ∈ Finset.Icc 1 k | v ≤ f y} := by
    intro v hv
    congr 1
    ext y
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hyI, hle⟩
    · have := hfg y hyI
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte] at this; exact ⟨hyI, by omega⟩
      · simp only [hxy, ↓reduceIte, add_zero] at this; exact ⟨hyI, by omega⟩
    · have := hfg y hyI
      by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte] at this; exact ⟨hyI, by omega⟩
      · simp only [hxy, ↓reduceIte, add_zero] at this; exact ⟨hyI, by omega⟩
  have hcard_u1 : #{y ∈ Finset.Icc 1 k | u + 1 ≤ f y} + 1 = r₀ := by
    have hfilt : (Finset.Icc 1 k).filter (fun y => g x ≤ g y) =
        insert x ((Finset.Icc 1 k).filter fun y => u + 1 ≤ f y) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hyI, hle⟩
        by_cases hxy : y = x
        · exact Or.inl hxy
        · right
          have := hfg y hyI
          simp only [Ne.symm hxy, ↓reduceIte, add_zero] at this
          exact ⟨hyI, by omega⟩
      · rintro (rfl | ⟨hyI, hle⟩)
        · exact ⟨hx, le_refl _⟩
        · have := hfg y hyI
          by_cases hxy : x = y
          · subst hxy; exact ⟨hx, le_refl _⟩
          · simp only [hxy, ↓reduceIte, add_zero] at this
            exact ⟨hyI, by omega⟩
    have hnot : x ∉ (Finset.Icc 1 k).filter fun y => u + 1 ≤ f y := by
      simp only [Finset.mem_filter]; omega
    dsimp only [r₀]
    rw [hfilt, Finset.card_insert_of_notMem hnot]
  by_cases hrr0 : r₀ = r
  · rw [if_pos hrr0]
    have hg_eq : ordStat k g r = u + 1 := by
      apply le_antisymm
      · by_contra hgt
        have hge : u + 2 ≤ ordStat k g r := by omega
        have h1 := (le_ordStat_iff hr1 hrk g).mp hge
        rw [hcard_ne (u + 2) (by omega)] at h1
        have h2 : #{y ∈ Finset.Icc 1 k | u + 2 ≤ f y} ≤ #{y ∈ Finset.Icc 1 k | u + 1 ≤ f y} :=
          Finset.card_le_card fun y hy => by
            rcases Finset.mem_filter.mp hy with ⟨hyI, hfy⟩
            exact Finset.mem_filter.mpr ⟨hyI, by omega⟩
        omega
      · rw [le_ordStat_iff hr1 hrk]
        rw [← hgx]
        omega
    have hf_eq : ordStat k f r = u := by
      apply le_antisymm
      · by_contra hgt
        have hge : u + 1 ≤ ordStat k f r := by omega
        have h1 := (le_ordStat_iff hr1 hrk f).mp hge
        omega
      · rw [le_ordStat_iff hr1 hrk]
        have hsub : insert x ((Finset.Icc 1 k).filter fun y => u + 1 ≤ f y) ⊆
            (Finset.Icc 1 k).filter fun y => u ≤ f y := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact Finset.mem_filter.mpr ⟨hx, le_refl _⟩
          · rcases Finset.mem_filter.mp hy' with ⟨hyI, hfy⟩
            exact Finset.mem_filter.mpr ⟨hyI, by omega⟩
        have hnot : x ∉ (Finset.Icc 1 k).filter fun y => u + 1 ≤ f y := by
          simp only [Finset.mem_filter]; omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hle
        omega
    omega
  · rw [if_neg hrr0, add_zero]
    apply le_antisymm
    · rw [le_ordStat_iff hr1 hrk]
      have h1 := (le_ordStat_iff hr1 hrk g).mp (le_refl _)
      by_cases hv : ordStat k g r = u + 1
      · rw [hv, ← hgx] at h1
        rw [hv]
        omega
      · rwa [hcard_ne _ hv] at h1
    · exact ordStat_mono_fun hr1 hrk fun y hy => by rw [hfg y hy]; omega

private lemma periodic_of_alternating {a : ℕ → ℕ} {N M N₁ b : ℕ}
    (hb : b ≤ 1) (h : Condition a N) (hN₁ : N < N₁)
    (I : Finset ℕ) (hI_sub : I ⊆ Finset.Icc 1 M) (hI_ne : I.Nonempty)
    (hI_inf : ∀ y ∈ I, ∀ K, ∃ t, K ≤ t ∧ a (2 * t + b) = y)
    (hsmall_even : ∀ t, N₁ ≤ 2 * t + b → a (2 * t + b) ∈ I)
    (hbig_odd : ∀ t, N₁ ≤ 2 * t + b → M < a (2 * t + b + 1)) :
    EventuallyPeriodic (fun i => a (2 * i + b)) := by
  classical
  let k : ℕ := I.card
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr hI_ne
  have hI_cnt_unb : ∀ y ∈ I, ∀ B, ∃ T, ∀ n, T ≤ n → B < cnt a y n := by
    intro y hy B
    suffices hs : ∀ m, ∃ T, m ≤ cnt a y T by
      obtain ⟨T, hT⟩ := hs (B + 1)
      exact ⟨T, fun n hn => by have := cnt_mono a y hn; omega⟩
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨t, ht, hat⟩ := hI_inf y hy T
      refine ⟨2 * t + b + 1, ?_⟩
      rw [cnt_succ, if_pos hat]
      have := cnt_mono a y (by omega : T ≤ 2 * t + b)
      omega
  let V₀ : ℕ := max (max M (N₁ + 2)) ((Finset.range (N₁ + 2)).sup a)
  have hex_K₂ : ∃ K₂, N₁ + 2 ≤ 2 * K₂ + b ∧ ∀ y ∈ I, V₀ < cnt a y (2 * K₂ + b) := by
    have hchoose : ∀ y : ℕ, ∃ T, y ∈ I → ∀ n, T ≤ n → V₀ < cnt a y n := fun y =>
      if hy : y ∈ I then
        let ⟨T, hT⟩ := hI_cnt_unb y hy V₀
        ⟨T, fun _ => hT⟩
      else ⟨0, fun h => absurd h hy⟩
    let Tmax := max (N₁ + 2) (I.sup fun y => (hchoose y).choose)
    refine ⟨Tmax, by omega, fun y hy => ?_⟩
    have hle : (hchoose y).choose ≤ Tmax :=
      le_trans (Finset.le_sup (f := fun y => (hchoose y).choose) hy) (le_max_right _ _)
    exact (hchoose y).choose_spec hy (2 * Tmax + b) (by omega)
  obtain ⟨K₂, hK₂_ge, hK₂_cnt⟩ := hex_K₂
  let D : ℕ → ℕ → ℕ := fun t y => cnt a y (2 * t + b + 1)
  have hD_gt_V0 : ∀ t, K₂ ≤ t → ∀ y ∈ I, V₀ < D t y := by
    intro t ht y hy
    have h1 := hK₂_cnt y hy
    have h2 := cnt_mono a y (by omega : 2 * K₂ + b ≤ 2 * t + b + 1)
    dsimp only [D]
    omega
  have ha_odd_eq : ∀ t, K₂ ≤ t → a (2 * t + b + 1) = D t (a (2 * t + b)) := by
    intro t ht
    have hcond := h.2 (2 * t + b + 1) (by omega)
    simpa [D, cnt] using hcond
  have ha_odd_gt_V0 : ∀ t, K₂ ≤ t → V₀ < a (2 * t + b + 1) := by
    intro t ht
    rw [ha_odd_eq t ht]
    exact hD_gt_V0 t ht _ (hsmall_even t (by omega))
  have hD_step : ∀ t, K₂ ≤ t → ∀ y ∈ I,
      D (t + 1) y = D t y + if a (2 * (t + 1) + b) = y then 1 else 0 := by
    intro t ht y hyI
    have heq1 : 2 * (t + 1) + b + 1 = (2 * t + b + 1) + 1 + 1 := by omega
    have heq2 : 2 * (t + 1) + b = (2 * t + b + 1) + 1 := by omega
    dsimp only [D]
    rw [heq1, cnt_succ, cnt_succ]
    have hyM : y ≤ M := (Finset.mem_Icc.mp (hI_sub hyI)).2
    have hbig := hbig_odd t (by omega)
    have hne : a (2 * t + b + 1) ≠ y := by omega
    rw [if_neg hne, add_zero, heq2]
  have hcnt_big_eq : ∀ t, K₂ ≤ t → ∀ v, V₀ < v →
      cnt a v (2 * t + b + 2) = #{y ∈ I | v ≤ D t y} := by
    intro t ht v hv
    dsimp only [cnt]
    refine Finset.card_bij (fun i _ => a (i - 1)) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi_rng, hai⟩
      have hi_lt : i < 2 * t + b + 2 := Finset.mem_range.mp hi_rng
      have hi_ge : N₁ + 2 ≤ i := by
        by_contra hlt
        have hle := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega : i < N₁ + 2))
        omega
      have hi_par : (i - b) % 2 = 1 := by
        by_contra hne
        have h0 : (i - b) % 2 = 0 := by omega
        let s := (i - b) / 2
        have his : i = 2 * s + b := by dsimp only [s]; omega
        have hmem := hsmall_even s (by omega)
        have hleM := (Finset.mem_Icc.mp (hI_sub hmem)).2
        rw [← his, hai] at hleM
        omega
      let s := (i - b) / 2
      have his1 : i - 1 = 2 * s + b := by dsimp only [s]; omega
      have hyI : a (i - 1) ∈ I := by rw [his1]; exact hsmall_even s (by omega)
      have hcnt_i : cnt a (a (i - 1)) i = v := by
        have hcond := h.2 i (by omega)
        rw [hai] at hcond
        exact hcond.symm
      have hle_D : v ≤ D t (a (i - 1)) := by
        rw [← hcnt_i]
        exact cnt_mono a _ (by omega)
      exact Finset.mem_filter.mpr ⟨hyI, hle_D⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      dsimp only at heq
      by_contra hne
      wlog hlt : i₁ < i₂ generalizing i₁ i₂
      · exact this i₂ hi₂ i₁ hi₁ heq.symm (Ne.symm hne) (by omega)
      rcases Finset.mem_filter.mp hi₁ with ⟨_, hai₁⟩
      rcases Finset.mem_filter.mp hi₂ with ⟨_, hai₂⟩
      have hi₁_ge : N₁ + 2 ≤ i₁ := by
        by_contra hlt'
        have := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega : i₁ < N₁ + 2))
        omega
      have hi₂_ge : N₁ + 2 ≤ i₂ := by
        by_contra hlt'
        have := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega : i₂ < N₁ + 2))
        omega
      have h1 : cnt a (a (i₁ - 1)) i₁ = v := by
        have := h.2 i₁ (by omega); rw [hai₁] at this; exact this.symm
      have h2 : cnt a (a (i₂ - 1)) i₂ = v := by
        have := h.2 i₂ (by omega); rw [hai₂] at this; exact this.symm
      have hsub : (Finset.range i₁).filter (fun j => a j = a (i₂ - 1)) ⊂
          (Finset.range i₂).filter (fun j => a j = a (i₂ - 1)) := by
        rw [Finset.ssubset_iff_of_subset
          (Finset.filter_subset_filter _ (Finset.range_mono (le_of_lt hlt)))]
        refine ⟨i₂ - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
        intro hmem
        have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
        omega
      have hlt_card := Finset.card_lt_card hsub
      rw [heq] at h1
      change cnt a (a (i₂ - 1)) i₁ < cnt a (a (i₂ - 1)) i₂ at hlt_card
      omega
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyI, hvy⟩
      let hit : Finset ℕ := (Finset.range (2 * t + b + 2)).filter fun r => v ≤ cnt a y r
      have hhit_ne : hit.Nonempty :=
        ⟨2 * t + b + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hvy⟩⟩
      let r := hit.min' hhit_ne
      have hr_mem : r ∈ hit := Finset.min'_mem hit hhit_ne
      have hr_lt : r < 2 * t + b + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
      have hr_ge_v : v ≤ cnt a y r := (Finset.mem_filter.mp hr_mem).2
      have hr_gt_N1 : N₁ + 1 < r := by
        by_contra hle
        have := cnt_le a y r
        omega
      have hr_prev : cnt a y (r - 1) < v := by
        by_contra hge
        have hmem : r - 1 ∈ hit := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        have := Finset.min'_le hit (r - 1) hmem
        omega
      have hstep := cnt_succ a y (r - 1)
      have hreq : r - 1 + 1 = r := by omega
      rw [hreq] at hstep
      have hprev_y : a (r - 1) = y := by
        by_contra hne
        rw [if_neg hne, add_zero] at hstep
        omega
      have hcnt_r : cnt a y r = v := by
        rw [if_pos hprev_y] at hstep
        omega
      have har : a r = v := by
        have hcond := h.2 r (by omega)
        rw [hprev_y] at hcond
        exact hcond.trans hcnt_r
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, har⟩, hprev_y⟩
  have hnext_rank : ∀ t, K₂ ≤ t →
      a (2 * (t + 1) + b) = #{y ∈ I | D t (a (2 * t + b)) ≤ D t y} := by
    intro t ht
    have hgt : N < 2 * (t + 1) + b := by omega
    have hcond := h.2 (2 * (t + 1) + b) hgt
    have heq1 : 2 * (t + 1) + b - 1 = 2 * t + b + 1 := by omega
    have heq2 : 2 * (t + 1) + b = 2 * t + b + 2 := by omega
    rw [heq1, heq2] at hcond
    rw [heq2, hcond]
    change cnt a (a (2 * t + b + 1)) (2 * t + b + 2) = _
    rw [hcnt_big_eq t ht _ (ha_odd_gt_V0 t ht), ha_odd_eq t ht]
  have hI_eq_Icc : I = Finset.Icc 1 k := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨t, ht, hat⟩ := hI_inf y hy (K₂ + 1)
      have hprev : K₂ ≤ t - 1 := by omega
      have hteq : 2 * (t - 1 + 1) + b = 2 * t + b := by omega
      have hrk := hnext_rank (t - 1) hprev
      rw [hteq, hat] at hrk
      have h1 : 1 ≤ y := by
        rw [hrk]
        exact Finset.card_pos.mpr ⟨a (2 * (t - 1) + b),
          Finset.mem_filter.mpr ⟨hsmall_even (t - 1) (by omega), le_refl _⟩⟩
      have h2 : y ≤ k := by
        rw [hrk]
        exact Finset.card_filter_le _ _
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    · rw [Nat.card_Icc]
      omega
  have hnext_Icc : ∀ t, K₂ ≤ t →
      a (2 * (t + 1) + b) = #{y ∈ Finset.Icc 1 k | D t (a (2 * t + b)) ≤ D t y} := by
    intro t ht
    rw [← hI_eq_Icc]
    exact hnext_rank t ht
  have hord_step : ∀ t, K₂ + 1 ≤ t → ∀ r ∈ Finset.Icc 1 k,
      ordStat k (D t) r = ordStat k (D (t - 1)) r +
        if a (2 * (t + 1) + b) = r then 1 else 0 := by
    intro t ht r hr
    have hr_icc := Finset.mem_Icc.mp hr
    have hstep_prev : ∀ y ∈ Finset.Icc 1 k,
        D t y = D (t - 1) y + if a (2 * t + b) = y then 1 else 0 := by
      intro y hy
      have h1 := hD_step (t - 1) (by omega) y (hI_eq_Icc ▸ hy)
      have ht1 : t - 1 + 1 = t := by omega
      rwa [ht1] at h1
    have hx_mem : a (2 * t + b) ∈ Finset.Icc 1 k := hI_eq_Icc ▸ hsmall_even t (by omega)
    have hord := ordStat_step_point hx_mem hr_icc.1 hr_icc.2 hstep_prev
    rw [hnext_Icc t (by omega)]
    exact hord
  have hoff_const : ∀ t, K₂ + 1 ≤ t → ∀ r ∈ Finset.Icc 1 k,
      (D t r : ℤ) - (ordStat k (D (t - 1)) r : ℤ) =
        (D (K₂ + 1) r : ℤ) - (ordStat k (D K₂) r : ℤ) := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction d with
    | zero => intro r _; simp
    | succ d ih =>
      intro r hr
      have hD1 := hD_step (K₂ + 1 + d) (by omega) r (hI_eq_Icc ▸ hr)
      have ho1 := hord_step (K₂ + 1 + d) (by omega) r hr
      have hih := ih r hr
      have hteq : K₂ + 1 + (d + 1) - 1 = K₂ + 1 + d := by omega
      have hteq2 : K₂ + 1 + (d + 1) = K₂ + 1 + d + 1 := by omega
      rw [hteq, hteq2, hD1, ho1]
      push_cast
      linarith
  let C : ℕ := (Finset.Icc 1 k).sup fun r => max (D (K₂ + 1) r) (ordStat k (D K₂) r)
  have hD_ord_bound : ∀ t, K₂ + 1 ≤ t → ∀ r ∈ Finset.Icc 1 k,
      (ordStat k (D t) r : ℤ) - (C : ℤ) - 1 ≤ (D t r : ℤ) ∧
      (D t r : ℤ) ≤ (ordStat k (D t) r : ℤ) + (C : ℤ) := by
    intro t ht r hr
    have hr_icc := Finset.mem_Icc.mp hr
    have hoff := hoff_const t ht r hr
    have hCr : max (D (K₂ + 1) r) (ordStat k (D K₂) r) ≤ C :=
      Finset.le_sup (f := fun r => max (D (K₂ + 1) r) (ordStat k (D K₂) r)) hr
    have hD_C : D (K₂ + 1) r ≤ C := le_trans (le_max_left _ _) hCr
    have ho_C : ordStat k (D K₂) r ≤ C := le_trans (le_max_right _ _) hCr
    have ho_mono : ordStat k (D (t - 1)) r ≤ ordStat k (D t) r := by
      refine ordStat_mono_fun hr_icc.1 hr_icc.2 fun y hy => ?_
      have h1 := hD_step (t - 1) (by omega) y (hI_eq_Icc ▸ hy)
      have ht1 : t - 1 + 1 = t := by omega
      rw [ht1] at h1; omega
    have ho_step : ordStat k (D t) r ≤ ordStat k (D (t - 1)) r + 1 := by
      refine ordStat_le_of_step hr_icc.1 hr_icc.2 fun y hy => ?_
      have h1 := hD_step (t - 1) (by omega) y (hI_eq_Icc ▸ hy)
      have ht1 : t - 1 + 1 = t := by omega
      rw [ht1] at h1; split_ifs at h1 <;> omega
    constructor <;> omega
  have hgap_bound : ∀ m, 1 ≤ m → m < k → ∀ t, K₂ + 1 ≤ t →
      ordStat k (D t) m - ordStat k (D t) (m + 1) ≤
        max (2 * C + 2) (ordStat k (D (K₂ + 1)) m - ordStat k (D (K₂ + 1)) (m + 1)) := by
    intro m hm1 hmk t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction d with
    | zero => simp
    | succ d ih =>
      set s := K₂ + 1 + d
      have hs : K₂ + 1 ≤ s := by omega
      have hmono_m1 : ordStat k (D s) (m + 1) ≤ ordStat k (D (s + 1)) (m + 1) :=
        ordStat_mono_fun (by omega) (by omega) fun y hy => by
          rw [hD_step s (by omega) y (hI_eq_Icc ▸ hy)]; omega
      by_cases hsmall_gap : ordStat k (D s) m - ordStat k (D s) (m + 1) < 2 * C + 2
      · have hstep_m : ordStat k (D (s + 1)) m ≤ ordStat k (D s) m + 1 :=
          ordStat_le_of_step hm1 (by omega) fun y hy => by
            rw [hD_step s (by omega) y (hI_eq_Icc ▸ hy)]; split_ifs <;> omega
        have hstep_eq : K₂ + 1 + (d + 1) = s + 1 := by dsimp only [s]; omega
        rw [hstep_eq]
        omega
      · have hsep : ∀ r ∈ Finset.Icc 1 m, ∀ r' ∈ Finset.Icc (m + 1) k, D s r' < D s r := by
          intro r hr r' hr'
          have hr_icc := Finset.mem_Icc.mp hr
          have hr'_icc := Finset.mem_Icc.mp hr'
          have hlo := (hD_ord_bound s hs r (Finset.mem_Icc.mpr ⟨hr_icc.1, by omega⟩)).1
          have hhi := (hD_ord_bound s hs r' (Finset.mem_Icc.mpr ⟨by omega, hr'_icc.2⟩)).2
          have ha1 : ordStat k (D s) m ≤ ordStat k (D s) r :=
            ordStat_anti hr_icc.1 hr_icc.2 (by omega) (D s)
          have ha2 : ordStat k (D s) r' ≤ ordStat k (D s) (m + 1) :=
            ordStat_anti (by omega) hr'_icc.1 hr'_icc.2 (D s)
          omega
        have hgt_m : m < a (2 * s + b) := by
          by_contra hle_m
          have htrap : ∀ e, a (2 * (s + e) + b) ≤ m ∧
              ∀ r ∈ Finset.Icc 1 m, ∀ r' ∈ Finset.Icc (m + 1) k, D (s + e) r' < D (s + e) r := by
            intro e
            induction e with
            | zero => exact ⟨by simpa only [Nat.add_zero] using (by omega : a (2 * s + b) ≤ m), by simpa only [Nat.add_zero] using hsep⟩
            | succ e ihe =>
              rcases ihe with ⟨ha_le, hsep_e⟩
              have hnext_le : a (2 * (s + e + 1) + b) ≤ m := by
                rw [hnext_Icc (s + e) (by omega)]
                have hsub : (Finset.Icc 1 k).filter (fun y => D (s + e) (a (2 * (s + e) + b)) ≤ D (s + e) y) ⊆
                    Finset.Icc 1 m := by
                  intro y hy
                  rcases Finset.mem_filter.mp hy with ⟨hyI, hle⟩
                  have hy_icc := Finset.mem_Icc.mp hyI
                  by_contra hnot
                  simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
                  have hlt := hsep_e (a (2 * (s + e) + b))
                    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hI_eq_Icc ▸ hsmall_even (s + e) (by omega))).1, ha_le⟩)
                    y (Finset.mem_Icc.mpr ⟨by omega, hy_icc.2⟩)
                  omega
                calc #{y ∈ Finset.Icc 1 k | D (s + e) (a (2 * (s + e) + b)) ≤ D (s + e) y}
                    ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
                  _ = m := by rw [Nat.card_Icc]; omega
              refine ⟨hnext_le, fun r hr r' hr' => ?_⟩
              have hr_icc := Finset.mem_Icc.mp hr
              have hr'_icc := Finset.mem_Icc.mp hr'
              have h1 := hD_step (s + e) (by omega) r (hI_eq_Icc ▸ Finset.mem_Icc.mpr ⟨hr_icc.1, by omega⟩)
              have h2 := hD_step (s + e) (by omega) r' (hI_eq_Icc ▸ Finset.mem_Icc.mpr ⟨by omega, hr'_icc.2⟩)
              have hne : a (2 * (s + e + 1) + b) ≠ r' := by omega
              rw [if_neg hne, add_zero] at h2
              have hlt := hsep_e r hr r' hr'
              rw [← Nat.add_assoc]
              omega
          obtain ⟨t', ht', hat'⟩ := hI_inf k (hI_eq_Icc.symm ▸ Finset.mem_Icc.mpr ⟨hk_pos, le_refl k⟩) s
          have hle := (htrap (t' - s)).1
          have heq : s + (t' - s) = t' := by omega
          rw [heq, hat'] at hle
          omega
        have hnext_gt_m : m < a (2 * (s + 1) + b) := by
          rw [hnext_Icc s (by omega)]
          have hsub : insert (a (2 * s + b)) (Finset.Icc 1 m) ⊆
              (Finset.Icc 1 k).filter fun y => D s (a (2 * s + b)) ≤ D s y := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hyM
            · exact Finset.mem_filter.mpr ⟨hI_eq_Icc ▸ hsmall_even s (by omega), le_refl _⟩
            · have hy_icc := Finset.mem_Icc.mp hyM
              have hxs := Finset.mem_Icc.mp (hI_eq_Icc ▸ hsmall_even s (by omega))
              have hlt := hsep y hyM (a (2 * s + b)) (Finset.mem_Icc.mpr ⟨by omega, hxs.2⟩)
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy_icc.1, by omega⟩, le_of_lt hlt⟩
          have hnot : a (2 * s + b) ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot, Nat.card_Icc] at hle
          omega
        have hord_m_eq : ordStat k (D (s + 1)) m = ordStat k (D s) m := by
          have hx' : a (2 * (s + 1) + b) ∈ Finset.Icc 1 k :=
            hI_eq_Icc ▸ hsmall_even (s + 1) (by omega)
          have hx'_icc := Finset.mem_Icc.mp hx'
          have hx'_lt : D s (a (2 * (s + 1) + b)) + 1 ≤ ordStat k (D s) m := by
            rw [le_ordStat_iff hm1 (by omega)]
            have hsub : Finset.Icc 1 m ⊆
                (Finset.Icc 1 k).filter fun y => D s (a (2 * (s + 1) + b)) + 1 ≤ D s y := by
              intro y hy
              have hy_icc := Finset.mem_Icc.mp hy
              have hlt := hsep y hy (a (2 * (s + 1) + b)) (Finset.mem_Icc.mpr ⟨by omega, hx'_icc.2⟩)
              exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy_icc.1, by omega⟩, by omega⟩
            calc m = (Finset.Icc 1 m).card := by rw [Nat.card_Icc]; omega
              _ ≤ _ := Finset.card_le_card hsub
          apply le_antisymm
          · by_contra hgt
            have hge : ordStat k (D s) m + 1 ≤ ordStat k (D (s + 1)) m := by omega
            have hcard := (le_ordStat_iff hm1 (by omega) (D (s + 1))).mp hge
            have hcard_s : m ≤ #{y ∈ Finset.Icc 1 k | ordStat k (D s) m + 1 ≤ D s y} := by
              refine le_trans hcard (Finset.card_le_card ?_)
              intro y hy
              rcases Finset.mem_filter.mp hy with ⟨hyI, hgy⟩
              have hst := hD_step s (by omega) y (hI_eq_Icc ▸ hyI)
              by_cases hyeq : a (2 * (s + 1) + b) = y
              · subst hyeq; rw [if_pos rfl] at hst; omega
              · rw [if_neg hyeq, add_zero] at hst; exact Finset.mem_filter.mpr ⟨hyI, by omega⟩
            have hle := (le_ordStat_iff hm1 (by omega) (D s)).mpr hcard_s
            omega
          · exact ordStat_mono_fun hm1 (by omega) fun y hy => by
              rw [hD_step s (by omega) y (hI_eq_Icc ▸ hy)]; omega
        have hstep_eq : K₂ + 1 + (d + 1) = s + 1 := by dsimp only [s]; omega
        rw [hstep_eq]
        omega
  let G : ℕ := ∑ m ∈ Finset.Ico 1 k,
    max (2 * C + 2) (ordStat k (D (K₂ + 1)) m - ordStat k (D (K₂ + 1)) (m + 1))
  have hspread : ∀ t, K₂ + 1 ≤ t → ordStat k (D t) 1 - ordStat k (D t) k ≤ G := by
    intro t ht
    have htele : ∀ r, 1 ≤ r → r ≤ k →
        ordStat k (D t) 1 - ordStat k (D t) r =
          ∑ m ∈ Finset.Ico 1 r, (ordStat k (D t) m - ordStat k (D t) (m + 1)) := by
      intro r hr1 hrk
      induction r with
      | zero => omega
      | succ r ihr =>
        by_cases hr0 : r = 0
        · subst hr0; simp
        · have hIco : Finset.Ico 1 (r + 1) = insert r (Finset.Ico 1 r) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : r ∉ Finset.Ico 1 r := by simp
          rw [hIco, Finset.sum_insert hnot, ← ihr (by omega) (by omega)]
          have h1 : ordStat k (D t) r ≤ ordStat k (D t) 1 := ordStat_anti (le_refl 1) (by omega) (by omega) (D t)
          have h2 : ordStat k (D t) (r + 1) ≤ ordStat k (D t) r := ordStat_anti (by omega) (by omega) hrk (D t)
          omega
    rw [htele k hk_pos (le_refl k)]
    refine Finset.sum_le_sum fun m hm => ?_
    rcases Finset.mem_Ico.mp hm with ⟨hm1, hmk⟩
    exact hgap_bound m hm1 hmk t ht
  let State := Fin k × (Fin k → Fin (G + 1))
  let σ : ℕ → State := fun t =>
    if ht : K₂ + 1 ≤ t then
      (⟨a (2 * t + b) - 1, by
        have hm := Finset.mem_Icc.mp (hI_eq_Icc ▸ hsmall_even t (by omega))
        omega⟩,
       fun y => ⟨D t (y.1 + 1) - ordStat k (D t) k, by
        have hyI : y.1 + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have h1 := ordStat_one_ge hk_pos (D t) hyI
        have h2 := hspread t ht
        omega⟩)
    else (⟨0, hk_pos⟩, fun _ => ⟨0, Nat.succ_pos _⟩)
  have hdet : ∀ t₁ t₂, K₂ + 1 ≤ t₁ → K₂ + 1 ≤ t₂ → σ t₁ = σ t₂ → σ (t₁ + 1) = σ (t₂ + 1) := by
    intro t₁ t₂ ht₁ ht₂ heq
    have ha_eq : a (2 * t₁ + b) = a (2 * t₂ + b) := by
      have h1 := congr_arg (fun s : State => s.1.1) heq
      simp only [σ, dif_pos ht₁, dif_pos ht₂] at h1
      have hm1 := Finset.mem_Icc.mp (hI_eq_Icc ▸ hsmall_even t₁ (by omega))
      have hm2 := Finset.mem_Icc.mp (hI_eq_Icc ▸ hsmall_even t₂ (by omega))
      omega
    have hdiff_eq : ∀ y ∈ Finset.Icc 1 k,
        D t₁ y - ordStat k (D t₁) k = D t₂ y - ordStat k (D t₂) k := by
      intro y hy
      have hy_icc := Finset.mem_Icc.mp hy
      have h1 := congr_arg (fun s : State => (s.2 ⟨y - 1, by omega⟩).1) heq
      simp only [σ, dif_pos ht₁, dif_pos ht₂] at h1
      have hyeq : y - 1 + 1 = y := by omega
      rwa [hyeq] at h1
    have hnext_eq : a (2 * (t₁ + 1) + b) = a (2 * (t₂ + 1) + b) := by
      rw [hnext_Icc t₁ (by omega), hnext_Icc t₂ (by omega)]
      congr 1
      ext y
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨hyI, hle⟩
      · refine ⟨hyI, ?_⟩
        have hx1 := hI_eq_Icc ▸ hsmall_even t₁ (by omega)
        have hmin1_x := ordStat_k_le hk_pos (D t₁) hx1
        have hmin1_y := ordStat_k_le hk_pos (D t₁) hyI
        have hmin2_x := ordStat_k_le hk_pos (D t₂) (ha_eq ▸ hx1)
        have hmin2_y := ordStat_k_le hk_pos (D t₂) hyI
        have hdx := hdiff_eq (a (2 * t₁ + b)) hx1
        have hdy := hdiff_eq y hyI
        rw [ha_eq] at hdx hle
        have hsub : D t₂ (a (2 * t₂ + b)) - ordStat k (D t₂) k ≤ D t₂ y - ordStat k (D t₂) k := by
          rw [← hdx, ← hdy]
          exact Nat.sub_le_sub_right hle _
        exact (Nat.sub_le_sub_iff_right hmin2_y).mp hsub
      · refine ⟨hyI, ?_⟩
        have hx2 := hI_eq_Icc ▸ hsmall_even t₂ (by omega)
        have hmin1_x := ordStat_k_le hk_pos (D t₁) (ha_eq.symm ▸ hx2)
        have hmin1_y := ordStat_k_le hk_pos (D t₁) hyI
        have hmin2_x := ordStat_k_le hk_pos (D t₂) hx2
        have hmin2_y := ordStat_k_le hk_pos (D t₂) hyI
        have hdx := hdiff_eq (a (2 * t₂ + b)) hx2
        have hdy := hdiff_eq y hyI
        rw [← ha_eq] at hdx hle
        have hsub : D t₁ (a (2 * t₁ + b)) - ordStat k (D t₁) k ≤ D t₁ y - ordStat k (D t₁) k := by
          rw [hdx, hdy]
          exact Nat.sub_le_sub_right hle _
        exact (Nat.sub_le_sub_iff_right hmin1_y).mp hsub
    have hshift_eq : ∀ y ∈ Finset.Icc 1 k,
        D (t₁ + 1) y - ordStat k (D t₁) k = D (t₂ + 1) y - ordStat k (D t₂) k := by
      intro y hy
      have h1 := hD_step t₁ (by omega) y (hI_eq_Icc ▸ hy)
      have h2 := hD_step t₂ (by omega) y (hI_eq_Icc ▸ hy)
      have hmin1 := ordStat_k_le hk_pos (D t₁) hy
      have hmin2 := ordStat_k_le hk_pos (D t₂) hy
      have hd := hdiff_eq y hy
      rw [h1, h2, hnext_eq]
      omega
    have hmin_inc_eq : ordStat k (D (t₁ + 1)) k - ordStat k (D t₁) k =
        ordStat k (D (t₂ + 1)) k - ordStat k (D t₂) k := by
      have hm1 : ordStat k (D t₁) k ≤ ordStat k (D (t₁ + 1)) k :=
        ordStat_mono_fun hk_pos (le_refl k) fun y hy => by
          rw [hD_step t₁ (by omega) y (hI_eq_Icc ▸ hy)]; omega
      have hm2 : ordStat k (D t₂) k ≤ ordStat k (D (t₂ + 1)) k :=
        ordStat_mono_fun hk_pos (le_refl k) fun y hy => by
          rw [hD_step t₂ (by omega) y (hI_eq_Icc ▸ hy)]; omega
      apply le_antisymm
      · have hle2 : ∀ y ∈ Finset.Icc 1 k,
            ordStat k (D (t₁ + 1)) k - ordStat k (D t₁) k ≤ D (t₂ + 1) y - ordStat k (D t₂) k := by
          intro y hy
          rw [← hshift_eq y hy]
          have := ordStat_k_le hk_pos (D (t₁ + 1)) hy
          omega
        have hge : ordStat k (D t₂) k + (ordStat k (D (t₁ + 1)) k - ordStat k (D t₁) k) ≤
            ordStat k (D (t₂ + 1)) k := by
          rw [le_ordStat_iff hk_pos (le_refl k)]
          have hall : (Finset.Icc 1 k).filter (fun y =>
              ordStat k (D t₂) k + (ordStat k (D (t₁ + 1)) k - ordStat k (D t₁) k) ≤ D (t₂ + 1) y) =
              Finset.Icc 1 k := by
            ext y
            simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hy
            have h1 := hle2 y hy
            have h2 := ordStat_k_le hk_pos (D t₂) hy
            have h3 := hD_step t₂ (by omega) y (hI_eq_Icc ▸ hy)
            omega
          rw [hall, Nat.card_Icc]; omega
        omega
      · have hle1 : ∀ y ∈ Finset.Icc 1 k,
            ordStat k (D (t₂ + 1)) k - ordStat k (D t₂) k ≤ D (t₁ + 1) y - ordStat k (D t₁) k := by
          intro y hy
          rw [hshift_eq y hy]
          have := ordStat_k_le hk_pos (D (t₂ + 1)) hy
          omega
        have hge : ordStat k (D t₁) k + (ordStat k (D (t₂ + 1)) k - ordStat k (D t₂) k) ≤
            ordStat k (D (t₁ + 1)) k := by
          rw [le_ordStat_iff hk_pos (le_refl k)]
          have hall : (Finset.Icc 1 k).filter (fun y =>
              ordStat k (D t₁) k + (ordStat k (D (t₂ + 1)) k - ordStat k (D t₂) k) ≤ D (t₁ + 1) y) =
              Finset.Icc 1 k := by
            ext y
            simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hy
            have h1 := hle1 y hy
            have h2 := ordStat_k_le hk_pos (D t₁) hy
            have h3 := hD_step t₁ (by omega) y (hI_eq_Icc ▸ hy)
            omega
          rw [hall, Nat.card_Icc]; omega
        omega
    simp only [σ, dif_pos (by omega : K₂ + 1 ≤ t₁ + 1), dif_pos (by omega : K₂ + 1 ≤ t₂ + 1)]
    apply Prod.ext
    · exact Fin.ext (by dsimp only; omega)
    · funext y
      apply Fin.ext
      dsimp only
      have hyI : y.1 + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsh := hshift_eq (y.1 + 1) hyI
      have hm1 : ordStat k (D t₁) k ≤ ordStat k (D (t₁ + 1)) k :=
        ordStat_mono_fun hk_pos (le_refl k) fun z hz => by
          rw [hD_step t₁ (by omega) z (hI_eq_Icc ▸ hz)]; omega
      have hm2 : ordStat k (D t₂) k ≤ ordStat k (D (t₂ + 1)) k :=
        ordStat_mono_fun hk_pos (le_refl k) fun z hz => by
          rw [hD_step t₂ (by omega) z (hI_eq_Icc ▸ hz)]; omega
      have hle1 := ordStat_k_le hk_pos (D (t₁ + 1)) hyI
      have hle2 := ordStat_k_le hk_pos (D (t₂ + 1)) hyI
      omega
  have hfin_pigeon : ∃ t₁ t₂, K₂ + 1 ≤ t₁ ∧ t₁ < t₂ ∧ σ t₁ = σ t₂ := by
    let S_card := Fintype.card State
    let f_fin : Fin (S_card + 1) → State := fun i => σ (K₂ + 1 + i.1)
    have hnot_inj : ¬ Function.Injective f_fin := by
      intro hinj
      have hle := Fintype.card_le_of_injective f_fin hinj
      rw [Fintype.card_fin] at hle
      omega
    rw [Function.Injective] at hnot_inj
    push_neg at hnot_inj
    obtain ⟨i₁, i₂, heq, hne⟩ := hnot_inj
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨K₂ + 1 + i₁.1, K₂ + 1 + i₂.1, by omega, by omega, heq⟩
    · exact ⟨K₂ + 1 + i₂.1, K₂ + 1 + i₁.1, by omega, by omega, heq.symm⟩
  obtain ⟨t₁, t₂, ht₁, ht12, hσ_eq⟩ := hfin_pigeon
  refine ⟨t₂ - t₁, t₁, by omega, ?_⟩
  have hσ_per : ∀ d, σ (t₁ + d + (t₂ - t₁)) = σ (t₁ + d) := by
    intro d
    induction d with
    | zero =>
      have : t₁ + 0 + (t₂ - t₁) = t₂ := by omega
      rw [this, Nat.add_zero]
      exact hσ_eq.symm
    | succ d ih =>
      have h1 : t₁ + (d + 1) + (t₂ - t₁) = t₁ + d + (t₂ - t₁) + 1 := by omega
      have h2 : t₁ + (d + 1) = t₁ + d + 1 := by omega
      rw [h1, h2]
      exact hdet _ _ (by omega) (by omega) ih
  intro m hm
  have h1 := hσ_per (m - t₁)
  have hmeq : t₁ + (m - t₁) = m := by omega
  rw [hmeq] at h1
  have hval := congr_arg (fun s : State => s.1.1) h1
  simp only [σ, dif_pos (by omega : K₂ + 1 ≤ m + (t₂ - t₁)), dif_pos (by omega : K₂ + 1 ≤ m)] at hval
  have hm1 := Finset.mem_Icc.mp (hI_eq_Icc ▸ hsmall_even (m + (t₂ - t₁)) (by omega))
  have hm2 := Finset.mem_Icc.mp (hI_eq_Icc ▸ hsmall_even m (by omega))
  dsimp only
  omega

theorem imo_2024_p3 {a : ℕ → ℕ} {N : ℕ} (h : Condition a N) :
    EventuallyPeriodic (fun i ↦ a (2 * i)) ∨ EventuallyPeriodic (fun i ↦ a (2 * i + 1)) := by
  classical
  let M : ℕ := max 1 ((Finset.range (N + 1)).sup a)
  have hM : ∀ i ≤ N, a i ≤ M := fun i hi =>
    le_trans (Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
  have hbig_le : ∀ L v, M < v → cnt a v L ≤ M := cnt_big_le h hM
  have hno_two_big : ∀ n, N < n → M < a (n - 1) → a n ≤ M := by
    intro n hn hbig
    rw [h.2 n hn]
    exact hbig_le n (a (n - 1)) hbig
  let InfSmall : Finset ℕ := (Finset.Icc 1 M).filter fun v => ∀ K, ∃ n, K ≤ n ∧ a n = v
  have hInf_ne : InfSmall.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hfin : ∀ v ∈ Finset.Icc 1 M, ∃ K, ∀ n, K ≤ n → a n ≠ v := by
      intro v hv
      have hnot : v ∉ InfSmall := by rw [hempty]; exact Finset.notMem_empty v
      simp only [InfSmall, Finset.mem_filter, hv, true_and, not_forall, not_exists, not_and] at hnot
      exact hnot
    let Kmax : ℕ := max (N + 1) ((Finset.Icc 1 M).sup fun v =>
      if hv : v ∈ Finset.Icc 1 M then (hfin v hv).choose else 0)
    have hall_big : ∀ n, Kmax ≤ n → M < a n := by
      intro n hn
      by_contra hle
      have hv : a n ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨h.1 n, by omega⟩
      have hleK : (hfin (a n) hv).choose ≤ Kmax := by
        have h1 := Finset.le_sup (f := fun v => if hv : v ∈ Finset.Icc 1 M then (hfin v hv).choose else 0) hv
        simp only [dif_pos hv] at h1
        exact le_trans h1 (le_max_right _ _)
      exact (hfin (a n) hv).choose_spec n (by omega) rfl
    have h1 := hall_big Kmax (le_refl Kmax)
    have h2 := hall_big (Kmax + 1) (by omega)
    have h3 := hno_two_big (Kmax + 1) (by omega) (by simpa using h1)
    omega
  have hex_N1 : ∃ N₁, N < N₁ ∧
      (∀ n, N₁ ≤ n → a n ≤ M → a n ∈ InfSmall) ∧
      (∀ v ∈ InfSmall, M < cnt a v N₁) := by
    have hfin_out : ∀ v ∈ Finset.Icc 1 M \ InfSmall, ∃ K, ∀ n, K ≤ n → a n ≠ v := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvI, hv_not⟩
      simp only [InfSmall, Finset.mem_filter, hvI, true_and, not_forall, not_exists, not_and] at hv_not
      exact hv_not
    have hinf_unb : ∀ v ∈ InfSmall, ∃ K, M < cnt a v K := by
      intro v hv
      have hinf := (Finset.mem_filter.mp hv).2
      suffices hs : ∀ m, ∃ K, m ≤ cnt a v K by
        obtain ⟨K, hK⟩ := hs (M + 1)
        exact ⟨K, by omega⟩
      intro m
      induction m with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ m ih =>
        obtain ⟨K, hK⟩ := ih
        obtain ⟨n, hn, han⟩ := hinf K
        refine ⟨n + 1, ?_⟩
        rw [cnt_succ, if_pos han]
        have := cnt_mono a v hn
        omega
    let K1 := (Finset.Icc 1 M \ InfSmall).sup fun v =>
      if hv : v ∈ Finset.Icc 1 M \ InfSmall then (hfin_out v hv).choose else 0
    let K2 := InfSmall.sup fun v =>
      if hv : v ∈ InfSmall then (hinf_unb v hv).choose else 0
    let N₁ := max (N + 1) (max K1 K2)
    refine ⟨N₁, by omega, ?_, ?_⟩
    · intro n hn hle
      by_contra hnot
      have hv : a n ∈ Finset.Icc 1 M \ InfSmall :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨h.1 n, hle⟩, hnot⟩
      have hleK : (hfin_out (a n) hv).choose ≤ K1 := by
        have h1 := Finset.le_sup (f := fun v =>
          if hv : v ∈ Finset.Icc 1 M \ InfSmall then (hfin_out v hv).choose else 0) hv
        simpa only [dif_pos hv] using h1
      exact (hfin_out (a n) hv).choose_spec n (by omega) rfl
    · intro v hv
      have hleK : (hinf_unb v hv).choose ≤ K2 := by
        have h1 := Finset.le_sup (f := fun v =>
          if hv : v ∈ InfSmall then (hinf_unb v hv).choose else 0) hv
        simpa only [dif_pos hv] using h1
      have h1 := (hinf_unb v hv).choose_spec
      have h2 := cnt_mono a v (by omega : (hinf_unb v hv).choose ≤ N₁)
      omega
  obtain ⟨N₁, hN₁_gt, hsmall_in_Inf, hInf_cnt⟩ := hex_N1
  have halt_small_to_big : ∀ n, N₁ ≤ n → a n ≤ M → M < a (n + 1) := by
    intro n hn hle
    have hv : a n ∈ InfSmall := hsmall_in_Inf n hn hle
    have hcond := h.2 (n + 1) (by omega)
    rw [hcond]
    change M < cnt a (a n) (n + 1)
    have h1 := hInf_cnt (a n) hv
    have h2 := cnt_mono a (a n) (by omega : N₁ ≤ n + 1)
    omega
  have halt_big_to_small : ∀ n, N₁ ≤ n → M < a n → a (n + 1) ≤ M := by
    intro n hn hbig
    exact hno_two_big (n + 1) (by omega) (by simpa using hbig)
  by_cases hN1_small : a N₁ ≤ M
  · have hpar_small : ∀ d, a (N₁ + 2 * d) ≤ M ∧ M < a (N₁ + 2 * d + 1) := by
      intro d
      induction d with
      | zero =>
        exact ⟨by simpa using hN1_small, halt_small_to_big N₁ (le_refl N₁) hN1_small⟩
      | succ d ih =>
        have hsm : a (N₁ + 2 * (d + 1)) ≤ M := by
          have := halt_big_to_small (N₁ + 2 * d + 1) (by omega) ih.2
          have heq : N₁ + 2 * d + 1 + 1 = N₁ + 2 * (d + 1) := by omega
          rwa [heq] at this
        exact ⟨hsm, halt_small_to_big (N₁ + 2 * (d + 1)) (by omega) hsm⟩
    by_cases hN1_even : N₁ % 2 = 0
    · left
      have hsmall_ev : ∀ t, N₁ ≤ 2 * t + 0 → a (2 * t + 0) ∈ InfSmall := by
        intro t ht
        have heq : 2 * t + 0 = N₁ + 2 * ((2 * t - N₁) / 2) := by omega
        rw [heq]
        exact hsmall_in_Inf _ (by omega) (hpar_small _).1
      have hbig_od : ∀ t, N₁ ≤ 2 * t + 0 → M < a (2 * t + 0 + 1) := by
        intro t ht
        have heq : 2 * t + 0 + 1 = N₁ + 2 * ((2 * t - N₁) / 2) + 1 := by omega
        rw [heq]
        exact (hpar_small _).2
      have hinf_ev : ∀ y ∈ InfSmall, ∀ K, ∃ t, K ≤ t ∧ a (2 * t + 0) = y := by
        intro y hy K
        obtain ⟨n, hn, han⟩ := (Finset.mem_filter.mp hy).2 (max N₁ (2 * K))
        have hyM : y ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
        have hneven : n % 2 = 0 := by
          by_contra hodd
          have h1 := (hpar_small ((n - N₁) / 2)).2
          have heq : N₁ + 2 * ((n - N₁) / 2) + 1 = n := by omega
          rw [heq, han] at h1
          omega
        exact ⟨n / 2, by omega, by rw [show 2 * (n / 2) + 0 = n by omega]; exact han⟩
      simpa using periodic_of_alternating (b := 0) (by omega) h hN₁_gt InfSmall (Finset.filter_subset _ _)
        hInf_ne hinf_ev hsmall_ev hbig_od
    · right
      have hsmall_od : ∀ t, N₁ ≤ 2 * t + 1 → a (2 * t + 1) ∈ InfSmall := by
        intro t ht
        have heq : 2 * t + 1 = N₁ + 2 * ((2 * t + 1 - N₁) / 2) := by omega
        rw [heq]
        exact hsmall_in_Inf _ (by omega) (hpar_small _).1
      have hbig_ev : ∀ t, N₁ ≤ 2 * t + 1 → M < a (2 * t + 1 + 1) := by
        intro t ht
        have heq : 2 * t + 1 + 1 = N₁ + 2 * ((2 * t + 1 - N₁) / 2) + 1 := by omega
        rw [heq]
        exact (hpar_small _).2
      have hinf_od : ∀ y ∈ InfSmall, ∀ K, ∃ t, K ≤ t ∧ a (2 * t + 1) = y := by
        intro y hy K
        obtain ⟨n, hn, han⟩ := (Finset.mem_filter.mp hy).2 (max N₁ (2 * K + 1))
        have hyM : y ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
        have hnodd : n % 2 = 1 := by
          by_contra hev
          have h1 := (hpar_small ((n - N₁) / 2)).2
          have heq : N₁ + 2 * ((n - N₁) / 2) + 1 = n := by omega
          rw [heq, han] at h1
          omega
        exact ⟨n / 2, by omega, by rw [show 2 * (n / 2) + 1 = n by omega]; exact han⟩
      exact periodic_of_alternating (b := 1) (by omega) h hN₁_gt InfSmall (Finset.filter_subset _ _)
        hInf_ne hinf_od hsmall_od hbig_ev
  · have hN1_big : M < a N₁ := by omega
    have hN1s_small : a (N₁ + 1) ≤ M := halt_big_to_small N₁ (le_refl N₁) hN1_big
    let N₂ := N₁ + 1
    have hpar_small : ∀ d, a (N₂ + 2 * d) ≤ M ∧ M < a (N₂ + 2 * d + 1) := by
      intro d
      induction d with
      | zero =>
        exact ⟨by simpa [N₂] using hN1s_small, halt_small_to_big N₂ (by omega) hN1s_small⟩
      | succ d ih =>
        have hsm : a (N₂ + 2 * (d + 1)) ≤ M := by
          have := halt_big_to_small (N₂ + 2 * d + 1) (by omega) ih.2
          have heq : N₂ + 2 * d + 1 + 1 = N₂ + 2 * (d + 1) := by omega
          rwa [heq] at this
        exact ⟨hsm, halt_small_to_big (N₂ + 2 * (d + 1)) (by omega) hsm⟩
    by_cases hN2_even : N₂ % 2 = 0
    · left
      have hsmall_ev : ∀ t, N₂ ≤ 2 * t + 0 → a (2 * t + 0) ∈ InfSmall := by
        intro t ht
        have heq : 2 * t + 0 = N₂ + 2 * ((2 * t - N₂) / 2) := by omega
        rw [heq]
        exact hsmall_in_Inf _ (by omega) (hpar_small _).1
      have hbig_od : ∀ t, N₂ ≤ 2 * t + 0 → M < a (2 * t + 0 + 1) := by
        intro t ht
        have heq : 2 * t + 0 + 1 = N₂ + 2 * ((2 * t - N₂) / 2) + 1 := by omega
        rw [heq]
        exact (hpar_small _).2
      have hinf_ev : ∀ y ∈ InfSmall, ∀ K, ∃ t, K ≤ t ∧ a (2 * t + 0) = y := by
        intro y hy K
        obtain ⟨n, hn, han⟩ := (Finset.mem_filter.mp hy).2 (max N₂ (2 * K))
        have hyM : y ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
        have hneven : n % 2 = 0 := by
          by_contra hodd
          have h1 := (hpar_small ((n - N₂) / 2)).2
          have heq : N₂ + 2 * ((n - N₂) / 2) + 1 = n := by omega
          rw [heq, han] at h1
          omega
        exact ⟨n / 2, by omega, by rw [show 2 * (n / 2) + 0 = n by omega]; exact han⟩
      simpa using periodic_of_alternating (b := 0) (N₁ := N₂) (by omega) h (by omega) InfSmall
        (Finset.filter_subset _ _) hInf_ne hinf_ev hsmall_ev hbig_od
    · right
      have hsmall_od : ∀ t, N₂ ≤ 2 * t + 1 → a (2 * t + 1) ∈ InfSmall := by
        intro t ht
        have heq : 2 * t + 1 = N₂ + 2 * ((2 * t + 1 - N₂) / 2) := by omega
        rw [heq]
        exact hsmall_in_Inf _ (by omega) (hpar_small _).1
      have hbig_ev : ∀ t, N₂ ≤ 2 * t + 1 → M < a (2 * t + 1 + 1) := by
        intro t ht
        have heq : 2 * t + 1 + 1 = N₂ + 2 * ((2 * t + 1 - N₂) / 2) + 1 := by omega
        rw [heq]
        exact (hpar_small _).2
      have hinf_od : ∀ y ∈ InfSmall, ∀ K, ∃ t, K ≤ t ∧ a (2 * t + 1) = y := by
        intro y hy K
        obtain ⟨n, hn, han⟩ := (Finset.mem_filter.mp hy).2 (max N₂ (2 * K + 1))
        have hyM : y ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
        have hnodd : n % 2 = 1 := by
          by_contra hev
          have h1 := (hpar_small ((n - N₂) / 2)).2
          have heq : N₂ + 2 * ((n - N₂) / 2) + 1 = n := by omega
          rw [heq, han] at h1
          omega
        exact ⟨n / 2, by omega, by rw [show 2 * (n / 2) + 1 = n by omega]; exact han⟩
      exact periodic_of_alternating (b := 1) (N₁ := N₂) (by omega) h (by omega) InfSmall
        (Finset.filter_subset _ _) hInf_ne hinf_od hsmall_od hbig_ev
