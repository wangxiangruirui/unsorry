import Mathlib

open Set Function

private noncomputable def nxt (S : Finset ℝ) (u : ℝ) : ℝ :=
  if h : (S.filter (fun v => u < v)).Nonempty then (S.filter (fun v => u < v)).min' h else 1

private lemma nxt_spec {S : Finset ℝ} {u : ℝ} (h1 : (1 : ℝ) ∈ S) (hu : u < 1) :
    nxt S u ∈ S ∧ u < nxt S u ∧ ∀ v ∈ S, u < v → nxt S u ≤ v := by
  have hne : (S.filter (fun v => u < v)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨h1, hu⟩⟩
  have heq : nxt S u = (S.filter (fun v => u < v)).min' hne := dif_pos hne
  rw [heq]
  have hmem := Finset.min'_mem (S.filter (fun v => u < v)) hne
  refine ⟨(Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2, ?_⟩
  intro v hv huv
  exact Finset.min'_le _ v (Finset.mem_filter.mpr ⟨hv, huv⟩)

private lemma nxt_eq_of_mem_of_le {S : Finset ℝ} {u w : ℝ} (h1 : (1 : ℝ) ∈ S) (hu : u < 1)
    (hwS : w ∈ S) (huw : u < w) (hmin : ∀ v ∈ S, u < v → w ≤ v) : nxt S u = w := by
  obtain ⟨hm, hlt, hle⟩ := nxt_spec h1 hu
  exact le_antisymm (hle w hwS huw) (hmin (nxt S u) hm hlt)

private lemma step_sum {S : Finset ℝ} (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S)
    (hsub : ∀ u ∈ S, 0 ≤ u ∧ u ≤ 1) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hzS : z ∉ S)
    (f : ℝ → ℝ) :
    let L := (S.filter (fun v => v < z)).max' ⟨0, Finset.mem_filter.mpr ⟨h0, hz0⟩⟩
    let R := (S.filter (fun v => z < v)).min' ⟨1, Finset.mem_filter.mpr ⟨h1, hz1⟩⟩
    (∑ u ∈ (insert z S).erase 1, f (nxt (insert z S) u - u)) + f (R - L) =
      (∑ u ∈ S.erase 1, f (nxt S u - u)) + f (z - L) + f (R - z) := by
  intro L R
  have hLne : (S.filter (fun v => v < z)).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, hz0⟩⟩
  have hRne : (S.filter (fun v => z < v)).Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1, hz1⟩⟩
  have hLmem : L ∈ S := (Finset.mem_filter.mp (Finset.max'_mem _ hLne)).1
  have hLlt : L < z := (Finset.mem_filter.mp (Finset.max'_mem _ hLne)).2
  have hLmax : ∀ v ∈ S, v < z → v ≤ L := fun v hv hvz =>
    Finset.le_max' _ v (Finset.mem_filter.mpr ⟨hv, hvz⟩)
  have hRmem : R ∈ S := (Finset.mem_filter.mp (Finset.min'_mem _ hRne)).1
  have hRgt : z < R := (Finset.mem_filter.mp (Finset.min'_mem _ hRne)).2
  have hRmin : ∀ v ∈ S, z < v → R ≤ v := fun v hv hzv =>
    Finset.min'_le _ v (Finset.mem_filter.mpr ⟨hv, hzv⟩)
  have h1' : (1 : ℝ) ∈ insert z S := Finset.mem_insert_of_mem h1
  have hL_lt1 : L < 1 := lt_trans hLlt hz1
  have hL_er : L ∈ S.erase 1 := Finset.mem_erase.mpr ⟨ne_of_lt hL_lt1, hLmem⟩
  have hnxt_SL : nxt S L = R := by
    apply nxt_eq_of_mem_of_le h1 hL_lt1 hRmem (lt_trans hLlt hRgt)
    intro v hv hLv
    have hvz : v ≠ z := fun heq => hzS (heq ▸ hv)
    rcases lt_or_gt_of_ne hvz with hlt | hgt
    · exact absurd (hLmax v hv hlt) (not_le_of_gt hLv)
    · exact hRmin v hv hgt
  have hnxt_S'L : nxt (insert z S) L = z := by
    apply nxt_eq_of_mem_of_le h1' hL_lt1 (Finset.mem_insert_self z S) hLlt
    intro v hv hLv
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact le_rfl
    · have hvz : v ≠ z := fun heq => hzS (heq ▸ hvS)
      rcases lt_or_gt_of_ne hvz with hlt | hgt
      · exact absurd (hLmax v hvS hlt) (not_le_of_gt hLv)
      · exact le_of_lt hgt
  have hnxt_S'z : nxt (insert z S) z = R := by
    apply nxt_eq_of_mem_of_le h1' hz1 (Finset.mem_insert_of_mem hRmem) hRgt
    intro v hv hzv
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact absurd hzv (lt_irrefl v)
    · exact hRmin v hvS hzv
  have hnxt_other : ∀ u ∈ (S.erase 1).erase L, nxt (insert z S) u = nxt S u := by
    intro u hu
    have huL : u ≠ L := (Finset.mem_erase.mp hu).1
    have hu1 : u ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have huS : u ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
    have hu_lt1 : u < 1 := lt_of_le_of_ne (hsub u huS).2 hu1
    obtain ⟨hnm, hnlt, hnle⟩ := nxt_spec h1 hu_lt1
    apply nxt_eq_of_mem_of_le h1' hu_lt1 (Finset.mem_insert_of_mem hnm) hnlt
    intro v hv huv
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · have hu_ltL : u < L := lt_of_le_of_ne (hLmax u huS huv) huL
      exact le_trans (hnle L hLmem hu_ltL) (le_of_lt hLlt)
    · exact hnle v hvS huv
  have her : (insert z S).erase 1 = insert z (S.erase 1) := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hv1, rfl | hvS⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hv1, hvS⟩
    · rintro (rfl | ⟨hv1, hvS⟩)
      · exact ⟨ne_of_lt hz1, Or.inl rfl⟩
      · exact ⟨hv1, Or.inr hvS⟩
  have hz_not_er : z ∉ S.erase 1 := fun h => hzS (Finset.mem_erase.mp h).2
  rw [her, Finset.sum_insert hz_not_er, hnxt_S'z]
  rw [← Finset.add_sum_erase _ _ hL_er, hnxt_S'L]
  have hsum_eq : ∑ u ∈ (S.erase 1).erase L, f (nxt (insert z S) u - u) =
      ∑ u ∈ (S.erase 1).erase L, f (nxt S u - u) :=
    Finset.sum_congr rfl fun u hu => by rw [hnxt_other u hu]
  rw [hsum_eq]
  have hS_split : ∑ u ∈ S.erase 1, f (nxt S u - u) =
      f (nxt S L - L) + ∑ u ∈ (S.erase 1).erase L, f (nxt S u - u) :=
    (Finset.add_sum_erase _ _ hL_er).symm
  rw [hS_split, hnxt_SL]
  ring

theorem putnam_1964_a3 (x a b : ℕ → ℝ)
(hxdense : range x ⊆ Ioo 0 1 ∧ closure (range x) ⊇ Ioo 0 1)
(hxinj : Injective x)
(ha : a = fun n ↦ x n - sSup ({0} ∪ {p : ℝ | p < x n ∧ ∃ i < n, p = x i}))
(hb : b = fun n ↦ sInf ({1} ∪ {p : ℝ | p > x n ∧ ∃ i < n, p = x i}) - x n)
: (∑' n : ℕ, a n * b n * (a n + b n) = 1 / 3) := by
  let P : ℕ → Finset ℝ := fun N => ({0, 1} : Finset ℝ) ∪ (Finset.range N).image x
  have hP0 : ∀ N, (0 : ℝ) ∈ P N := fun N =>
    Finset.mem_union_left _ (by simp)
  have hP1 : ∀ N, (1 : ℝ) ∈ P N := fun N =>
    Finset.mem_union_left _ (by simp)
  have hPsub : ∀ N, ∀ u ∈ P N, 0 ≤ u ∧ u ≤ 1 := by
    intro N u hu
    rcases Finset.mem_union.mp hu with h01 | him
    · rcases Finset.mem_insert.mp h01 with rfl | h1
      · exact ⟨le_rfl, zero_le_one⟩
      · rw [Finset.mem_singleton.mp h1]
        exact ⟨zero_le_one, le_rfl⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp him
      have hxi : x i ∈ Ioo 0 1 := hxdense.1 ⟨i, rfl⟩
      exact ⟨le_of_lt hxi.1, le_of_lt hxi.2⟩
  have hx_mem : ∀ n, 0 < x n ∧ x n < 1 := fun n => hxdense.1 ⟨n, rfl⟩
  have hx_not_P : ∀ n, x n ∉ P n := by
    intro n hmem
    rcases Finset.mem_union.mp hmem with h01 | him
    · have hxn := hx_mem n
      rcases Finset.mem_insert.mp h01 with h0 | h1
      · linarith
      · rw [Finset.mem_singleton.mp h1] at hxn; linarith
    · obtain ⟨i, hi, hxi⟩ := Finset.mem_image.mp him
      have : i = n := hxinj hxi
      rw [Finset.mem_range] at hi
      omega
  have hP_succ : ∀ n, P (n + 1) = insert (x n) (P n) := by
    intro n
    ext u
    simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ((rfl | rfl) | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr rfl))
      · by_cases hin : i = n
        · exact Or.inl (by rw [hin])
        · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)
    · rintro (rfl | ((rfl | rfl) | ⟨i, hi, rfl⟩))
      · exact Or.inr ⟨n, by omega, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨i, by omega, rfl⟩
  have ha_eq : ∀ n, a n = x n - ((P n).filter (fun v => v < x n)).max'
      ⟨0, Finset.mem_filter.mpr ⟨hP0 n, (hx_mem n).1⟩⟩ := by
    intro n
    rw [ha]
    dsimp only
    congr 1
    let T := (P n).filter (fun v => v < x n)
    have hTne : T.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨hP0 n, (hx_mem n).1⟩⟩
    have hset : ({0} ∪ {p : ℝ | p < x n ∧ ∃ i < n, p = x i}) = (T : Set ℝ) := by
      ext p
      simp only [T, P, Finset.coe_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_range, mem_union, mem_singleton_iff, mem_setOf_eq]
      constructor
      · rintro (rfl | ⟨hplt, i, hi, rfl⟩)
        · exact ⟨Or.inl (Or.inl rfl), (hx_mem n).1⟩
        · exact ⟨Or.inr ⟨i, hi, rfl⟩, hplt⟩
      · rintro ⟨(rfl | rfl) | ⟨i, hi, rfl⟩, hplt⟩
        · exact Or.inl rfl
        · exfalso; linarith [(hx_mem n).2]
        · exact Or.inr ⟨hplt, i, hi, rfl⟩
    rw [hset]
    exact (Finset.isGreatest_max' T hTne).csSup_eq
  have hb_eq : ∀ n, b n = ((P n).filter (fun v => x n < v)).min'
      ⟨1, Finset.mem_filter.mpr ⟨hP1 n, (hx_mem n).2⟩⟩ - x n := by
    intro n
    rw [hb]
    dsimp only
    congr 1
    let T := (P n).filter (fun v => x n < v)
    have hTne : T.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨hP1 n, (hx_mem n).2⟩⟩
    have hset : ({1} ∪ {p : ℝ | p > x n ∧ ∃ i < n, p = x i}) = (T : Set ℝ) := by
      ext p
      simp only [T, P, Finset.coe_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_range, mem_union, mem_singleton_iff, mem_setOf_eq, gt_iff_lt]
      constructor
      · rintro (rfl | ⟨hpgt, i, hi, rfl⟩)
        · exact ⟨Or.inl (Or.inr rfl), (hx_mem n).2⟩
        · exact ⟨Or.inr ⟨i, hi, rfl⟩, hpgt⟩
      · rintro ⟨(rfl | rfl) | ⟨i, hi, rfl⟩, hpgt⟩
        · exfalso; linarith [(hx_mem n).1]
        · exact Or.inl rfl
        · exact Or.inr ⟨hpgt, i, hi, rfl⟩
    rw [hset]
    exact (Finset.isLeast_min' T hTne).csInf_eq
  have hab_pos : ∀ n, 0 < a n ∧ 0 < b n := by
    intro n
    rw [ha_eq n, hb_eq n]
    have hLlt := (Finset.mem_filter.mp (Finset.max'_mem ((P n).filter (fun v => v < x n))
      ⟨0, Finset.mem_filter.mpr ⟨hP0 n, (hx_mem n).1⟩⟩)).2
    have hRgt := (Finset.mem_filter.mp (Finset.min'_mem ((P n).filter (fun v => x n < v))
      ⟨1, Finset.mem_filter.mpr ⟨hP1 n, (hx_mem n).2⟩⟩)).2
    exact ⟨sub_pos.mpr hLlt, sub_pos.mpr hRgt⟩
  have hlen : ∀ N, ∑ u ∈ (P N).erase 1, (nxt (P N) u - u) = 1 := by
    intro N
    induction N with
    | zero =>
      have hP0_eq : (P 0).erase 1 = {0} := by
        ext u
        simp only [P, Finset.range_zero, Finset.image_empty, Finset.union_empty, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl⟩
          · rfl
          · exact absurd rfl h1
        · rintro rfl
          exact ⟨by norm_num, Or.inl rfl⟩
      rw [hP0_eq, Finset.sum_singleton]
      have hnxt0 : nxt (P 0) 0 = 1 := by
        apply nxt_eq_of_mem_of_le (hP1 0) zero_lt_one (hP1 0) zero_lt_one
        intro v hv hv0
        have hv' : v = 0 ∨ v = 1 := by
          simpa [P] using hv
        rcases hv' with rfl | rfl
        · linarith
        · exact le_rfl
      rw [hnxt0]
      norm_num
    | succ n ih =>
      rw [hP_succ n]
      have hstep := step_sum (hP0 n) (hP1 n) (hPsub n) (hx_mem n).1 (hx_mem n).2 (hx_not_P n) id
      dsimp only [id] at hstep
      linarith
  have hcube : ∀ N, 3 * (∑ k ∈ Finset.range N, a k * b k * (a k + b k)) +
      (∑ u ∈ (P N).erase 1, (nxt (P N) u - u) ^ 3) = 1 := by
    intro N
    induction N with
    | zero =>
      have hP0_eq : (P 0).erase 1 = {0} := by
        ext u
        simp only [P, Finset.range_zero, Finset.image_empty, Finset.union_empty, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, rfl | rfl⟩
          · rfl
          · exact absurd rfl h1
        · rintro rfl
          exact ⟨by norm_num, Or.inl rfl⟩
      rw [Finset.sum_range_zero, hP0_eq, Finset.sum_singleton]
      have hnxt0 : nxt (P 0) 0 = 1 := by
        apply nxt_eq_of_mem_of_le (hP1 0) zero_lt_one (hP1 0) zero_lt_one
        intro v hv hv0
        have hv' : v = 0 ∨ v = 1 := by
          simpa [P] using hv
        rcases hv' with rfl | rfl
        · linarith
        · exact le_rfl
      rw [hnxt0]
      norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, hP_succ n]
      have hstep := step_sum (hP0 n) (hP1 n) (hPsub n) (hx_mem n).1 (hx_mem n).2 (hx_not_P n)
        (fun t => t ^ 3)
      dsimp only at hstep
      set L := ((P n).filter (fun v => v < x n)).max' ⟨0, Finset.mem_filter.mpr ⟨hP0 n, (hx_mem n).1⟩⟩
      set R := ((P n).filter (fun v => x n < v)).min' ⟨1, Finset.mem_filter.mpr ⟨hP1 n, (hx_mem n).2⟩⟩
      have han : a n = x n - L := ha_eq n
      have hbn : b n = R - x n := hb_eq n
      have halg : (R - L) ^ 3 - (x n - L) ^ 3 - (R - x n) ^ 3 = 3 * a n * b n * (a n + b n) := by
        rw [han, hbn]; ring
      linarith
  have hmesh : ∀ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ u ∈ (P N).erase 1, nxt (P N) u - u ≤ δ := by
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
    have hm_pos : (0 : ℝ) < m := lt_trans (div_pos (by norm_num) hδ) hm
    have hm_nat : 0 < m := by exact_mod_cast hm_pos
    have h2m : 2 / (m : ℝ) < δ := (div_lt_iff₀ hm_pos).mpr (by
      have := (div_lt_iff₀ hδ).mp hm; linarith)
    have hex : ∀ j : Fin m, ∃ k : ℕ, x k ∈ Ioo ((j : ℝ) / m) (((j : ℝ) + 1) / m) := by
      intro j
      set mid : ℝ := ((j : ℝ) + 1 / 2) / m
      have hj_lt : (j : ℝ) < m := by exact_mod_cast j.isLt
      have hj_nonneg : (0 : ℝ) ≤ j := Nat.cast_nonneg j.val
      have hmid_mem : mid ∈ Ioo 0 1 := by
        constructor
        · apply div_pos _ hm_pos; linarith
        · rw [div_lt_one hm_pos]
          have hj1 : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
          linarith
      have hmid_cl : mid ∈ closure (range x) := hxdense.2 hmid_mem
      rw [Metric.mem_closure_iff] at hmid_cl
      obtain ⟨y, hy, hdist⟩ := hmid_cl (1 / (2 * (m : ℝ))) (by positivity)
      obtain ⟨k, rfl⟩ := hy
      rw [Real.dist_eq, abs_lt] at hdist
      refine ⟨k, ?_, ?_⟩
      · have h1 : mid - 1 / (2 * (m : ℝ)) = (j : ℝ) / m := by
          simp only [mid]; field_simp [ne_of_gt hm_pos]; ring
        linarith
      · have h2 : mid + 1 / (2 * (m : ℝ)) = ((j : ℝ) + 1) / m := by
          simp only [mid]; field_simp [ne_of_gt hm_pos]; ring
        linarith
    choose k hk using hex
    let N₀ : ℕ := (Finset.univ.image k).sup id + 1
    refine ⟨N₀, fun N hN u hu => ?_⟩
    by_contra hgt
    push_neg at hgt
    have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
    have huP : u ∈ P N := (Finset.mem_erase.mp hu).2
    have hu_ge : 0 ≤ u := (hPsub N u huP).1
    have hu_lt1 : u < 1 := lt_of_le_of_ne (hPsub N u huP).2 hu1
    obtain ⟨hnm, hnlt, hnle⟩ := nxt_spec (hP1 N) hu_lt1
    have hnxt_le1 : nxt (P N) u ≤ 1 := (hPsub N (nxt (P N) u) hnm).2
    set jval : ℕ := ⌊u * m⌋₊ + 1
    have hj_gt : u * m < (jval : ℝ) := by
      simp only [jval, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (u * m)
    have hj_le : (jval : ℝ) ≤ u * m + 1 := by
      simp only [jval, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (mul_nonneg hu_ge (le_of_lt hm_pos))]
    have hj_lt_m : jval < m := by
      have : ((jval : ℝ) + 1) / m < 1 := by
        have hstep1 : ((jval : ℝ) + 1) / m ≤ u + 2 / m := by
          rw [div_le_iff₀ hm_pos]
          have : (u + 2 / (m : ℝ)) * m = u * m + 2 := by field_simp [ne_of_gt hm_pos]
          linarith
        linarith
      have hcast : (jval : ℝ) + 1 < m := (div_lt_one hm_pos).mp this
      have hcast' : ((jval + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hcast
      have : jval + 1 < m := by exact_mod_cast hcast'
      omega
    let j : Fin m := ⟨jval, hj_lt_m⟩
    have hxk := hk j
    have hu_lt_xk : u < x (k j) := by
      have : u < (jval : ℝ) / m := (lt_div_iff₀ hm_pos).mpr hj_gt
      exact lt_trans this hxk.1
    have hxk_lt_nxt : x (k j) < nxt (P N) u := by
      have : ((jval : ℝ) + 1) / m ≤ u + 2 / m := by
        rw [div_le_iff₀ hm_pos]
        have : (u + 2 / (m : ℝ)) * m = u * m + 2 := by field_simp [ne_of_gt hm_pos]
        linarith
      linarith [hxk.2]
    have hkj_lt : k j < N := by
      have hle : k j ≤ (Finset.univ.image k).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      omega
    have hxk_in : x (k j) ∈ P N :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k j, Finset.mem_range.mpr hkj_lt, rfl⟩)
    exact not_le_of_gt hxk_lt_nxt (hnle (x (k j)) hxk_in hu_lt_xk)
  have hC_tendsto : Filter.Tendsto (fun N => ∑ u ∈ (P N).erase 1, (nxt (P N) u - u) ^ 3)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ := Real.sqrt (ε / 2)
    have hδ : 0 < δ := Real.sqrt_pos.mpr (by linarith)
    obtain ⟨N₀, hN₀⟩ := hmesh δ hδ
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hnonneg : 0 ≤ ∑ u ∈ (P N).erase 1, (nxt (P N) u - u) ^ 3 := by
      apply Finset.sum_nonneg
      intro u hu
      have hu_lt1 : u < 1 := lt_of_le_of_ne (hPsub N u (Finset.mem_erase.mp hu).2).2 (Finset.mem_erase.mp hu).1
      have hpos : 0 < nxt (P N) u - u := sub_pos.mpr (nxt_spec (hP1 N) hu_lt1).2.1
      positivity
    have hle : ∑ u ∈ (P N).erase 1, (nxt (P N) u - u) ^ 3 ≤ δ ^ 2 := by
      calc ∑ u ∈ (P N).erase 1, (nxt (P N) u - u) ^ 3
          ≤ ∑ u ∈ (P N).erase 1, δ ^ 2 * (nxt (P N) u - u) := by
            apply Finset.sum_le_sum
            intro u hu
            have hu_lt1 : u < 1 := lt_of_le_of_ne (hPsub N u (Finset.mem_erase.mp hu).2).2 (Finset.mem_erase.mp hu).1
            have hpos : 0 ≤ nxt (P N) u - u := le_of_lt (sub_pos.mpr (nxt_spec (hP1 N) hu_lt1).2.1)
            have hbd : nxt (P N) u - u ≤ δ := hN₀ N hN u hu
            have hsq : (nxt (P N) u - u) ^ 2 ≤ δ ^ 2 := by nlinarith
            nlinarith
        _ = δ ^ 2 * ∑ u ∈ (P N).erase 1, (nxt (P N) u - u) := by rw [Finset.mul_sum]
        _ = δ ^ 2 := by rw [hlen N, mul_one]
    rw [abs_of_nonneg hnonneg]
    have hδsq : δ ^ 2 = ε / 2 := Real.sq_sqrt (by linarith)
    linarith
  have hsum_tendsto : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, a k * b k * (a k + b k))
      Filter.atTop (nhds (1 / 3 : ℝ)) := by
    have heq : (fun N => ∑ k ∈ Finset.range N, a k * b k * (a k + b k)) =
        fun N => (1 - ∑ u ∈ (P N).erase 1, (nxt (P N) u - u) ^ 3) / 3 := by
      funext N
      linarith [hcube N]
    rw [heq]
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hC_tendsto
    have h2 := h1.div_const (3 : ℝ)
    simpa using h2
  have hhas : HasSum (fun n : ℕ => a n * b n * (a n + b n)) (1 / 3) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · exact hsum_tendsto
    · intro n
      have ⟨ha', hb'⟩ := hab_pos n
      positivity
  exact hhas.tsum_eq
