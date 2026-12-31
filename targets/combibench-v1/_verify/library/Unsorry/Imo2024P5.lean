import Mathlib

namespace Imo_2024_p5
abbrev Cell (N : ℕ) : Type := Fin (N + 2) × Fin (N + 1)
abbrev InteriorRow (N : ℕ) : Type := (Set.Icc 1 ⟨N, by omega⟩ : Set (Fin (N + 2)))
abbrev MonsterData (N : ℕ) : Type := InteriorRow N ↪ Fin (N + 1)
def MonsterData.monsterCells {N} (m : MonsterData N) :
    Set (Cell N) :=
  Set.range (fun x : InteriorRow N ↦ ((x : Fin (N + 2)), m x))
def Adjacent {N} (x y : Cell N) : Prop :=
  Nat.dist x.1 y.1 + Nat.dist x.2 y.2 = 1
structure Path (N : ℕ) where
  cells : List (Cell N)
  nonempty : cells ≠ []
  head_first_row : (cells.head nonempty).1 = 0
  last_last_row : (cells.getLast nonempty).1 = N + 1
  valid_move_seq : cells.IsChain Adjacent
noncomputable def Path.firstMonster {N} (p : Path N) (m : MonsterData N) : Option (Cell N) :=
  letI := Classical.propDecidable
  p.cells.find? (fun x ↦ (x ∈ m.monsterCells : Bool))
abbrev Strategy (N : ℕ) : Type := ⦃k : ℕ⦄ → (Fin k → Option (Cell N)) → Path N
noncomputable def Strategy.play {N} (s : Strategy N) (m : MonsterData N) :
    (k : ℕ) → Fin k → Option (Cell N)
  | 0 => Fin.elim0
  | k + 1 => Fin.snoc (s.play m k) ((s (s.play m k)).firstMonster m)
def Strategy.WinsIn {N} (s : Strategy N) (m : MonsterData N) (k : ℕ) : Prop :=
  none ∈ Set.range (s.play m k)
def Strategy.ForcesWinIn {N} (s : Strategy N) (k : ℕ) : Prop :=
  ∀ m, s.WinsIn m k

section ProofHelpers

private lemma mem_monsterCells_iff {N : ℕ} (m : MonsterData N) (x : Cell N) :
    x ∈ m.monsterCells ↔
      ∃ h : x.1 ∈ (Set.Icc 1 ⟨N, by omega⟩ : Set (Fin (N + 2))), m ⟨x.1, h⟩ = x.2 := by
  simp only [MonsterData.monsterCells, Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨r, hr, hEq⟩
    have hr1 : r = x.1 := (Prod.mk.inj hEq).1
    subst hr1
    exact ⟨hr, (Prod.mk.inj hEq).2⟩
  · rintro ⟨h, hm⟩
    exact ⟨x.1, h, Prod.ext rfl hm⟩

private lemma not_mem_monsterCells_of_row_zero {N : ℕ} (m : MonsterData N) {x : Cell N}
    (hx : x.1.1 = 0) : x ∉ m.monsterCells := by
  rw [mem_monsterCells_iff]
  rintro ⟨⟨h1, _⟩, _⟩
  have h1' : (1 : Fin (N + 2)).1 ≤ x.1.1 := h1
  have h1val : (1 : Fin (N + 2)).1 = 1 := by simp
  omega

private lemma not_mem_monsterCells_of_row_last {N : ℕ} (m : MonsterData N) {x : Cell N}
    (hx : x.1.1 = N + 1) : x ∉ m.monsterCells := by
  rw [mem_monsterCells_iff]
  rintro ⟨⟨_, h2⟩, _⟩
  have h2' : x.1.1 ≤ N := h2
  omega

private lemma monster_unique_col {N : ℕ} (m : MonsterData N) {r : Fin (N + 2)}
    {c₁ c₂ : Fin (N + 1)} (h1 : (r, c₁) ∈ m.monsterCells) (h2 : (r, c₂) ∈ m.monsterCells) :
    c₁ = c₂ := by
  rw [mem_monsterCells_iff] at h1 h2
  rcases h1 with ⟨hr1, hm1⟩
  rcases h2 with ⟨hr2, hm2⟩
  dsimp only at hm1 hm2
  rw [← hm1, ← hm2]

private lemma monster_unique_row {N : ℕ} (m : MonsterData N) {r₁ r₂ : Fin (N + 2)}
    {c : Fin (N + 1)} (h1 : (r₁, c) ∈ m.monsterCells) (h2 : (r₂, c) ∈ m.monsterCells) :
    r₁ = r₂ := by
  rw [mem_monsterCells_iff] at h1 h2
  rcases h1 with ⟨hr1, hm1⟩
  rcases h2 with ⟨hr2, hm2⟩
  have hinj := m.injective (hm1.trans hm2.symm)
  exact congrArg Subtype.val hinj

private lemma interior_mem {N : ℕ} {r : Fin (N + 2)} (h1 : 1 ≤ r.1) (h2 : r.1 ≤ N) :
    r ∈ (Set.Icc 1 ⟨N, by omega⟩ : Set (Fin (N + 2))) := by
  refine ⟨?_, h2⟩
  change (1 : Fin (N + 2)).1 ≤ r.1
  have h1val : (1 : Fin (N + 2)).1 = 1 := by simp
  omega

private lemma firstMonster_eq_none_iff {N : ℕ} (p : Path N) (m : MonsterData N) :
    p.firstMonster m = none ↔ ∀ x ∈ p.cells, x ∉ m.monsterCells := by
  classical
  simp only [Path.firstMonster, List.find?_eq_none, decide_eq_true_eq]

private lemma firstMonster_ne_none_of_mem {N : ℕ} (p : Path N) (m : MonsterData N)
    {x : Cell N} (hx : x ∈ p.cells) (hm : x ∈ m.monsterCells) :
    p.firstMonster m ≠ none := by
  intro hnone
  exact (firstMonster_eq_none_iff p m).1 hnone x hx hm

private lemma firstMonster_eq_some_of_idx {N : ℕ} (p : Path N) (m : MonsterData N)
    (t : ℕ) (ht : t < p.cells.length)
    (hbefore : ∀ j, (hj : j < t) → p.cells[j]'(lt_trans hj ht) ∉ m.monsterCells)
    (hat : p.cells[t]'ht ∈ m.monsterCells) :
    p.firstMonster m = some (p.cells[t]'ht) := by
  classical
  unfold Path.firstMonster
  rw [List.find?_eq_some_iff_append]
  refine ⟨by simpa using hat, p.cells.take t, p.cells.drop (t + 1), ?_, ?_⟩
  · have hsplit := List.take_append_drop t p.cells
    have hdrop : p.cells.drop t = p.cells[t]'ht :: p.cells.drop (t + 1) :=
      List.drop_eq_getElem_cons ht
    rw [← hdrop, hsplit]
  · intro y hy
    rw [List.mem_iff_getElem] at hy
    rcases hy with ⟨j, hj, rfl⟩
    have hj_lt : j < t := by rw [List.length_take] at hj; omega
    have hget : (p.cells.take t)[j]'hj = p.cells[j]'(lt_trans hj_lt ht) := List.getElem_take
    rw [hget]
    simpa using hbefore j hj_lt

private lemma firstMonster_some_spec {N : ℕ} (p : Path N) (m : MonsterData N) {x : Cell N}
    (h : p.firstMonster m = some x) :
    ∃ t, ∃ ht : t < p.cells.length,
      p.cells[t]'ht = x ∧ x ∈ m.monsterCells ∧
      ∀ j, (hj : j < t) → p.cells[j]'(lt_trans hj ht) ∉ m.monsterCells := by
  classical
  unfold Path.firstMonster at h
  rw [List.find?_eq_some_iff_append] at h
  rcases h with ⟨hxm, l₁, l₂, hEq, hl₁⟩
  have hxm' : x ∈ m.monsterCells := by simpa using hxm
  have ht : l₁.length < p.cells.length := by rw [hEq]; simp
  refine ⟨l₁.length, ht, ?_, hxm', ?_⟩
  · simp [hEq]
  · intro j hj
    have hget : p.cells[j]'(lt_trans hj ht) = l₁[j]'hj := by
      simp [hEq, List.getElem_append_left hj]
    rw [hget]
    have hmem : l₁[j]'hj ∈ l₁ := List.getElem_mem hj
    simpa using hl₁ _ hmem

private lemma winsIn_mono {N : ℕ} (s : Strategy N) (m : MonsterData N) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (hw : s.WinsIn m k₁) : s.WinsIn m k₂ := by
  induction hk with
  | refl => exact hw
  | step _ ih =>
    rcases ih with ⟨i, hi⟩
    refine ⟨i.castSucc, ?_⟩
    simp [Strategy.play, Fin.snoc_castSucc, hi]

-- Lower bound: no strategy forces a win in 2 attempts (for N ≥ 2).
private lemma exists_first_row_ge {N : ℕ} (p : Path N) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ N + 1) :
    ∃ t, ∃ ht : t < p.cells.length,
      (p.cells[t]'ht).1.1 = r ∧
      (∀ j, (hj : j < t) → (p.cells[j]'(lt_trans hj ht)).1.1 < r) ∧
      ∃ ht' : 0 < t,
        (p.cells[t - 1]'(by omega)).1.1 = r - 1 ∧
        (p.cells[t - 1]'(by omega)).2 = (p.cells[t]'ht).2 := by
  classical
  have hlen : 0 < p.cells.length := List.length_pos_of_ne_nil p.nonempty
  have hex : ∃ t, ∃ ht : t < p.cells.length, r ≤ (p.cells[t]'ht).1.1 := by
    refine ⟨p.cells.length - 1, by omega, ?_⟩
    have hlast := p.last_last_row
    rw [List.getLast_eq_getElem] at hlast
    have hval : (p.cells[p.cells.length - 1]'(by omega)).1.1 = N + 1 := hlast
    omega
  let t := Nat.find hex
  have ht_spec : ∃ ht : t < p.cells.length, r ≤ (p.cells[t]'ht).1.1 := Nat.find_spec hex
  rcases ht_spec with ⟨ht, hge⟩
  have hbefore : ∀ j, (hj : j < t) → (p.cells[j]'(lt_trans hj ht)).1.1 < r := by
    intro j hj
    have hnot := Nat.find_min hex hj
    push_neg at hnot
    exact hnot (lt_trans hj ht)
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    have hhead := p.head_first_row
    rw [List.head_eq_getElem] at hhead
    have hval : (p.cells[t]'ht).1.1 = 0 := by
      simp only [ht0]; rw [hhead]; rfl
    omega
  have hadj : Adjacent (p.cells[t - 1]'(by omega)) (p.cells[t]'ht) := by
    have hch := List.isChain_iff_getElem.1 p.valid_move_seq
    have hstep := hch (t - 1) (by omega)
    have heq : t - 1 + 1 = t := by omega
    simpa [heq] using hstep
  have hprev_lt : (p.cells[t - 1]'(by omega)).1.1 < r := hbefore (t - 1) (by omega)
  unfold Adjacent at hadj
  have hd1 : Nat.dist (p.cells[t - 1]'(by omega)).1.1 (p.cells[t]'ht).1.1 =
      (p.cells[t]'ht).1.1 - (p.cells[t - 1]'(by omega)).1.1 :=
    Nat.dist_eq_sub_of_le (by omega)
  have hr_eq : (p.cells[t]'ht).1.1 = r := by omega
  have hprev_eq : (p.cells[t - 1]'(by omega)).1.1 = r - 1 := by omega
  have hcol_dist : Nat.dist (p.cells[t - 1]'(by omega)).2.1 (p.cells[t]'ht).2.1 = 0 := by omega
  have hcol_eq : (p.cells[t - 1]'(by omega)).2 = (p.cells[t]'ht).2 := by
    ext
    exact Nat.eq_of_dist_eq_zero hcol_dist
  exact ⟨t, ht, hr_eq, hbefore, ht_pos, hprev_eq, hcol_eq⟩

private def monsterWithOne {N : ℕ} (c₁ : Fin (N + 1)) : MonsterData N where
  toFun r := Equiv.swap (0 : Fin (N + 1)) c₁ ⟨r.1.1 - 1, by
    have h2 : r.1.1 ≤ N := r.2.2
    omega⟩
  inj' := by
    intro a b hab
    have h := (Equiv.swap (0 : Fin (N + 1)) c₁).injective hab
    have hv : a.1.1 - 1 = b.1.1 - 1 := congrArg Fin.val h
    have ha1 : (1 : Fin (N + 2)).1 ≤ a.1.1 := a.2.1
    have hb1 : (1 : Fin (N + 2)).1 ≤ b.1.1 := b.2.1
    have h1val : (1 : Fin (N + 2)).1 = 1 := by simp
    ext; omega

private lemma monsterWithOne_row1 {N : ℕ} (hN : 1 ≤ N) (c₁ : Fin (N + 1)) :
    (⟨1, by omega⟩, c₁) ∈ (monsterWithOne c₁).monsterCells := by
  rw [mem_monsterCells_iff]
  refine ⟨interior_mem (by simp) (by simpa using hN), ?_⟩
  simp [monsterWithOne]

private def monsterWithTwo {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ : Fin (N + 1)) : MonsterData N :=
  let e1 := Equiv.swap (0 : Fin (N + 1)) c₁
  let e2 := Equiv.swap (⟨1, by omega⟩ : Fin (N + 1)) (e1.symm c₂)
  let e := e2.trans e1
  { toFun := fun r => e ⟨r.1.1 - 1, by have h2 : r.1.1 ≤ N := r.2.2; omega⟩
    inj' := by
      intro a b hab
      have h := e.injective hab
      have hv : a.1.1 - 1 = b.1.1 - 1 := congrArg Fin.val h
      have ha1 : (1 : Fin (N + 2)).1 ≤ a.1.1 := a.2.1
      have hb1 : (1 : Fin (N + 2)).1 ≤ b.1.1 := b.2.1
      have h1val : (1 : Fin (N + 2)).1 = 1 := by simp
      ext; omega }

private lemma monsterWithTwo_row1 {N : ℕ} (hN : 2 ≤ N) {c₁ c₂ : Fin (N + 1)} (hne : c₂ ≠ c₁) :
    (⟨1, by omega⟩, c₁) ∈ (monsterWithTwo hN c₁ c₂).monsterCells := by
  rw [mem_monsterCells_iff]
  refine ⟨interior_mem (by simp) (by simp; omega), ?_⟩
  simp only [monsterWithTwo, Function.Embedding.coeFn_mk, Equiv.trans_apply]
  have h0ne1 : (0 : Fin (N + 1)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have h0ne2 : (0 : Fin (N + 1)) ≠ (Equiv.swap (0 : Fin (N + 1)) c₁).symm c₂ := by
    intro h
    have h' := congrArg (Equiv.swap (0 : Fin (N + 1)) c₁) h
    simp only [Equiv.apply_symm_apply, Equiv.swap_apply_left] at h'
    exact hne h'.symm
  have hzero : (⟨(1 : ℕ) - 1, by omega⟩ : Fin (N + 1)) = 0 := by ext; simp
  rw [hzero, Equiv.swap_apply_of_ne_of_ne h0ne1 h0ne2, Equiv.swap_apply_left]

private lemma monsterWithTwo_row2 {N : ℕ} (hN : 2 ≤ N) (c₁ c₂ : Fin (N + 1)) :
    (⟨2, by omega⟩, c₂) ∈ (monsterWithTwo hN c₁ c₂).monsterCells := by
  rw [mem_monsterCells_iff]
  refine ⟨interior_mem (by simp) (by simp; omega), ?_⟩
  simp only [monsterWithTwo, Function.Embedding.coeFn_mk, Equiv.trans_apply]
  have hone : (⟨(2 : ℕ) - 1, by omega⟩ : Fin (N + 1)) = ⟨1, by omega⟩ := by ext; simp
  rw [hone, Equiv.swap_apply_left, Equiv.apply_symm_apply]

private lemma not_forcesWinIn_two {N : ℕ} (hN : 2 ≤ N) (s : Strategy N) :
    ¬ s.ForcesWinIn 2 := by
  intro hwin
  let p1 := s Fin.elim0
  rcases exists_first_row_ge p1 1 (by omega) (by omega) with
    ⟨t1, ht1, hr1, hbef1, _, _, _⟩
  let c1 : Fin (N + 1) := (p1.cells[t1]'ht1).2
  have hp1_cell : p1.cells[t1]'ht1 = (⟨1, by omega⟩, c1) := by
    ext
    · exact hr1
    · rfl
  have hp1_first : ∀ m : MonsterData N,
      (⟨1, by omega⟩, c1) ∈ m.monsterCells →
      p1.firstMonster m = some (⟨1, by omega⟩, c1) := by
    intro m hm
    have h := firstMonster_eq_some_of_idx p1 m t1 ht1
      (fun j hj => not_mem_monsterCells_of_row_zero m (by have := hbef1 j hj; omega))
      (by rw [hp1_cell]; exact hm)
    rw [hp1_cell] at h
    exact h
  let hist1 : Fin 1 → Option (Cell N) := Fin.snoc Fin.elim0 (some (⟨1, by omega⟩, c1))
  let p2 := s hist1
  have hplay2 : ∀ m : MonsterData N,
      (⟨1, by omega⟩, c1) ∈ m.monsterCells →
      p2.firstMonster m ≠ none → ¬ s.WinsIn m 2 := by
    intro m hm1 hp2ne hwm
    have hplay1 : s.play m 1 = hist1 := by
      simp only [Strategy.play, hist1]
      rw [hp1_first m hm1]
    rcases hwm with ⟨i, hi⟩
    have hi' : (Fin.snoc (α := fun _ => Option (Cell N)) hist1 (p2.firstMonster m)) i = none := by
      rw [Strategy.play, hplay1] at hi
      exact hi
    fin_cases i
    · simp [hist1, Fin.snoc] at hi'
    · simp [Fin.snoc] at hi'
      exact hp2ne hi'
  by_cases hmem : (⟨1, by omega⟩, c1) ∈ p2.cells
  · let m := monsterWithOne c1
    have hm1 : (⟨1, by omega⟩, c1) ∈ m.monsterCells := monsterWithOne_row1 (by omega) c1
    exact hplay2 m hm1 (firstMonster_ne_none_of_mem p2 m hmem hm1) (hwin m)
  · rcases exists_first_row_ge p2 2 (by omega) (by omega) with
      ⟨t2, ht2, hr2, _, ht2pos, hprev_r, hprev_c⟩
    let c2 : Fin (N + 1) := (p2.cells[t2]'ht2).2
    have hne : c2 ≠ c1 := by
      intro heq
      have hprev_eq : p2.cells[t2 - 1]'(by omega) = (⟨1, by omega⟩, c1) :=
        Prod.ext (Fin.ext hprev_r) (hprev_c.trans heq)
      exact hmem (hprev_eq ▸ List.getElem_mem (by omega))
    let m := monsterWithTwo hN c1 c2
    have hm1 : (⟨1, by omega⟩, c1) ∈ m.monsterCells := monsterWithTwo_row1 hN hne
    have hm2 : (⟨2, by omega⟩, c2) ∈ m.monsterCells := monsterWithTwo_row2 hN c1 c2
    have hmem2 : (⟨2, by omega⟩, c2) ∈ p2.cells := by
      have hcell2 : p2.cells[t2]'ht2 = (⟨2, by omega⟩, c2) := by
        ext
        · exact hr2
        · rfl
      exact hcell2 ▸ List.getElem_mem ht2
    exact hplay2 m hm1 (firstMonster_ne_none_of_mem p2 m hmem2 hm2) (hwin m)

-- Path builder from `Fin L → Cell N`.
private def mkPathOfFn {N L : ℕ} (hL : 0 < L) (f : Fin L → Cell N)
    (h0 : (f ⟨0, hL⟩).1 = 0)
    (hlast : (f ⟨L - 1, by omega⟩).1 = N + 1)
    (hadj : ∀ i : ℕ, (hi : i + 1 < L) → Adjacent (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    Path N where
  cells := List.ofFn f
  nonempty := by simp [List.ofFn_eq_nil_iff]; omega
  head_first_row := by
    rw [List.head_eq_getElem]
    simpa using h0
  last_last_row := by
    rw [List.getLast_eq_getElem]
    simpa using hlast
  valid_move_seq := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_ofFn] at hi
    simpa using hadj i hi

-- Horizontal reflection for symmetric Case 3 (c₁ = N).
private def mirrorCell {N : ℕ} (x : Cell N) : Cell N :=
  (x.1, ⟨N - x.2.1, by omega⟩)

private lemma mirrorCell_invol {N : ℕ} (x : Cell N) : mirrorCell (mirrorCell x) = x := by
  ext <;> simp [mirrorCell]; omega

private lemma adjacent_mirror {N : ℕ} {x y : Cell N} (h : Adjacent x y) :
    Adjacent (mirrorCell x) (mirrorCell y) := by
  unfold Adjacent mirrorCell at *
  have hdist : Nat.dist (N - x.2.1) (N - y.2.1) = Nat.dist x.2.1 y.2.1 := by
    rw [Nat.dist, Nat.dist]; omega
  simpa [hdist] using h

private def Path.mirror {N : ℕ} (p : Path N) : Path N where
  cells := p.cells.map mirrorCell
  nonempty := by simp [p.nonempty]
  head_first_row := by
    rw [List.head_map]
    exact p.head_first_row
  last_last_row := by
    rw [List.getLast_map]
    exact p.last_last_row
  valid_move_seq := by
    rw [List.isChain_map]
    exact List.IsChain.imp (fun _ _ h => adjacent_mirror h) p.valid_move_seq

private def MonsterData.mirror {N : ℕ} (m : MonsterData N) : MonsterData N where
  toFun r := ⟨N - (m r).1, by omega⟩
  inj' := by
    intro a b hab
    have hv : N - (m a).1 = N - (m b).1 := congrArg Fin.val hab
    have hEq : m a = m b := by ext; omega
    exact m.injective hEq

private lemma mirrorCell_mem_monsterCells_iff {N : ℕ} (m : MonsterData N) (x : Cell N) :
    mirrorCell x ∈ m.monsterCells ↔ x ∈ m.mirror.monsterCells := by
  simp only [mem_monsterCells_iff, mirrorCell, MonsterData.mirror, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨h, hm⟩
    refine ⟨h, ?_⟩
    have hv : (m ⟨x.1, h⟩).1 = N - x.2.1 := congrArg Fin.val hm
    ext; dsimp; omega
  · rintro ⟨h, hm⟩
    refine ⟨h, ?_⟩
    have hv : N - (m ⟨x.1, h⟩).1 = x.2.1 := congrArg Fin.val hm
    ext; dsimp; omega

private lemma firstMonster_mirror {N : ℕ} (p : Path N) (m : MonsterData N) :
    p.mirror.firstMonster m = (p.firstMonster m.mirror).map mirrorCell := by
  classical
  simp only [Path.firstMonster, Path.mirror, List.find?_map]
  have hfn : (fun x : Cell N => decide (mirrorCell x ∈ m.monsterCells)) =
      (fun x : Cell N => decide (x ∈ m.mirror.monsterCells)) := by
    funext x
    simp [mirrorCell_mem_monsterCells_iff]
  simp only [Function.comp_def, hfn]

-- Attempt 1: scan all of row 1 from left to right, then straight down col N.
private def pathRow1 (N : ℕ) : Path N :=
  mkPathOfFn (L := 2 * N + 2) (by omega)
    (fun i =>
      if h0 : i.1 = 0 then (⟨0, by omega⟩, ⟨0, by omega⟩)
      else if h1 : i.1 ≤ N + 1 then (⟨1, by omega⟩, ⟨i.1 - 1, by omega⟩)
      else (⟨i.1 - N, by omega⟩, ⟨N, by omega⟩))
    (by simp)
    (by
      by_cases hN0 : N = 0
      · subst hN0; decide
      · have hne0 : ¬ (2 * N + 2 - 1 = 0) := by omega
        have hle : ¬ (2 * N + 2 - 1 ≤ N + 1) := by omega
        simp only [hne0, hle, ↓reduceDIte]
        omega)
    (by
      intro i hi
      unfold Adjacent
      dsimp only
      by_cases h0 : i = 0
      · subst h0
        have h10 : ¬ ((1 : ℕ) = 0) := by omega
        have h11 : (1 : ℕ) ≤ N + 1 := by omega
        simp only [↓reduceDIte, h10, h11, Nat.dist]
      · have h10 : ¬ (i + 1 = 0) := by omega
        by_cases h11 : i + 1 ≤ N + 1
        · have h01 : i ≤ N + 1 := by omega
          simp only [h0, h10, h01, h11, ↓reduceDIte, Nat.dist]; omega
        · by_cases h01 : i ≤ N + 1
          · simp only [h0, h10, h01, h11, ↓reduceDIte, Nat.dist]; omega
          · simp only [h0, h10, h01, h11, ↓reduceDIte, Nat.dist]; omega)

private lemma pathRow1_firstMonster (N : ℕ) (hN : 1 ≤ N) (m : MonsterData N) :
    ∃ c1 : Fin (N + 1),
      (pathRow1 N).firstMonster m = some (⟨1, by omega⟩, c1) ∧
      (⟨1, by omega⟩, c1) ∈ m.monsterCells := by
  let r1 : InteriorRow N := ⟨⟨1, by omega⟩, interior_mem (by simp) (by simpa using hN)⟩
  let c1 : Fin (N + 1) := m r1
  have hm1 : (⟨1, by omega⟩, c1) ∈ m.monsterCells := by
    rw [mem_monsterCells_iff]
    exact ⟨r1.2, rfl⟩
  refine ⟨c1, ?_, hm1⟩
  have ht : c1.1 + 1 < (pathRow1 N).cells.length := by
    simp [pathRow1, mkPathOfFn]; omega
  have hcell : (pathRow1 N).cells[c1.1 + 1]'ht = (⟨1, by omega⟩, c1) := by
    simp only [pathRow1, mkPathOfFn, List.getElem_ofFn]
    have h0 : ¬ (c1.1 + 1 = 0) := by omega
    have h1 : c1.1 + 1 ≤ N + 1 := by omega
    simp only [h0, h1, ↓reduceDIte]
    ext <;> simp
  have hres := firstMonster_eq_some_of_idx (pathRow1 N) m (c1.1 + 1) ht ?_ (by rw [hcell]; exact hm1)
  · rw [hcell] at hres; exact hres
  · intro j hj
    simp only [pathRow1, mkPathOfFn, List.getElem_ofFn]
    split_ifs with h0 h1
    · exact not_mem_monsterCells_of_row_zero m rfl
    · intro hmj
      have heq := monster_unique_col m hmj hm1
      have hv := congrArg Fin.val heq
      dsimp at hv
      omega
    · omega

-- Case 1: interior column 0 < c1 < N.
private def pathBypassLeft {N : ℕ} (c1 : Fin (N + 1)) (hc : 0 < c1.1) : Path N :=
  mkPathOfFn (L := N + 3) (by omega)
    (fun i =>
      if h0 : i.1 = 0 then (⟨0, by omega⟩, ⟨c1.1 - 1, by omega⟩)
      else if h1 : i.1 = 1 then (⟨1, by omega⟩, ⟨c1.1 - 1, by omega⟩)
      else if h2 : i.1 = 2 then (⟨2, by omega⟩, ⟨c1.1 - 1, by omega⟩)
      else (⟨i.1 - 1, by omega⟩, c1))
    (by simp)
    (by
      have h0 : ¬ (N + 3 - 1 = 0) := by omega
      have h1 : ¬ (N + 3 - 1 = 1) := by omega
      have h2 : ¬ (N + 3 - 1 = 2) := by omega
      simp only [h0, h1, h2, ↓reduceDIte]
      simp)
    (by
      intro i hi
      unfold Adjacent
      dsimp only
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | hi3
      · simp [Nat.dist]
      · simp [Nat.dist]
      · simp [Nat.dist]; omega
      · have h0 : ¬ (i = 0) := by omega
        have h1 : ¬ (i = 1) := by omega
        have h2 : ¬ (i = 2) := by omega
        have h10 : ¬ (i + 1 = 0) := by omega
        have h11 : ¬ (i + 1 = 1) := by omega
        have h12 : ¬ (i + 1 = 2) := by omega
        simp only [h0, h1, h2, h10, h11, h12, ↓reduceDIte, Nat.dist]; omega)

private def pathBypassRight {N : ℕ} (c1 : Fin (N + 1)) (hc : c1.1 < N) : Path N :=
  mkPathOfFn (L := N + 3) (by omega)
    (fun i =>
      if h0 : i.1 = 0 then (⟨0, by omega⟩, ⟨c1.1 + 1, by omega⟩)
      else if h1 : i.1 = 1 then (⟨1, by omega⟩, ⟨c1.1 + 1, by omega⟩)
      else if h2 : i.1 = 2 then (⟨2, by omega⟩, ⟨c1.1 + 1, by omega⟩)
      else (⟨i.1 - 1, by omega⟩, c1))
    (by simp)
    (by
      have h0 : ¬ (N + 3 - 1 = 0) := by omega
      have h1 : ¬ (N + 3 - 1 = 1) := by omega
      have h2 : ¬ (N + 3 - 1 = 2) := by omega
      simp only [h0, h1, h2, ↓reduceDIte]
      simp)
    (by
      intro i hi
      unfold Adjacent
      dsimp only
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | hi3
      · simp [Nat.dist]
      · simp [Nat.dist]
      · simp [Nat.dist]
      · have h0 : ¬ (i = 0) := by omega
        have h1 : ¬ (i = 1) := by omega
        have h2 : ¬ (i = 2) := by omega
        have h10 : ¬ (i + 1 = 0) := by omega
        have h11 : ¬ (i + 1 = 1) := by omega
        have h12 : ¬ (i + 1 = 2) := by omega
        simp only [h0, h1, h2, h10, h11, h12, ↓reduceDIte, Nat.dist]; omega)

private lemma bypass_wins {N : ℕ} (hN : 2 ≤ N) (m : MonsterData N)
    (c1 : Fin (N + 1)) (hlo : 0 < c1.1) (hhi : c1.1 < N)
    (hm1 : (⟨1, by omega⟩, c1) ∈ m.monsterCells) :
    (pathBypassLeft c1 hlo).firstMonster m = none ∨
    (pathBypassRight c1 hhi).firstMonster m = none := by
  by_cases h2 : (pathBypassLeft c1 hlo).firstMonster m = none
  · exact Or.inl h2
  · right
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h2
    rcases firstMonster_some_spec (pathBypassLeft c1 hlo) m hx with ⟨t, ht, hcell, hxm, _⟩
    have hx_eq : x = (⟨2, by omega⟩, ⟨c1.1 - 1, by omega⟩) := by
      simp only [pathBypassLeft, mkPathOfFn, List.getElem_ofFn] at hcell
      split_ifs at hcell with h0 h1 h2'
      · exfalso; rw [← hcell] at hxm; exact not_mem_monsterCells_of_row_zero m rfl hxm
      · exfalso; rw [← hcell] at hxm
        have heq := monster_unique_col m hxm hm1
        have hv : c1.1 - 1 = c1.1 := congrArg Fin.val heq
        omega
      · exact hcell.symm
      · exfalso; rw [← hcell] at hxm
        have heq := monster_unique_row m hxm hm1
        have hv : t - 1 = 1 := congrArg Fin.val heq
        omega
    have hm2 : (⟨2, by omega⟩, ⟨c1.1 - 1, by omega⟩) ∈ m.monsterCells := hx_eq ▸ hxm
    rw [firstMonster_eq_none_iff]
    intro y hy hym
    simp only [pathBypassRight, mkPathOfFn, List.mem_ofFn] at hy
    rcases hy with ⟨i, rfl⟩
    split_ifs at hym with h0 h1 h2'
    · exact not_mem_monsterCells_of_row_zero m rfl hym
    · have heq := monster_unique_col m hym hm1
      have hv : c1.1 + 1 = c1.1 := congrArg Fin.val heq
      omega
    · have heq := monster_unique_col m hym hm2
      have hv : c1.1 + 1 = c1.1 - 1 := congrArg Fin.val heq
      omega
    · have heq := monster_unique_row m hym hm1
      have hv : i.1 - 1 = 1 := congrArg Fin.val heq
      omega

-- Case 2: c1 = 0, staircase Attempt 2 and left-hook Attempt 3.
private def stairCell (N : ℕ) (hN : 1 ≤ N) (t : ℕ) (ht : t < 2 * N + 1) : Cell N :=
  if h0 : t = 0 then (⟨0, by omega⟩, ⟨1, by omega⟩)
  else if hlast : t = 2 * N then (⟨N + 1, by omega⟩, ⟨N, by omega⟩)
  else (⟨(t + 1) / 2, by omega⟩, ⟨t / 2 + 1, by omega⟩)

private lemma adjacent_stairCell (N : ℕ) (hN : 1 ≤ N) (i : ℕ) (hi : i + 1 < 2 * N + 1) :
    Adjacent (stairCell N hN i (by omega)) (stairCell N hN (i + 1) hi) := by
  unfold Adjacent stairCell
  by_cases h0 : i = 0
  · subst h0
    have h10 : ¬ ((1 : ℕ) = 0) := by omega
    have h1l : ¬ ((1 : ℕ) = 2 * N) := by omega
    simp only [↓reduceDIte, h10, h1l, Nat.dist]
  · have h10 : ¬ (i + 1 = 0) := by omega
    have hil : ¬ (i = 2 * N) := by omega
    by_cases h1l : i + 1 = 2 * N
    · rw [dif_neg h0, dif_neg hil, dif_neg h10, dif_pos h1l]
      simp only [Nat.dist]
      omega
    · rw [dif_neg h0, dif_neg hil, dif_neg h10, dif_neg h1l]
      simp only [Nat.dist]
      omega

private def pathStairRight (N : ℕ) (hN : 1 ≤ N) : Path N :=
  mkPathOfFn (L := 2 * N + 1) (by omega)
    (fun i => stairCell N hN i.1 i.2)
    (by simp [stairCell])
    (by
      have hlast : 2 * N + 1 - 1 = 2 * N := by omega
      have hne0 : ¬ (2 * N = 0) := by omega
      simp [stairCell, hlast, hne0])
    (fun i hi => adjacent_stairCell N hN i hi)

private def pathLeftHook (N : ℕ) (hN : 1 ≤ N) (r : ℕ) (hr1 : 2 ≤ r) (hr2 : r ≤ N) : Path N :=
  mkPathOfFn (L := 2 * r - 1 + N) (by omega)
    (fun i =>
      if hpre : i.1 ≤ 2 * r - 3 then stairCell N hN i.1 (by omega)
      else if hrow : i.1 ≤ 3 * r - 3 then (⟨r, by omega⟩, ⟨3 * r - 3 - i.1, by omega⟩)
      else (⟨i.1 - (2 * r - 3), by omega⟩, ⟨0, by omega⟩))
    (by
      have hle : 0 ≤ 2 * r - 3 := by omega
      simp [hle, stairCell])
    (by
      have h1 : ¬ (2 * r - 1 + N - 1 ≤ 2 * r - 3) := by omega
      have h2 : ¬ (2 * r - 1 + N - 1 ≤ 3 * r - 3) := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hsub : 2 * r - 1 + N - 1 - (2 * r - 3) = N + 1 := by omega
      simp [hsub])
    (by
      intro i hi
      dsimp only
      by_cases h1 : i + 1 ≤ 2 * r - 3
      · have h0 : i ≤ 2 * r - 3 := by omega
        simp only [h0, h1, ↓reduceDIte]
        exact adjacent_stairCell N hN i (by omega)
      · by_cases h0 : i ≤ 2 * r - 3
        · have hrow1 : i + 1 ≤ 3 * r - 3 := by omega
          simp only [h0, h1, hrow1, ↓reduceDIte]
          have hi_eq : i = 2 * r - 3 := by omega
          have hne0 : ¬ (i = 0) := by omega
          have hnel : ¬ (i = 2 * N) := by omega
          unfold Adjacent stairCell
          simp only [hne0, hnel, ↓reduceDIte, Nat.dist]
          omega
        · by_cases hrow1 : i + 1 ≤ 3 * r - 3
          · have hrow0 : i ≤ 3 * r - 3 := by omega
            simp only [h0, h1, hrow0, hrow1, ↓reduceDIte]
            unfold Adjacent; simp only [Nat.dist]; omega
          · by_cases hrow0 : i ≤ 3 * r - 3
            · simp only [h0, h1, hrow0, hrow1, ↓reduceDIte]
              unfold Adjacent; simp only [Nat.dist]; omega
            · simp only [h0, h1, hrow0, hrow1, ↓reduceDIte]
              unfold Adjacent; simp only [Nat.dist]; omega)

private lemma stair_hit_bounds {N : ℕ} (hN : 2 ≤ N) (m : MonsterData N)
    (hm1 : (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ m.monsterCells)
    {x : Cell N} (hx : (pathStairRight N (by omega)).firstMonster m = some x) :
    2 ≤ x.1.1 ∧ x.1.1 ≤ N ∧ x.1.1 ≤ x.2.1 ∧
      ∀ j, (hj : j ≤ 2 * x.1.1 - 3) → stairCell N (by omega) j (by omega) ∉ m.monsterCells := by
  rcases firstMonster_some_spec (pathStairRight N (by omega)) m hx with
    ⟨t, ht, hcell, hxm, hbef⟩
  have hlen : (pathStairRight N (by omega)).cells.length = 2 * N + 1 := by
    simp [pathStairRight, mkPathOfFn]
  have ht' : t < 2 * N + 1 := hlen ▸ ht
  have hcell' : stairCell N (by omega) t ht' = x := by
    simp only [pathStairRight, mkPathOfFn, List.getElem_ofFn] at hcell
    exact hcell
  have ht0 : t ≠ 0 := by
    intro h0; subst h0
    rw [← hcell'] at hxm
    exact not_mem_monsterCells_of_row_zero m (by simp [stairCell]) hxm
  have htlast : t ≠ 2 * N := by
    intro hlast; subst hlast
    rw [← hcell'] at hxm
    have hne0 : 2 * N ≠ 0 := by omega
    exact not_mem_monsterCells_of_row_last m (by simp [stairCell, hne0]) hxm
  have hx1 : x.1.1 = (t + 1) / 2 := by
    rw [← hcell']; simp [stairCell, ht0, htlast]
  have hx2 : x.2.1 = t / 2 + 1 := by
    rw [← hcell']; simp [stairCell, ht0, htlast]
  have hge2 : 2 ≤ x.1.1 := by
    by_contra hlt
    have hr1 : x.1 = ⟨1, by omega⟩ := Fin.ext (by change x.1.1 = 1; omega)
    have hxm' : (⟨1, by omega⟩, x.2) ∈ m.monsterCells := by rwa [← hr1]
    have hc0 := monster_unique_col m hxm' hm1
    have hv : x.2.1 = 0 := congrArg Fin.val hc0
    omega
  refine ⟨hge2, by omega, by omega, ?_⟩
  intro j hj
  have hjt : j < t := by omega
  have hno := hbef j hjt
  simp only [pathStairRight, mkPathOfFn, List.getElem_ofFn] at hno
  exact hno

private lemma leftHook_wins {N : ℕ} (hN : 2 ≤ N) (m : MonsterData N)
    (hm1 : (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ m.monsterCells)
    {x : Cell N} (hx : (pathStairRight N (by omega)).firstMonster m = some x) :
    (pathLeftHook N (by omega) x.1.1
      (stair_hit_bounds hN m hm1 hx).1
      (stair_hit_bounds hN m hm1 hx).2.1).firstMonster m = none := by
  have hb := stair_hit_bounds hN m hm1 hx
  rcases firstMonster_some_spec (pathStairRight N (by omega)) m hx with ⟨_, _, _, hxm, _⟩
  rw [firstMonster_eq_none_iff]
  intro y hy hym
  simp only [pathLeftHook, mkPathOfFn, List.mem_ofFn] at hy
  rcases hy with ⟨i, rfl⟩
  split_ifs at hym with hpre hrow
  · exact hb.2.2.2 i.1 hpre hym
  · have hxm' : (⟨x.1.1, by omega⟩, x.2) ∈ m.monsterCells := hxm
    have heq := monster_unique_col m hym hxm'
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  · have heq := monster_unique_row m hym hm1
    have hv : i.1 - (2 * x.1.1 - 3) = 1 := congrArg Fin.val heq
    omega

-- Assemble the winning 3-attempt strategy for any N ≥ 2.
private def winStrategy (N : ℕ) (hN : 2 ≤ N) : Strategy N :=
  fun {k} hist =>
    match k with
    | 0 => pathRow1 N
    | 1 =>
      match hist ⟨0, by omega⟩ with
      | some (_, c1) =>
        if h0 : c1.1 = 0 then pathStairRight N (by omega)
        else if hhi : c1.1 < N then pathBypassLeft c1 (by omega)
        else (pathStairRight N (by omega)).mirror
      | none => pathRow1 N
    | _ + 2 =>
      match hist ⟨0, by omega⟩, hist ⟨1, by omega⟩ with
      | some (_, c1), some x2 =>
        if h0 : c1.1 = 0 then
          if hr : 2 ≤ x2.1.1 ∧ x2.1.1 ≤ N then
            pathLeftHook N (by omega) x2.1.1 hr.1 hr.2
          else pathRow1 N
        else if hhi : c1.1 < N then
          pathBypassRight c1 hhi
        else
          if hr : 2 ≤ x2.1.1 ∧ x2.1.1 ≤ N then
            (pathLeftHook N (by omega) x2.1.1 hr.1 hr.2).mirror
          else pathRow1 N
      | _, _ => pathRow1 N

private lemma winStrategy_forcesWinIn_three (N : ℕ) (hN : 2 ≤ N) :
    (winStrategy N hN).ForcesWinIn 3 := by
  intro m
  rcases pathRow1_firstMonster N (by omega) m with ⟨c1, hp1, hm1⟩
  have hplay1 : (winStrategy N hN).play m 1 =
      Fin.snoc Fin.elim0 (some (⟨1, by omega⟩, c1)) := by
    simp only [Strategy.play, winStrategy, hp1]
  have h0val : (winStrategy N hN).play m 1 ⟨0, by omega⟩ = some (⟨1, by omega⟩, c1) := by
    rw [hplay1]; simp [Fin.snoc]
  let p2 := winStrategy N hN ((winStrategy N hN).play m 1)
  have hplay2 : (winStrategy N hN).play m 2 =
      Fin.snoc ((winStrategy N hN).play m 1) (p2.firstMonster m) := rfl
  by_cases hp2none : p2.firstMonster m = none
  · refine ⟨⟨1, by omega⟩, ?_⟩
    simp only [Strategy.play, Fin.snoc]
    simpa [p2] using hp2none
  · obtain ⟨x2, hx2⟩ := Option.ne_none_iff_exists'.1 hp2none
    have h2_0 : (winStrategy N hN).play m 2 ⟨0, by omega⟩ = some (⟨1, by omega⟩, c1) := by
      rw [hplay2]; simp only [Fin.snoc, Nat.zero_lt_one, ↓reduceDIte, cast_eq]; exact h0val
    have h2_1 : (winStrategy N hN).play m 2 ⟨1, by omega⟩ = some x2 := by
      rw [hplay2]; simp only [Fin.snoc, lt_irrefl, ↓reduceDIte, cast_eq]; exact hx2
    refine ⟨(⟨2, by omega⟩ : Fin 3), ?_⟩
    show (winStrategy N hN).play m 3 ⟨2, by omega⟩ = none
    rw [Strategy.play]
    simp only [Fin.snoc, lt_irrefl, ↓reduceDIte, cast_eq]
    have hp3 : winStrategy N hN ((winStrategy N hN).play m 2) =
        if h0 : c1.1 = 0 then
          if hr : 2 ≤ x2.1.1 ∧ x2.1.1 ≤ N then
            pathLeftHook N (by omega) x2.1.1 hr.1 hr.2
          else pathRow1 N
        else if hhi : c1.1 < N then
          pathBypassRight c1 hhi
        else
          if hr : 2 ≤ x2.1.1 ∧ x2.1.1 ≤ N then
            (pathLeftHook N (by omega) x2.1.1 hr.1 hr.2).mirror
          else pathRow1 N := by
      simp only [winStrategy, h2_0, h2_1]
    rw [hp3]
    by_cases h0 : c1.1 = 0
    · have hc1 : c1 = ⟨0, by omega⟩ := by ext; exact h0
      have hm1' : (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ m.monsterCells := hc1 ▸ hm1
      have hp2_eq : p2 = pathStairRight N (by omega) := by
        simp only [p2, winStrategy, h0val, h0, ↓reduceDIte]
      have hx2' : (pathStairRight N (by omega)).firstMonster m = some x2 := hp2_eq ▸ hx2
      have hb := stair_hit_bounds hN m hm1' hx2'
      have hr : 2 ≤ x2.1.1 ∧ x2.1.1 ≤ N := ⟨hb.1, hb.2.1⟩
      simp only [h0, hr, ↓reduceDIte]
      exact leftHook_wins hN m hm1' hx2'
    · by_cases hhi : c1.1 < N
      · have hp2_eq : p2 = pathBypassLeft c1 (by omega) := by
          simp only [p2, winStrategy, h0val, h0, hhi, ↓reduceDIte]
        have hnone_or := bypass_wins hN m c1 (by omega) hhi hm1
        rcases hnone_or with hleft | hright
        · exfalso; exact hp2none (hp2_eq ▸ hleft)
        · simp only [h0, hhi, ↓reduceDIte]
          exact hright
      · have hc1N : c1 = ⟨N, by omega⟩ := by ext; dsimp; omega
        have hm1' : (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ m.mirror.monsterCells := by
          rw [← mirrorCell_mem_monsterCells_iff]
          have hmcell : mirrorCell (⟨1, by omega⟩, (⟨0, by omega⟩ : Fin (N + 1))) =
              (⟨1, by omega⟩, c1) := by
            ext
            · rfl
            · simp [mirrorCell, hc1N]
          rw [hmcell]
          exact hm1
        have hp2_eq : p2 = (pathStairRight N (by omega)).mirror := by
          simp only [p2, winStrategy, h0val, h0, hhi, ↓reduceDIte]
        have hx2_mir : (pathStairRight N (by omega)).firstMonster m.mirror = some (mirrorCell x2) := by
          have h1 : ((pathStairRight N (by omega)).firstMonster m.mirror).map mirrorCell = some x2 := by
            rw [← firstMonster_mirror, ← hp2_eq, hx2]
          cases hopt : (pathStairRight N (by omega)).firstMonster m.mirror with
          | none => simp [hopt] at h1
          | some y =>
            simp only [hopt, Option.map_some, Option.some.injEq] at h1
            subst h1
            rw [mirrorCell_invol]
        have hb := stair_hit_bounds hN m.mirror hm1' hx2_mir
        have hr : 2 ≤ x2.1.1 ∧ x2.1.1 ≤ N := ⟨by simpa [mirrorCell] using hb.1, by simpa [mirrorCell] using hb.2.1⟩
        simp only [h0, hhi, hr, and_self, ↓reduceDIte]
        rw [firstMonster_mirror]
        have hwin_mir := leftHook_wins hN m.mirror hm1' hx2_mir
        have hrow_eq : (mirrorCell x2).1.1 = x2.1.1 := rfl
        simp only [hrow_eq] at hwin_mir
        rw [hwin_mir]
        rfl

end ProofHelpers

theorem imo_2024_p5 : IsLeast {k | ∃ s : Strategy 2022, s.ForcesWinIn k} ((3) : ℕ ) := by
  refine ⟨⟨winStrategy 2022 (by omega), winStrategy_forcesWinIn_three 2022 (by omega)⟩, ?_⟩
  intro k hk
  rcases hk with ⟨s, hs⟩
  by_contra hlt
  have hle : k ≤ 2 := by omega
  have h2 : s.ForcesWinIn 2 := fun m => winsIn_mono s m hle (hs m)
  exact not_forcesWinIn_two (by omega) s h2

end Imo_2024_p5

export Imo_2024_p5 (Cell InteriorRow MonsterData Adjacent Path Strategy imo_2024_p5)
