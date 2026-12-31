import Mathlib

abbrev sortedList (n : ℕ) := (List.range (2 * n))|>.map
  (fun i ↦ if i < n then 0 else 1)
def checkList (k : ℕ) : List ℕ → ℕ × ℕ := fun L ↦ Id.run do
  let mut i0 := k - 1
  let mut i1 := k - 1
  for i in [k : L.length] do
    if L[i]! = L[k-1]! then
      i1 := i1 + 1
    else break
  for j in [1 : k] do
    if L[k-1-j]! = L[k-1]! then
      i0 := i0 - 1
    else break
  return (i0, i1)
abbrev action (k : ℕ) : List ℕ → List ℕ := fun L ↦
  (List.range ((checkList k L).2 - (checkList k L).1 + 1)).map (fun _ ↦ L[k-1]!) ++
  (List.range (checkList k L).1).map (fun i ↦ L[i]!) ++
  (List.range (L.length - (checkList k L).2 - 1)).map (fun i ↦ L[i + (checkList k L).2 + 1]!)
abbrev pown (k m : ℕ) : List ℕ → List ℕ := fun L ↦ Id.run do
  let mut L' := L
  for _ in [0 : m] do
    L' := action k L'
  return L'
abbrev checkLeft (n : ℕ) : List ℕ → Bool := fun L ↦ Id.run do
  for i in [0 : n] do
    if L[i]! ≠ L[0]! then
      return false
    else continue
  return true
def initial (n : ℕ) : Finset (List ℕ) := (List.replicate n 0 ++ List.replicate n 1).permutations.toFinset

namespace Imo2022P1Proof

-- Step 1: Characterize the imperative `Id.run do` helpers (`pown`, `checkLeft`, `checkList`, `action`).

private lemma forIn_yield_iter {α β : Type*} (xs : List α) (f : β → β) (x : β) :
    (forIn (m := Id) xs x fun _ r => pure (ForInStep.yield (f r))).run = f^[xs.length] x := by
  induction xs generalizing x with
  | nil => rfl
  | cons _ xs ih =>
    simp only [List.forIn_cons, Id.run_bind, Id.run_pure, List.length_cons,
      Function.iterate_succ_apply]
    exact ih (f x)

private lemma pown_eq_iterate (k m : ℕ) (L : List ℕ) :
    pown k m L = (action k)^[m] L := by
  unfold pown
  simp only [Id.run_bind, Id.run_pure, Std.Range.forIn_eq_forIn_range', Std.Range.size]
  have h := forIn_yield_iter (List.range' 0 ((m - 0 + 1 - 1) / 1) 1) (action k) L
  simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.length_range'] at h ⊢
  exact h

private lemma forIn_checkLeft_aux (xs : List ℕ) (L : List ℕ) :
    ((do
      let r ← forIn (m := Id) xs (⟨none, PUnit.unit⟩ : MProd (Option Bool) PUnit) fun i _ =>
        if L[i]! ≠ L[0]! then pure (ForInStep.done ⟨some false, PUnit.unit⟩)
        else pure (ForInStep.yield ⟨none, PUnit.unit⟩)
      match r.fst with
      | none => do
        pure PUnit.unit
        pure true
      | some a => pure a) : Id Bool).run = true ↔ ∀ i ∈ xs, L[i]! = L[0]! := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.forIn_cons, Id.run_bind, List.mem_cons, forall_eq_or_imp]
    by_cases h : L[a]! = L[0]!
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, Id.run_pure, true_and]
      exact ih
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, Id.run_pure, false_and, iff_false]
      simp

private lemma checkLeft_eq_true_iff (n : ℕ) (L : List ℕ) :
    checkLeft n L = true ↔ ∀ i < n, L[i]! = L[0]! := by
  unfold checkLeft
  simp only [Std.Range.forIn_eq_forIn_range', Std.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  have h := forIn_checkLeft_aux (List.range' 0 n 1) L
  have hmem : (∀ i ∈ List.range' 0 n 1, L[i]! = L[0]!) ↔ ∀ i < n, L[i]! = L[0]! := by
    simp [List.mem_range']
  rw [← hmem, ← h]

private lemma forIn_inc_while (p : ℕ → Prop) [DecidablePred p] :
    ∀ (d start len acc : ℕ), d ≤ len →
      (∀ j < d, p (start + j)) → (d < len → ¬ p (start + d)) →
      (forIn (m := Id) (List.range' start len 1) acc fun i r =>
        if p i then pure (ForInStep.yield (r + 1)) else pure (ForInStep.done r)).run = acc + d := by
  intro d
  induction d with
  | zero =>
    intro start len acc _ _ hstop
    cases len with
    | zero => simp
    | succ len' =>
      rw [List.range'_succ]
      simp only [List.forIn_cons, Id.run_bind]
      have hnp : ¬ p start := by simpa using hstop (Nat.zero_lt_succ len')
      simp [hnp]
  | succ d ih =>
    intro start len acc hdlen hall hstop
    cases len with
    | zero => omega
    | succ len' =>
      rw [List.range'_succ]
      simp only [List.forIn_cons, Id.run_bind]
      have hp0 : p start := by simpa using hall 0 (Nat.zero_lt_succ d)
      simp only [hp0, ↓reduceIte, Id.run_pure]
      have hrec := ih (start + 1) len' (acc + 1) (by omega)
        (fun j hj => by have := hall (j + 1) (by omega); rwa [Nat.add_comm j 1, ← Nat.add_assoc] at this)
        (fun hlt => by have := hstop (by omega); rwa [Nat.add_comm d 1, ← Nat.add_assoc] at this)
      rw [hrec]; omega

private lemma forIn_dec_while (p : ℕ → Prop) [DecidablePred p] :
    ∀ (d start len acc : ℕ), d ≤ len → d ≤ acc →
      (∀ j < d, p (start + j)) → (d < len → ¬ p (start + d)) →
      (forIn (m := Id) (List.range' start len 1) acc fun i r =>
        if p i then pure (ForInStep.yield (r - 1)) else pure (ForInStep.done r)).run = acc - d := by
  intro d
  induction d with
  | zero =>
    intro start len acc _ _ _ hstop
    cases len with
    | zero => simp
    | succ len' =>
      rw [List.range'_succ]
      simp only [List.forIn_cons, Id.run_bind]
      have hnp : ¬ p start := by simpa using hstop (Nat.zero_lt_succ len')
      simp [hnp]
  | succ d ih =>
    intro start len acc hdlen hdacc hall hstop
    cases len with
    | zero => omega
    | succ len' =>
      rw [List.range'_succ]
      simp only [List.forIn_cons, Id.run_bind]
      have hp0 : p start := by simpa using hall 0 (Nat.zero_lt_succ d)
      simp only [hp0, ↓reduceIte, Id.run_pure]
      have hrec := ih (start + 1) len' (acc - 1) (by omega) (by omega)
        (fun j hj => by have := hall (j + 1) (by omega); rwa [Nat.add_comm j 1, ← Nat.add_assoc] at this)
        (fun hlt => by have := hstop (by omega); rwa [Nat.add_comm d 1, ← Nat.add_assoc] at this)
      rw [hrec]; omega

private lemma checkList_eq_of_run {k i0 i1 : ℕ} {L : List ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ L.length)
    (hi0 : i0 ≤ k - 1) (hi1 : k - 1 ≤ i1) (hi1_lt : i1 < L.length)
    (hsame : ∀ i, i0 ≤ i → i ≤ i1 → L[i]! = L[k - 1]!)
    (hleft : 0 < i0 → L[i0 - 1]! ≠ L[k - 1]!)
    (hright : i1 + 1 < L.length → L[i1 + 1]! ≠ L[k - 1]!) :
    checkList k L = (i0, i1) := by
  unfold checkList
  simp only [Id.run_bind, Id.run_pure, Std.Range.forIn_eq_forIn_range', Std.Range.size,
    Nat.add_sub_cancel, Nat.div_one]
  have h1 := forIn_inc_while (fun i => L[i]! = L[k - 1]!) (i1 - (k - 1)) k (L.length - k) (k - 1)
    (by omega)
    (fun j hj => hsame (k + j) (by omega) (by omega))
    (fun hlt => by
      dsimp only
      have heq : k + (i1 - (k - 1)) = i1 + 1 := by omega
      rw [heq]; exact hright (by omega))
  have h2 := forIn_dec_while (fun j => L[k - 1 - j]! = L[k - 1]!) ((k - 1) - i0) 1 (k - 1) (k - 1)
    (by omega) (by omega)
    (fun j hj => hsame (k - 1 - (1 + j)) (by omega) (by omega))
    (fun hlt => by
      dsimp only
      have heq : k - 1 - (1 + (k - 1 - i0)) = i0 - 1 := by omega
      rw [heq]; exact hleft (by omega))
  change ((forIn (m := Id) (List.range' 1 (k - 1) 1) (k - 1) fun j r =>
      if L[k - 1 - j]! = L[k - 1]! then pure (ForInStep.yield (r - 1))
      else pure (ForInStep.done r)).run,
    (forIn (m := Id) (List.range' k (L.length - k) 1) (k - 1) fun i r =>
      if L[i]! = L[k - 1]! then pure (ForInStep.yield (r + 1))
      else pure (ForInStep.done r)).run) = (i0, i1)
  rw [h1, h2]
  ext <;> omega

private lemma action_eq_of_checkList {k i0 i1 : ℕ} {L : List ℕ}
    (hcl : checkList k L = (i0, i1)) (hi0 : i0 ≤ i1) (hi1 : i1 < L.length) :
    action k L = List.replicate (i1 - i0 + 1) L[k - 1]! ++ L.take i0 ++ L.drop (i1 + 1) := by
  unfold action
  rw [hcl]
  dsimp only
  have h1 : (List.range (i1 - i0 + 1)).map (fun _ => L[k - 1]!) =
      List.replicate (i1 - i0 + 1) L[k - 1]! := by
    apply List.ext_getElem <;> simp
  have h2 : (List.range i0).map (fun i => L[i]!) = L.take i0 := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1' _
      simp only [List.length_map, List.length_range] at h1'
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < L.length)]
  have h3 : (List.range (L.length - i1 - 1)).map (fun i => L[i + i1 + 1]!) = L.drop (i1 + 1) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1' _
      simp only [List.length_map, List.length_range] at h1'
      have hidx : i + i1 + 1 = i1 + 1 + i := by omega
      simp [hidx, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i1 + 1 + i < L.length)]
  rw [h1, h2, h3]

-- Step 2: Helper about `initial n` and ceiling formula.

private lemma mem_initial_iff {n : ℕ} {L : List ℕ} :
    L ∈ initial n ↔ L.Perm (List.replicate n 0 ++ List.replicate n 1) := by
  simp [initial, List.mem_permutations]

private lemma initial_spec {n : ℕ} {L : List ℕ} (hL : L ∈ initial n) :
    L.length = 2 * n ∧ (∀ x ∈ L, x = 0 ∨ x = 1) ∧ L.count 0 = n ∧ L.count 1 = n := by
  rw [mem_initial_iff] at hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hL.length_eq]; simp; omega
  · intro x hx
    have hx' := hL.subset hx
    simp only [List.mem_append, List.mem_replicate] at hx'
    rcases hx' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
  · rw [hL.count_eq]; simp [List.count_append, List.count_replicate]
  · rw [hL.count_eq]; simp [List.count_append, List.count_replicate]

private lemma ceil_three_mul_div_two {n : ℕ} (hn : 0 < n) :
    ⌈(3 * (n : ℝ)) / 2⌉₊ = (3 * n + 1) / 2 := by
  have hne : (3 * n + 1) / 2 ≠ 0 := by omega
  rw [Nat.ceil_eq_iff hne]
  have hle1 : 3 * n ≤ 2 * ((3 * n + 1) / 2) := by omega
  have hle2 : 2 * ((3 * n + 1) / 2) ≤ 3 * n + 1 := by omega
  have hr1 : (3 * (n : ℝ)) ≤ 2 * (((3 * n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle1
  have hr2 : 2 * (((3 * n + 1) / 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) + 1 := by exact_mod_cast hle2
  have hge1 : 1 ≤ (3 * n + 1) / 2 := by omega
  have hsub : (((3 * n + 1) / 2 - 1 : ℕ) : ℝ) = (((3 * n + 1) / 2 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hge1]; norm_num
  constructor
  · rw [hsub]; linarith
  · linarith

-- Step 3: Run-length encoding `List (ℕ × ℕ)` of binary lists.

private def expand (R : List (ℕ × ℕ)) : List ℕ :=
  (R.map (fun p => List.replicate p.2 p.1)).flatten

private def sumLen (R : List (ℕ × ℕ)) : ℕ :=
  (R.map Prod.snd).sum

private def ValidRLE (R : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ R, (p.1 = 0 ∨ p.1 = 1) ∧ 0 < p.2) ∧
  R.IsChain (fun a b => a.1 ≠ b.1)

private lemma expand_nil : expand [] = [] := rfl
private lemma expand_cons (c d : ℕ) (R : List (ℕ × ℕ)) :
    expand ((c, d) :: R) = List.replicate d c ++ expand R := rfl
private lemma expand_append (R₁ R₂ : List (ℕ × ℕ)) :
    expand (R₁ ++ R₂) = expand R₁ ++ expand R₂ := by
  simp [expand]

private lemma sumLen_nil : sumLen [] = 0 := rfl
private lemma sumLen_cons (c d : ℕ) (R : List (ℕ × ℕ)) :
    sumLen ((c, d) :: R) = d + sumLen R := rfl
private lemma sumLen_append (R₁ R₂ : List (ℕ × ℕ)) :
    sumLen (R₁ ++ R₂) = sumLen R₁ + sumLen R₂ := by
  simp [sumLen]

private lemma length_expand (R : List (ℕ × ℕ)) : (expand R).length = sumLen R := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    change (List.replicate p.2 p.1 ++ expand R).length = p.2 + sumLen R
    rw [List.length_append, List.length_replicate, ih]

private lemma getElem!_append_left {A B : List ℕ} {i : ℕ} (hi : i < A.length) :
    (A ++ B)[i]! = A[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getElem!_append_right {A B : List ℕ} {i : ℕ} (hi : A.length ≤ i) :
    (A ++ B)[i]! = B[i - A.length]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma getElem!_replicate {d c i : ℕ} (hi : i < d) :
    (List.replicate d c)[i]! = c := by
  simp [hi]

private lemma expand_getLast_color {R : List (ℕ × ℕ)} (hR : ValidRLE R)
    (hne : R ≠ []) :
    (expand R)[sumLen R - 1]! = (R.getLast hne).1 := by
  have hsplit := List.dropLast_append_getLast hne
  set p := R.getLast hne
  have hp : p ∈ R := List.getLast_mem hne
  have hd : 0 < p.2 := (hR.1 p hp).2
  set L := R.dropLast
  have hsum_p : sumLen [p] = p.2 := by simp [sumLen]
  have hEq : (expand R)[sumLen R - 1]! = (expand L ++ expand [p])[sumLen L + p.2 - 1]! := by
    rw [← hsplit, expand_append, sumLen_append, hsum_p]
  rw [hEq]
  have hlen : (expand L).length = sumLen L := length_expand L
  have hge : (expand L).length ≤ sumLen L + p.2 - 1 := by omega
  rw [getElem!_append_right hge, hlen]
  have hsub : sumLen L + p.2 - 1 - sumLen L = p.2 - 1 := by omega
  rw [hsub]
  simp only [expand, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
  exact getElem!_replicate (by omega)

private lemma expand_head_color {R : List (ℕ × ℕ)} (hR : ValidRLE R) (hne : R ≠ []) :
    (expand R)[0]! = (R.head hne).1 := by
  cases R with
  | nil => exact absurd rfl hne
  | cons p R' =>
    have hd : 0 < p.2 := (hR.1 p (by simp)).2
    rw [expand_cons, getElem!_append_left (by simp; exact hd)]
    exact getElem!_replicate hd

private lemma exists_rle (L : List ℕ) (hbin : ∀ x ∈ L, x = 0 ∨ x = 1) :
    ∃ R, ValidRLE R ∧ expand R = L := by
  induction L with
  | nil => exact ⟨[], ⟨by simp, by simp⟩, rfl⟩
  | cons a L' ih =>
    have ha : a = 0 ∨ a = 1 := hbin a (by simp)
    rcases ih (fun x hx => hbin x (by simp [hx])) with ⟨R, hR, hexp⟩
    cases R with
    | nil =>
      refine ⟨[(a, 1)], ⟨?_, by simp⟩, ?_⟩
      · intro p hp; simp at hp; subst hp; exact ⟨ha, by omega⟩
      · simp [expand, ← hexp]
    | cons p R' =>
      by_cases hcol : a = p.1
      · refine ⟨(a, p.2 + 1) :: R', ⟨?_, ?_⟩, ?_⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact ⟨ha, by omega⟩
          · exact hR.1 q (by simp [hq'])
        · cases R' with
          | nil => simp
          | cons q R'' =>
            have hch := hR.2
            simp only [List.isChain_cons_cons] at hch ⊢
            exact ⟨by rw [hcol]; exact hch.1, hch.2⟩
        · rw [expand_cons, ← hexp, expand_cons, hcol, List.replicate_succ, List.cons_append]
      · refine ⟨(a, 1) :: p :: R', ⟨?_, ?_⟩, ?_⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact ⟨ha, by omega⟩
          · exact hR.1 q (List.mem_cons.2 hq')
        · simp only [List.isChain_cons_cons]
          exact ⟨hcol, hR.2⟩
        · rw [expand_cons, ← hexp]; simp

private lemma split_rle_at : ∀ (R : List (ℕ × ℕ)) (pos : ℕ), pos < sumLen R →
    ∃ R₁ c d R₂, R = R₁ ++ [(c, d)] ++ R₂ ∧ sumLen R₁ ≤ pos ∧ pos < sumLen R₁ + d := by
  intro R
  induction R with
  | nil => intro pos hpos; simp [sumLen] at hpos
  | cons p R' ih =>
    intro pos hpos
    by_cases hlt : pos < p.2
    · exact ⟨[], p.1, p.2, R', by simp, by simp [sumLen], by simpa [sumLen] using hlt⟩
    · have hpos' : pos - p.2 < sumLen R' := by rw [show sumLen (p :: R') = p.2 + sumLen R' from rfl] at hpos; omega
      rcases ih (pos - p.2) hpos' with ⟨R₁, c, d, R₂, hEq, h1, h2⟩
      refine ⟨p :: R₁, c, d, R₂, by simp [hEq], ?_, ?_⟩
      · rw [show sumLen (p :: R₁) = p.2 + sumLen R₁ from rfl]; omega
      · rw [show sumLen (p :: R₁) = p.2 + sumLen R₁ from rfl]; omega

private lemma checkList_and_action_rle {R R₁ R₂ : List (ℕ × ℕ)} {c d k : ℕ}
    (hR : ValidRLE R) (hEq : R = R₁ ++ [(c, d)] ++ R₂)
    (hk1 : 1 ≤ k) (hlo : sumLen R₁ ≤ k - 1) (hhi : k - 1 < sumLen R₁ + d) :
    checkList k (expand R) = (sumLen R₁, sumLen R₁ + d - 1) ∧
    action k (expand R) = expand ((c, d) :: (R₁ ++ R₂)) := by
  have hmem_cd : (c, d) ∈ R := by rw [hEq]; simp
  have hd_pos : 0 < d := (hR.1 (c, d) hmem_cd).2
  have hlenR : (expand R).length = sumLen R := length_expand R
  have hsumR : sumLen R = sumLen R₁ + d + sumLen R₂ := by
    rw [hEq, sumLen_append, sumLen_append]; simp [sumLen]
  have hexpR : expand R = expand R₁ ++ List.replicate d c ++ expand R₂ := by
    rw [hEq, expand_append, expand_append]
    simp [expand]
  have hget_mid : ∀ i, sumLen R₁ ≤ i → i < sumLen R₁ + d → (expand R)[i]! = c := by
    intro i hi1 hi2
    rw [hexpR, getElem!_append_left (by simp [length_expand]; omega)]
    rw [getElem!_append_right (by simp [length_expand]; omega)]
    rw [length_expand]
    exact getElem!_replicate (by omega)
  have hk_val : (expand R)[k - 1]! = c := hget_mid (k - 1) hlo hhi
  have hValid1 : ValidRLE R₁ := by
    refine ⟨fun p hp => hR.1 p (by rw [hEq]; exact List.mem_append_left _ (List.mem_append_left _ hp)), ?_⟩
    have hch := hR.2
    rw [hEq, List.append_assoc] at hch
    exact (List.isChain_append.1 hch).1
  have hValid2 : ValidRLE R₂ := by
    refine ⟨fun p hp => hR.1 p (by rw [hEq]; exact List.mem_append_right _ hp), ?_⟩
    have hch := hR.2
    rw [hEq] at hch
    exact (List.isChain_append.1 hch).2.1
  have hcl : checkList k (expand R) = (sumLen R₁, sumLen R₁ + d - 1) := by
    refine checkList_eq_of_run hk1 (by omega) hlo (by omega) (by omega) ?_ ?_ ?_
    · intro i hi1 hi2
      rw [hk_val]
      exact hget_mid i hi1 (by omega)
    · intro hpos
      have hR1ne : R₁ ≠ [] := by
        intro hnil; subst hnil; simp [sumLen] at hpos
      have hlast_ne : (R₁.getLast hR1ne).1 ≠ c := by
        have hch := hR.2
        rw [hEq, List.append_assoc] at hch
        have hmid := (List.isChain_append.1 hch).2.2
        exact hmid (R₁.getLast hR1ne) (List.getLast?_eq_some_getLast hR1ne) (c, d) rfl
      rw [hk_val, hexpR, getElem!_append_left (by simp [length_expand]; omega),
          getElem!_append_left (by rw [length_expand]; omega)]
      rw [expand_getLast_color hValid1 hR1ne]
      exact hlast_ne
    · intro hlt
      have hR2ne : R₂ ≠ [] := by
        intro hnil; subst hnil; rw [sumLen_nil, add_zero] at hsumR; omega
      have hhead_ne : c ≠ (R₂.head hR2ne).1 := by
        have hch := hR.2
        rw [hEq] at hch
        have hmid := (List.isChain_append.1 hch).2.2
        have hlast_eq : (R₁ ++ [(c, d)]).getLast? = some (c, d) := by simp
        exact hmid (c, d) hlast_eq (R₂.head hR2ne) (List.head?_eq_some_head hR2ne)
      rw [hk_val, hexpR, getElem!_append_right (by simp [length_expand]; omega)]
      have hidx : sumLen R₁ + d - 1 + 1 - (expand R₁ ++ List.replicate d c).length = 0 := by
        simp [length_expand]; omega
      rw [hidx, expand_head_color hValid2 hR2ne]
      exact hhead_ne.symm
  refine ⟨hcl, ?_⟩
  rw [action_eq_of_checkList hcl (by omega) (by omega), hk_val]
  have hsub : sumLen R₁ + d - 1 - sumLen R₁ + 1 = d := by omega
  have htake : (expand R).take (sumLen R₁) = expand R₁ := by
    rw [hexpR, List.append_assoc, List.take_left' (length_expand R₁)]
  have hdrop : (expand R).drop (sumLen R₁ + d - 1 + 1) = expand R₂ := by
    have hidx : sumLen R₁ + d - 1 + 1 = (expand R₁ ++ List.replicate d c).length := by
      simp [length_expand]; omega
    rw [hexpR, hidx, List.drop_left]
  rw [hsub, htake, hdrop, expand_cons, expand_append, List.append_assoc]

private lemma action_perm_of_rle {R R₁ R₂ : List (ℕ × ℕ)} {c d k : ℕ}
    (hR : ValidRLE R) (hEq : R = R₁ ++ [(c, d)] ++ R₂)
    (hk1 : 1 ≤ k) (hlo : sumLen R₁ ≤ k - 1) (hhi : k - 1 < sumLen R₁ + d) :
    (action k (expand R)).Perm (expand R) := by
  rw [(checkList_and_action_rle hR hEq hk1 hlo hhi).2]
  rw [hEq, expand_cons, expand_append, expand_append, expand_append]
  simp only [expand, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  have h1 := List.perm_append_comm (l₁ := List.replicate d c) (l₂ := expand R₁)
  simpa [List.append_assoc] using h1.append_right (expand R₂)

private lemma even_length_of_head_ne_last : ∀ (R : List (ℕ × ℕ)), ValidRLE R →
    (hne : R ≠ []) → (R.head hne).1 ≠ (R.getLast hne).1 → Even R.length
  | [], _, hne, _ => absurd rfl hne
  | [_], _, _, hne_col => by simp at hne_col
  | [_, _], _, _, _ => ⟨1, rfl⟩
  | a :: b :: c :: R''', hR, _, hne_col => by
    have hch := hR.2
    simp only [List.isChain_cons_cons] at hch
    have ha : a.1 = 0 ∨ a.1 = 1 := (hR.1 a (by simp)).1
    have hb : b.1 = 0 ∨ b.1 = 1 := (hR.1 b (by simp)).1
    have hc : c.1 = 0 ∨ c.1 = 1 := (hR.1 c (by simp)).1
    have hac : a.1 = c.1 := by omega
    have hRsub : ValidRLE (c :: R''') := ⟨fun p hp => hR.1 p (by simp [hp]), hch.2.2⟩
    have hcol' : ((c :: R''').head (by simp)).1 ≠ ((c :: R''').getLast (by simp)).1 := by
      simpa [hac] using hne_col
    rcases even_length_of_head_ne_last (c :: R''') hRsub (by simp) hcol' with ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    simp only [List.length_cons] at hm ⊢
    omega

-- Step 4: Necessity (k < n fails; 2*k > 3*n + 1 fails).

private lemma necessity_low {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ I ∈ initial n, ∀ m, checkLeft n (pown k m I) ≠ true := by
  let I : List ℕ := List.replicate k 0 ++ List.replicate n 1 ++ List.replicate (n - k) 0
  have hI_mem : I ∈ initial n := by
    rw [mem_initial_iff]
    have h1 : (List.replicate k 0 ++ List.replicate n 1 ++ List.replicate (n - k) 0).Perm
        (List.replicate k 0 ++ List.replicate (n - k) 0 ++ List.replicate n 1) := by
      rw [List.append_assoc, List.append_assoc]
      exact (List.perm_append_comm).append_left _
    have h2 : List.replicate k 0 ++ List.replicate (n - k) 0 = List.replicate n 0 := by
      rw [← List.replicate_add]
      congr 1; omega
    rwa [h2] at h1
  have hfix : action k I = I := by
    have hR : ValidRLE [(0, k), (1, n), (0, n - k)] := by
      refine ⟨?_, by simp⟩
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
    have hexp : expand [(0, k), (1, n), (0, n - k)] = I := by
      simp [expand, I, List.append_assoc]
    have h := (checkList_and_action_rle hR (R₁ := []) (c := 0) (d := k) (R₂ := [(1, n), (0, n - k)])
      rfl hk1 (by simp [sumLen]) (by simp [sumLen]; omega)).2
    rw [hexp] at h
    simpa [hexp] using h
  refine ⟨I, hI_mem, fun m => ?_⟩
  rw [pown_eq_iterate, Function.iterate_fixed hfix, ne_eq, checkLeft_eq_true_iff]
  intro hall
  have h0 : I[0]! = 0 := by
    dsimp [I]
    rw [getElem!_append_left (by simp; omega), getElem!_append_left (by simp; omega)]
    exact getElem!_replicate (by omega)
  have hk0 : I[k]! = 1 := by
    dsimp [I]
    rw [getElem!_append_left (by simp; omega), getElem!_append_right (by simp)]
    simp only [List.length_replicate, Nat.sub_self]
    exact getElem!_replicate (by omega)
  have := hall k hkn
  omega

private lemma necessity_high {n k : ℕ} (hk2 : k ≤ 2 * n) (hhigh : 3 * n + 1 < 2 * k) :
    ∃ I ∈ initial n, ∀ m, checkLeft n (pown k m I) ≠ true := by
  have hn2 : 2 ≤ n := by omega
  let a := n / 2
  let b := n - a
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hb : 1 ≤ b := by dsimp [a, b]; omega
  have hab : a + b = n := by dsimp [a, b]; omega
  have hka : n + a ≤ k - 1 := by dsimp [a, b]; omega
  have hkb : n + b ≤ k - 1 := by dsimp [a, b]; omega
  let R0 : List (ℕ × ℕ) := [(0, a), (1, a), (0, b), (1, b)]
  let R1 : List (ℕ × ℕ) := [(1, b), (0, a), (1, a), (0, b)]
  let R2 : List (ℕ × ℕ) := [(0, b), (1, b), (0, a), (1, a)]
  let R3 : List (ℕ × ℕ) := [(1, a), (0, b), (1, b), (0, a)]
  have hV0 : ValidRLE R0 := ⟨by intro p hp; simp only [R0, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩, by simp [R0]⟩
  have hV1 : ValidRLE R1 := ⟨by intro p hp; simp only [R1, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩, by simp [R1]⟩
  have hV2 : ValidRLE R2 := ⟨by intro p hp; simp only [R2, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩, by simp [R2]⟩
  have hV3 : ValidRLE R3 := ⟨by intro p hp; simp only [R3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩, by simp [R3]⟩
  have hstep0 : action k (expand R0) = expand R1 :=
    (checkList_and_action_rle hV0 (R₁ := [(0, a), (1, a), (0, b)]) (c := 1) (d := b) (R₂ := [])
      rfl (by omega) (by simp [sumLen]; omega) (by simp [sumLen]; omega)).2
  have hstep1 : action k (expand R1) = expand R2 :=
    (checkList_and_action_rle hV1 (R₁ := [(1, b), (0, a), (1, a)]) (c := 0) (d := b) (R₂ := [])
      rfl (by omega) (by simp [sumLen]; omega) (by simp [sumLen]; omega)).2
  have hstep2 : action k (expand R2) = expand R3 :=
    (checkList_and_action_rle hV2 (R₁ := [(0, b), (1, b), (0, a)]) (c := 1) (d := a) (R₂ := [])
      rfl (by omega) (by simp [sumLen]; omega) (by simp [sumLen]; omega)).2
  have hstep3 : action k (expand R3) = expand R0 :=
    (checkList_and_action_rle hV3 (R₁ := [(1, a), (0, b), (1, b)]) (c := 0) (d := a) (R₂ := [])
      rfl (by omega) (by simp [sumLen]; omega) (by simp [sumLen]; omega)).2
  have hmem0 : expand R0 ∈ initial n := by
    rw [mem_initial_iff]
    simp only [R0, expand, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    have hperm : (List.replicate a 0 ++ (List.replicate a 1 ++ (List.replicate b 0 ++ List.replicate b 1))).Perm
        ((List.replicate a 0 ++ List.replicate b 0) ++ (List.replicate a 1 ++ List.replicate b 1)) := by
      have hp1 := List.perm_append_comm (l₁ := List.replicate a 1) (l₂ := List.replicate b 0)
      have h1 : List.replicate a 0 ++ (List.replicate a 1 ++ (List.replicate b 0 ++ List.replicate b 1)) =
          List.replicate a 0 ++ ((List.replicate a 1 ++ List.replicate b 0) ++ List.replicate b 1) := by
        simp only [List.append_assoc]
      have h2 : List.replicate a 0 ++ ((List.replicate b 0 ++ List.replicate a 1) ++ List.replicate b 1) =
          (List.replicate a 0 ++ List.replicate b 0) ++ (List.replicate a 1 ++ List.replicate b 1) := by
        simp only [List.append_assoc]
      rw [h1, ← h2]
      exact (hp1.append_right _).append_left _
    rw [List.replicate_append_replicate, List.replicate_append_replicate, hab] at hperm
    exact hperm
  have hcycle : ∀ m, (action k)^[m] (expand R0) = expand R0 ∨
      (action k)^[m] (expand R0) = expand R1 ∨
      (action k)^[m] (expand R0) = expand R2 ∨
      (action k)^[m] (expand R0) = expand R3 := by
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h | h
      · exact Or.inr (Or.inl (by rw [h, hstep0]))
      · exact Or.inr (Or.inr (Or.inl (by rw [h, hstep1])))
      · exact Or.inr (Or.inr (Or.inr (by rw [h, hstep2])))
      · exact Or.inl (by rw [h, hstep3])
  have hbad : ∀ c1 c2 d1 d2 rest, c1 ≠ c2 → 0 < d1 → d1 < n → 0 < d2 →
      checkLeft n (expand ((c1, d1) :: (c2, d2) :: rest)) ≠ true := by
    intro c1 c2 d1 d2 rest hne hd1 hd1n hd2
    rw [ne_eq, checkLeft_eq_true_iff]
    intro hall
    have h0 : (expand ((c1, d1) :: (c2, d2) :: rest))[0]! = c1 := by
      rw [expand_cons, getElem!_append_left (by simp; omega)]
      exact getElem!_replicate hd1
    have hd : (expand ((c1, d1) :: (c2, d2) :: rest))[d1]! = c2 := by
      rw [expand_cons, getElem!_append_right (by simp), List.length_replicate, Nat.sub_self,
          expand_cons, getElem!_append_left (by simp; omega)]
      exact getElem!_replicate hd2
    have := hall d1 hd1n
    omega
  refine ⟨expand R0, hmem0, fun m => ?_⟩
  rw [pown_eq_iterate]
  rcases hcycle m with h | h | h | h <;> rw [h]
  · exact hbad 0 1 a a _ (by omega) ha (by omega) ha
  · exact hbad 1 0 b a _ (by omega) hb (by omega) ha
  · exact hbad 0 1 b b _ (by omega) hb (by omega) hb
  · exact hbad 1 0 a b _ (by omega) ha (by omega) hb

-- Step 5: Sufficiency (n ≤ k ∧ 2*k ≤ 3*n + 1).

private lemma step_or_rotate {n k : ℕ} (hn : 0 < n) (hk1 : n ≤ k) (hk2 : k ≤ 2 * n)
    {R : List (ℕ × ℕ)} (hR : ValidRLE R) (hinit : expand R ∈ initial n) :
    checkLeft n (expand R) = true ∨
    (∃ R', ValidRLE R' ∧ expand R' = action k (expand R) ∧ expand R' ∈ initial n ∧ R'.length < R.length) ∨
    (∃ R₁ c d, R = R₁ ++ [(c, d)] ∧ 2 * n - k + 1 ≤ d ∧
      ValidRLE ((c, d) :: R₁) ∧ expand ((c, d) :: R₁) = action k (expand R) ∧
      expand ((c, d) :: R₁) ∈ initial n) := by
  have hspec := initial_spec hinit
  have hsum : sumLen R = 2 * n := by rw [← length_expand, hspec.1]
  rcases split_rle_at R (k - 1) (by omega) with ⟨R₁, c, d, R₂, hEq, hlo, hhi⟩
  have hca := checkList_and_action_rle hR hEq (by omega) hlo hhi
  have hact_init : action k (expand R) ∈ initial n := by
    rw [mem_initial_iff] at hinit ⊢
    exact (action_perm_of_rle hR hEq (by omega) hlo hhi).trans hinit
  have hcd : (c = 0 ∨ c = 1) ∧ 0 < d := hR.1 (c, d) (by rw [hEq]; simp)
  -- Case 1: R₁ = []
  cases R₁ with
  | nil =>
    left
    rw [checkLeft_eq_true_iff]
    intro i hi
    have hdge : n ≤ d := by simp [sumLen] at hhi; omega
    rw [hEq, List.nil_append, List.singleton_append, expand_cons]
    rw [getElem!_append_left (by simp; omega), getElem!_append_left (by simp; omega)]
    rw [getElem!_replicate (by omega), getElem!_replicate (by omega)]
  | cons p₁ R₁' =>
    have hR1ne : p₁ :: R₁' ≠ [] := by simp
    have hV1 : ValidRLE (p₁ :: R₁') := by
      refine ⟨fun p hp => hR.1 p (by rw [hEq]; exact List.mem_append_left _ (List.mem_append_left _ hp)), ?_⟩
      have hch := hR.2
      rw [hEq, List.append_assoc] at hch
      exact (List.isChain_append.1 hch).1
    cases R₂ with
    | nil =>
      -- Case 3 or Case 4: R₂ = []
      by_cases hhead : c = p₁.1
      · -- Case 3: c = p₁.1, merges with head of R₁
        right; left
        let R' := (c, d + p₁.2) :: R₁'
        have hexpR' : expand R' = action k (expand R) := by
          rw [hca.2]
          simp only [R', expand, List.map_cons, List.flatten_cons, hhead,
            List.replicate_add, List.append_assoc, List.append_nil]
        refine ⟨R', ⟨?_, ?_⟩, hexpR', hexpR' ▸ hact_init, ?_⟩
        · intro q hq
          simp only [R', List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact ⟨hcd.1, by omega⟩
          · exact hV1.1 q (by simp [hq'])
        · dsimp only [R']
          cases R₁' with
          | nil => simp
          | cons q R₁'' =>
            have hch := hV1.2
            simp only [List.isChain_cons_cons] at hch ⊢
            exact ⟨by rw [hhead]; exact hch.1, hch.2⟩
        · rw [hEq]; simp [R']
      · -- Case 4: c ≠ p₁.1, pure cyclic rotation
        right; right
        have hVrot : ValidRLE ((c, d) :: p₁ :: R₁') := by
          refine ⟨?_, ?_⟩
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq'
            · exact hcd
            · exact hV1.1 q (List.mem_cons.2 hq')
          · simp only [List.isChain_cons_cons]
            exact ⟨hhead, hV1.2⟩
        have hd_lb : 2 * n - k + 1 ≤ d := by
          have hsum' : sumLen R = sumLen (p₁ :: R₁') + d := by
            rw [hEq, List.append_nil, sumLen_append]; simp [sumLen]
          omega
        have hexp_rot : expand ((c, d) :: p₁ :: R₁') = action k (expand R) := by
          simpa using hca.2.symm
        refine ⟨p₁ :: R₁', c, d, by simpa using hEq, hd_lb, hVrot, hexp_rot, hexp_rot ▸ hact_init⟩
    | cons p₂ R₂' =>
      -- Case 2: R₁ ≠ [] and R₂ ≠ [], neighbors of (c, d) have same color and merge!
      right; left
      let R₁_full := p₁ :: R₁'
      have hsplit1 : R₁_full.dropLast ++ [R₁_full.getLast hR1ne] = R₁_full :=
        List.dropLast_append_getLast hR1ne
      set q₁ := R₁_full.getLast hR1ne
      have hq1_mem : q₁ ∈ R := by
        rw [hEq]; exact List.mem_append_left _ (List.mem_append_left _ (List.getLast_mem hR1ne))
      have hp2_mem : p₂ ∈ R := by rw [hEq]; simp
      have hq1_ne : q₁.1 ≠ c := by
        have hch := hR.2
        rw [hEq, List.append_assoc] at hch
        exact (List.isChain_append.1 hch).2.2 q₁ (List.getLast?_eq_some_getLast hR1ne) (c, d) rfl
      have hp2_ne : c ≠ p₂.1 := by
        have hch := hR.2
        rw [hEq] at hch
        exact (List.isChain_append.1 hch).2.2 (c, d) List.getLast?_concat p₂ rfl
      have hq1p2 : q₁.1 = p₂.1 := by
        have h1 := (hR.1 q₁ hq1_mem).1
        have h2 := (hR.1 p₂ hp2_mem).1
        have h3 := hcd.1
        omega
      let M := R₁_full.dropLast ++ [(q₁.1, q₁.2 + p₂.2)] ++ R₂'
      have hV2 : ValidRLE (p₂ :: R₂') := by
        refine ⟨fun p hp => hR.1 p (by rw [hEq]; exact List.mem_append_right _ hp), ?_⟩
        have hch := hR.2
        rw [hEq] at hch
        exact (List.isChain_append.1 hch).2.1
      have hVM : ValidRLE M := by
        refine ⟨?_, ?_⟩
        · intro q hq
          simp only [M, List.mem_append, List.mem_singleton] at hq
          rcases hq with (hq1 | rfl) | hq2
          · exact hV1.1 q (List.mem_of_mem_dropLast hq1)
          · exact ⟨(hR.1 q₁ hq1_mem).1, by have := (hR.1 q₁ hq1_mem).2; omega⟩
          · exact hV2.1 q (by simp [hq2])
        · have hch1 : (R₁_full.dropLast ++ [q₁]).IsChain (fun a b => a.1 ≠ b.1) := by
            rw [hsplit1]; exact hV1.2
          have hch1' := List.isChain_append.1 hch1
          have hch2' : (p₂ :: R₂').IsChain (fun a b => a.1 ≠ b.1) := hV2.2
          dsimp [M]
          rw [List.append_assoc, List.isChain_append]
          refine ⟨hch1'.1, ?_, ?_⟩
          · cases R₂' with
            | nil => simp
            | cons r R₂'' =>
              simp only [List.singleton_append, List.isChain_cons_cons] at hch2' ⊢
              exact ⟨by rw [hq1p2]; exact hch2'.1, hch2'.2⟩
          · intro x hx y hy
            simp only [List.singleton_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hy
            exact hch1'.2.2 x hx q₁ rfl
      have hexpM : expand M = expand (R₁_full ++ p₂ :: R₂') := by
        dsimp [M]
        conv_rhs => rw [← hsplit1]
        rw [List.append_assoc, expand_append, expand_append, expand_append, expand_append]
        simp only [expand, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, hq1p2, List.replicate_add, List.append_assoc]
      have hMlen : M.length = R.length - 2 := by
        dsimp [M]
        have h1 : R₁_full.dropLast.length + 1 = R₁'.length + 1 := by
          have := congrArg List.length hsplit1
          simp only [List.length_append, List.length_cons, List.length_nil, R₁_full] at this
          exact this
        rw [hEq]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have hMne : M ≠ [] := by simp [M]
      cases hMc : M with
      | nil => exact absurd hMc hMne
      | cons m0 M' =>
        by_cases hcm : c = m0.1
        · let R' := (c, d + m0.2) :: M'
          have hexpR' : expand R' = action k (expand R) := by
            dsimp only [R']
            rw [hca.2, expand_cons, expand_cons, ← hexpM, hMc, expand_cons, hcm,
              List.replicate_add, List.append_assoc]
          refine ⟨R', ⟨?_, ?_⟩, hexpR', hexpR' ▸ hact_init, ?_⟩
          · intro q hq
            simp only [R', List.mem_cons] at hq
            rcases hq with rfl | hq'
            · exact ⟨hcd.1, by omega⟩
            · exact hVM.1 q (by rw [hMc]; simp [hq'])
          · dsimp only [R']
            cases M' with
            | nil => simp
            | cons r M'' =>
              have hch := hVM.2
              rw [hMc] at hch
              simp only [List.isChain_cons_cons] at hch ⊢
              exact ⟨by rw [hcm]; exact hch.1, hch.2⟩
          · have : R'.length = M.length := by rw [hMc]; simp [R']
            have hRlen : 3 ≤ R.length := by rw [hEq]; simp; omega
            omega
        · let R' := (c, d) :: M
          have hexpR' : expand R' = action k (expand R) := by
            rw [hca.2, expand_cons, expand_cons, hexpM]
          refine ⟨R', ⟨?_, ?_⟩, hexpR', hexpR' ▸ hact_init, ?_⟩
          · intro q hq
            simp only [R', List.mem_cons] at hq
            rcases hq with rfl | hq'
            · exact hcd
            · exact hVM.1 q hq'
          · dsimp only [R']
            rw [hMc]
            simp only [List.isChain_cons_cons]
            exact ⟨hcm, hMc ▸ hVM.2⟩
          · have hRlen : 3 ≤ R.length := by rw [hEq]; simp; omega
            simp only [R', List.length_cons]
            omega

private lemma checkLeft_of_len_two {n : ℕ} {R : List (ℕ × ℕ)} (hR : ValidRLE R)
    (hinit : expand R ∈ initial n) (hlen : R.length = 2) :
    checkLeft n (expand R) = true := by
  have hspec := initial_spec hinit
  cases R with
  | nil => simp at hlen
  | cons p₁ R' =>
    cases R' with
    | nil => simp at hlen
    | cons p₂ R'' =>
      cases R'' with
      | cons _ _ => simp at hlen
      | nil =>
        have hch := hR.2
        rw [List.isChain_pair] at hch
        have hp1 := (hR.1 p₁ (by simp)).1
        have hp2 := (hR.1 p₂ (by simp)).1
        have hd1_eq : p₁.2 = n := by
          have hc0 := hspec.2.2.1
          have hc1 := hspec.2.2.2
          simp only [expand, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
            List.append_nil, List.count_append, List.count_replicate] at hc0 hc1
          rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
          · exfalso; exact hch (h1.trans h2.symm)
          · simp [h1, h2] at hc0; exact hc0
          · simp [h1, h2] at hc1; exact hc1
          · exfalso; exact hch (h1.trans h2.symm)
        rw [checkLeft_eq_true_iff]
        intro i hi
        rw [expand_cons, getElem!_append_left (by simp; omega), getElem!_append_left (by simp; omega)]
        rw [getElem!_replicate (by omega), getElem!_replicate (by omega)]

private lemma sufficiency_rle {n k : ℕ} (hn : 0 < n) (hk1 : n ≤ k) (hk2 : 2 * k ≤ 3 * n + 1) :
    ∀ (len : ℕ) (R : List (ℕ × ℕ)), R.length = len → ValidRLE R → expand R ∈ initial n →
      ∃ m, checkLeft n (pown k m (expand R)) = true := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro R hlen hR hinit
    have hk2n : k ≤ 2 * n := by omega
    have hstep0 := step_or_rotate hn hk1 hk2n hR hinit
    rcases hstep0 with hwin | ⟨R', hVR', hexp', hinit', hlt⟩ |
        ⟨R₁, c₁, d₁, hEq0, hd₁, hVR1, hexp1, hinit1⟩
    · exact ⟨0, by rwa [pown_eq_iterate, Function.iterate_zero_apply]⟩
    · rcases ih R'.length (by omega) R' rfl hVR' hinit' with ⟨m, hm⟩
      refine ⟨m + 1, ?_⟩
      rw [pown_eq_iterate, Function.iterate_succ_apply, ← hexp', ← pown_eq_iterate]
      exact hm
    · -- R = R₁ ++ [(c₁, d₁)] and (c₁, d₁) :: R₁ is ValidRLE, so head ≠ last -> Even R.length!
      have hRne : R ≠ [] := by rw [hEq0]; simp
      have hR1ne : R₁ ≠ [] := by
        intro hnil; subst hnil
        have hlen1 : R.length = 1 := by rw [hEq0]; simp
        have hspec := initial_spec hinit
        simp only [hEq0, List.nil_append, expand, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.count_replicate] at hspec
        rcases (hR.1 (c₁, d₁) (by rw [hEq0]; simp)).1 with hc | hc
        · dsimp only at hc; subst hc; simp at hspec; omega
        · dsimp only at hc; subst hc; simp at hspec; omega
      have hhead_ne_last : (R.head hRne).1 ≠ (R.getLast hRne).1 := by
        have hch := hVR1.2
        cases hR1c : R₁ with
        | nil => exact absurd hR1c hR1ne
        | cons r0 R₁' =>
          rw [hR1c] at hch
          simp only [List.isChain_cons_cons] at hch
          have hh : R.head hRne = r0 := by simp [hEq0, hR1c]
          have hl : R.getLast hRne = (c₁, d₁) := by simp [hEq0]
          rw [hh, hl]; exact hch.1.symm
      have heven : Even R.length := even_length_of_head_ne_last R hR hRne hhead_ne_last
      have hlen_ge2 : 2 ≤ R.length := by
        rw [hEq0]; simp only [List.length_append, List.length_singleton]
        have := List.length_pos_of_ne_nil hR1ne; omega
      by_cases hlen2 : R.length = 2
      · exact ⟨0, by rw [pown_eq_iterate, Function.iterate_zero_apply]; exact checkLeft_of_len_two hR hinit hlen2⟩
      · have hlen4 : 4 ≤ R.length := by rcases heven with ⟨t, ht⟩; omega
        -- Apply step_or_rotate 3 more times to reach a contradiction on sumLen!
        have hS1len : ((c₁, d₁) :: R₁).length = R.length := by rw [hEq0]; simp
        rcases step_or_rotate hn hk1 hk2n hVR1 hinit1 with hwin1 |
            ⟨R', hVR', hexp', hinit', hlt⟩ | ⟨R₂, c₂, d₂, hEq1, hd₂, hVR2, hexp2, hinit2⟩
        · exact ⟨1, by rw [pown_eq_iterate, Function.iterate_one, ← hexp1]; exact hwin1⟩
        · rcases ih R'.length (by omega) R' rfl hVR' hinit' with ⟨m, hm⟩
          refine ⟨m + 2, ?_⟩
          rw [pown_eq_iterate, Function.iterate_succ_apply, Function.iterate_succ_apply,
              ← hexp1, ← hexp', ← pown_eq_iterate]
          exact hm
        · have hS2len : ((c₂, d₂) :: R₂).length = R.length := by rw [← hS1len, hEq1]; simp
          rcases step_or_rotate hn hk1 hk2n hVR2 hinit2 with hwin2 |
              ⟨R', hVR', hexp', hinit', hlt⟩ | ⟨R₃, c₃, d₃, hEq2, hd₃, hVR3, hexp3, hinit3⟩
          · exact ⟨2, by rw [pown_eq_iterate, Function.iterate_succ_apply, Function.iterate_one, ← hexp1, ← hexp2]; exact hwin2⟩
          · rcases ih R'.length (by omega) R' rfl hVR' hinit' with ⟨m, hm⟩
            refine ⟨m + 3, ?_⟩
            rw [pown_eq_iterate, Function.iterate_succ_apply, Function.iterate_succ_apply,
                Function.iterate_succ_apply, ← hexp1, ← hexp2, ← hexp', ← pown_eq_iterate]
            exact hm
          · have hS3len : ((c₃, d₃) :: R₃).length = R.length := by rw [← hS2len, hEq2]; simp
            rcases step_or_rotate hn hk1 hk2n hVR3 hinit3 with hwin3 |
                ⟨R', hVR', hexp', hinit', hlt⟩ | ⟨R₄, c₄, d₄, hEq3, hd₄, _, _, _⟩
            · exact ⟨3, by rw [pown_eq_iterate, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_one, ← hexp1, ← hexp2, ← hexp3]; exact hwin3⟩
            · rcases ih R'.length (by omega) R' rfl hVR' hinit' with ⟨m, hm⟩
              refine ⟨m + 4, ?_⟩
              rw [pown_eq_iterate, Function.iterate_succ_apply, Function.iterate_succ_apply,
                  Function.iterate_succ_apply, Function.iterate_succ_apply,
                  ← hexp1, ← hexp2, ← hexp3, ← hexp', ← pown_eq_iterate]
              exact hm
            · -- All 4 rotations popped distinct runs from R!
              exfalso
              have hR1_len : 3 ≤ R₁.length := by rw [hEq0] at hlen4; simp at hlen4; omega
              have hR1_split : ∃ A, R₁ = A ++ [(c₂, d₂)] := by
                have hneA : R₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
                have hsp := List.dropLast_append_getLast hneA
                have hS1_eq : ((c₁, d₁) :: R₁.dropLast) ++ [R₁.getLast hneA] = R₂ ++ [(c₂, d₂)] := by
                  simpa [hsp] using hEq1
                have hlast := List.append_inj_right' hS1_eq rfl
                have hpair : R₁.getLast hneA = (c₂, d₂) := by simpa using hlast
                exact ⟨R₁.dropLast, by rw [← hpair, hsp]⟩
              rcases hR1_split with ⟨A, hA⟩
              have hR2_eq : R₂ = (c₁, d₁) :: A := by
                have hS1_eq : ((c₁, d₁) :: A) ++ [(c₂, d₂)] = R₂ ++ [(c₂, d₂)] := by
                  simpa [hA] using hEq1
                exact (List.append_inj_left' hS1_eq rfl).symm
              have hA_len : 2 ≤ A.length := by rw [hA] at hR1_len; simp at hR1_len; omega
              have hA_split : ∃ B, A = B ++ [(c₃, d₃)] := by
                have hneB : A ≠ [] := List.ne_nil_of_length_pos (by omega)
                have hsp := List.dropLast_append_getLast hneB
                have hS2_eq : ((c₂, d₂) :: (c₁, d₁) :: A.dropLast) ++ [A.getLast hneB] = R₃ ++ [(c₃, d₃)] := by
                  simpa [hR2_eq, hsp] using hEq2
                have hlast := List.append_inj_right' hS2_eq rfl
                have hpair : A.getLast hneB = (c₃, d₃) := by simpa using hlast
                exact ⟨A.dropLast, by rw [← hpair, hsp]⟩
              rcases hA_split with ⟨B, hB⟩
              have hR3_eq : R₃ = (c₂, d₂) :: (c₁, d₁) :: B := by
                have hS2_eq : ((c₂, d₂) :: (c₁, d₁) :: B) ++ [(c₃, d₃)] = R₃ ++ [(c₃, d₃)] := by
                  simpa [hR2_eq, hB] using hEq2
                exact (List.append_inj_left' hS2_eq rfl).symm
              have hB_len : 1 ≤ B.length := by rw [hB] at hA_len; simp at hA_len; omega
              have hB_split : ∃ C, B = C ++ [(c₄, d₄)] := by
                have hneC : B ≠ [] := List.ne_nil_of_length_pos (by omega)
                have hsp := List.dropLast_append_getLast hneC
                have hS3_eq : ((c₃, d₃) :: (c₂, d₂) :: (c₁, d₁) :: B.dropLast) ++ [B.getLast hneC] = R₄ ++ [(c₄, d₄)] := by
                  simpa [hR3_eq, hsp] using hEq3
                have hlast := List.append_inj_right' hS3_eq rfl
                have hpair : B.getLast hneC = (c₄, d₄) := by simpa using hlast
                exact ⟨B.dropLast, by rw [← hpair, hsp]⟩
              rcases hB_split with ⟨C, hC⟩
              have hsumR : sumLen R = 2 * n := by rw [← length_expand, (initial_spec hinit).1]
              have hsum_decomp : sumLen R = sumLen C + d₄ + d₃ + d₂ + d₁ := by
                rw [hEq0, hA, hB, hC]
                simp [sumLen, add_assoc]
              omega

private lemma sufficiency {n k : ℕ} (hn : 0 < n) (hk1 : n ≤ k) (hk2 : 2 * k ≤ 3 * n + 1) :
    ∀ I ∈ initial n, ∃ m : ℕ, checkLeft n (pown k m I) = true := by
  intro I hI
  rcases exists_rle I (initial_spec hI).2.1 with ⟨R, hR, hexp⟩
  rw [← hexp] at hI ⊢
  exact sufficiency_rle hn hk1 hk2 R.length R rfl hR hI

end Imo2022P1Proof

theorem imo_2022_p1 (n : ℕ) (hn : n > 0) :
    {(n', k) | n = n' ∧ k ≥ 1 ∧ k ≤ 2 * n ∧ (∀ I ∈ initial n, ∃ m : ℕ, checkLeft n' (pown k m I))} =
    ((fun n => {p | p.1 = n ∧ n ≤ p.2 ∧ p.2 ≤ ⌈(3 * n : ℝ) / 2⌉₊}) : ℕ → Set (ℕ × ℕ) ) n := by
  ext ⟨n', k⟩
  simp only [Set.mem_setOf_eq]
  rw [Imo2022P1Proof.ceil_three_mul_div_two hn]
  constructor
  · rintro ⟨rfl, hk1, hk2, hall⟩
    refine ⟨rfl, ?_, ?_⟩
    · by_contra hlt
      push_neg at hlt
      rcases Imo2022P1Proof.necessity_low hk1 hlt with ⟨I, hI, hno⟩
      rcases hall I hI with ⟨m, hm⟩
      exact hno m hm
    · by_contra hgt
      have hhigh : 3 * n + 1 < 2 * k := by omega
      rcases Imo2022P1Proof.necessity_high hk2 hhigh with ⟨I, hI, hno⟩
      rcases hall I hI with ⟨m, hm⟩
      exact hno m hm
  · rintro ⟨hn', hk1, hk2⟩
    subst hn'
    have h2k : 2 * k ≤ 3 * n' + 1 := by omega
    refine ⟨rfl, by omega, by omega, Imo2022P1Proof.sufficiency hn hk1 h2k⟩
