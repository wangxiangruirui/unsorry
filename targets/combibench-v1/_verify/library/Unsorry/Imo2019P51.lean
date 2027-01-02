import Mathlib

abbrev Coin := Fin 2
abbrev Coin.H : Coin := 0
abbrev Coin.T : Coin := 1
abbrev CoinConfig (n : ℕ) := Fin n → Coin
def CoinConfig.countH {n : ℕ} (c : CoinConfig n) : ℕ := (List.ofFn c).count .H
def CoinConfig.flip {n : ℕ} (c : CoinConfig n) (k : ℕ) : CoinConfig n :=
  fun i => if i.val + 1 = k then
    match c i with
    | .H => .T
    | .T => .H
  else c i
def CoinConfig.update {n : ℕ} (c : CoinConfig n) : Option (CoinConfig n) :=
  if c.countH = 0 then none else .some <| c.flip c.countH
def CoinConfig.updateMultipleTimes {n : ℕ} (c : CoinConfig n) : ℕ → Option (CoinConfig n)
  | 0 => if c.countH = 0 then none else .some c
  | k+1 => c.updateMultipleTimes k >>= update

private def coinSwap (x : Coin) : Coin :=
  match x with
  | .H => .T
  | .T => .H

private lemma coinSwap_swap (x : Coin) : coinSwap (coinSwap x) = x := by
  fin_cases x <;> rfl

private lemma coinSwap_eq_H_iff (x : Coin) : coinSwap x = .H ↔ x ≠ .H := by
  fin_cases x <;> decide

private lemma coin_eq_H_or_T (x : Coin) : x = .H ∨ x = .T := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma countH_eq_card {n : ℕ} (c : CoinConfig n) :
    c.countH = (Finset.univ.filter (fun i : Fin n => c i = .H)).card := by
  unfold CoinConfig.countH
  rw [Finset.card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    by_cases h : c 0 = .H <;> simp [h, add_comm]

private lemma countH_le {n : ℕ} (c : CoinConfig n) : c.countH ≤ n := by
  rw [countH_eq_card]
  calc (Finset.univ.filter (fun i : Fin n => c i = .H)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

private lemma countH_succ {n : ℕ} (c : CoinConfig (n + 1)) :
    c.countH = CoinConfig.countH (Fin.init c) + if c (Fin.last n) = .H then 1 else 0 := by
  rw [countH_eq_card, countH_eq_card, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  rfl

private def revSwap {n : ℕ} (c : CoinConfig n) : CoinConfig n :=
  fun i => coinSwap (c i.rev)

private lemma countH_revSwap_add {n : ℕ} (c : CoinConfig n) :
    (revSwap c).countH + c.countH = n := by
  rw [countH_eq_card, countH_eq_card]
  have h1 : (Finset.univ.filter (fun i : Fin n => revSwap c i = .H)).card =
      (Finset.univ.filter (fun i : Fin n => c i ≠ .H)).card := by
    refine Finset.card_bij (fun i _ => i.rev) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, revSwap, coinSwap_eq_H_iff] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.rev_injective h
    · intro j hj
      refine ⟨j.rev, ?_, Fin.rev_rev j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, revSwap, Fin.rev_rev,
        coinSwap_eq_H_iff] at hj ⊢
      exact hj
  rw [h1, add_comm, Finset.filter_card_add_filter_neg_card_eq_card, Finset.card_univ,
    Fintype.card_fin]

private def step {n : ℕ} (c : CoinConfig n) : CoinConfig n :=
  if c.countH = 0 then c else c.flip c.countH

private lemma step_last_T {n : ℕ} (c : CoinConfig (n + 1)) (hT : c (Fin.last n) = .T) :
    step c (Fin.last n) = .T ∧ Fin.init (step c) = step (Fin.init c) := by
  have hcnt : c.countH = CoinConfig.countH (Fin.init c) := by
    rw [countH_succ, hT]
    simp
  have hle : c.countH ≤ n := by
    rw [hcnt]
    exact countH_le (Fin.init c)
  by_cases h0 : c.countH = 0
  · have h0' : CoinConfig.countH (Fin.init c) = 0 := by omega
    simp [step, h0, h0', hT]
  · have h0' : CoinConfig.countH (Fin.init c) ≠ 0 := by omega
    refine ⟨?_, ?_⟩
    · simp only [step, if_neg h0, CoinConfig.flip, Fin.val_last]
      rw [if_neg (by omega : ¬ n + 1 = c.countH)]
      exact hT
    · funext i
      simp only [step, if_neg h0', Fin.init, CoinConfig.flip, Fin.coe_castSucc, hcnt]

private lemma iter_step_last_T {n : ℕ} (c : CoinConfig (n + 1)) (hT : c (Fin.last n) = .T) :
    ∀ k : ℕ, (step^[k] c) (Fin.last n) = .T ∧ Fin.init (step^[k] c) = step^[k] (Fin.init c)
  | 0 => ⟨hT, rfl⟩
  | k + 1 => by
    obtain ⟨hTk, hinitk⟩ := iter_step_last_T c hT k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨hT', hinit'⟩ := step_last_T (step^[k] c) hTk
    exact ⟨hT', by rw [hinit', hinitk]⟩

private lemma step_last_H_pos {n : ℕ} (c : CoinConfig (n + 1)) (hH : c (Fin.last n) = .H)
    (hpos : (revSwap (Fin.init c)).countH ≠ 0) :
    step c (Fin.last n) = .H ∧ revSwap (Fin.init (step c)) = step (revSwap (Fin.init c)) := by
  have hsum := countH_revSwap_add (Fin.init c)
  have hcnt : c.countH = CoinConfig.countH (Fin.init c) + 1 := by
    rw [countH_succ, hH]
    simp
  have hc0 : c.countH ≠ 0 := by omega
  have hcn : c.countH ≤ n := by omega
  refine ⟨?_, ?_⟩
  · simp only [step, if_neg hc0, CoinConfig.flip, Fin.val_last]
    rw [if_neg (by omega : ¬ n + 1 = c.countH)]
    exact hH
  · funext i
    simp only [revSwap, Fin.init, step, if_neg hc0, if_neg hpos, CoinConfig.flip, Fin.coe_castSucc]
    have hiff : i.rev.val + 1 = c.countH ↔ i.val + 1 = (revSwap (Fin.init c)).countH := by
      rw [Fin.val_rev]
      omega
    by_cases hcond : i.val + 1 = (revSwap (Fin.init c)).countH
    · rw [if_pos (hiff.mpr hcond), if_pos hcond]
      change coinSwap (coinSwap (c i.rev.castSucc)) = coinSwap (coinSwap (c i.rev.castSucc))
      rfl
    · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]

private lemma step_last_H_zero {n : ℕ} (c : CoinConfig (n + 1)) (hH : c (Fin.last n) = .H)
    (hzero : (revSwap (Fin.init c)).countH = 0) :
    step c (Fin.last n) = .T := by
  have hsum := countH_revSwap_add (Fin.init c)
  have hcnt : c.countH = n + 1 := by
    rw [countH_succ, hH]
    simp only [↓reduceIte]
    omega
  unfold step
  rw [if_neg (by omega : c.countH ≠ 0)]
  unfold CoinConfig.flip
  rw [Fin.val_last, hcnt, if_pos rfl, hH]

private lemma exists_iter_step_zero : ∀ (n : ℕ) (c : CoinConfig n),
    ∃ N : ℕ, (step^[N] c).countH = 0
  | 0, c => ⟨0, by simp [countH_eq_card]⟩
  | n + 1, c => by
    have hT_case : ∀ c' : CoinConfig (n + 1), c' (Fin.last n) = .T →
        ∃ N : ℕ, (step^[N] c').countH = 0 := by
      intro c' hT
      obtain ⟨N, hN⟩ := exists_iter_step_zero n (Fin.init c')
      refine ⟨N, ?_⟩
      obtain ⟨hTN, hinitN⟩ := iter_step_last_T c' hT N
      rw [countH_succ, hTN, hinitN, hN]
      simp
    rcases coin_eq_H_or_T (c (Fin.last n)) with hH | hT
    · obtain ⟨M, hM⟩ := exists_iter_step_zero n (revSwap (Fin.init c))
      suffices ∀ (M : ℕ) (c' : CoinConfig (n + 1)),
          c' (Fin.last n) = .H →
          (step^[M] (revSwap (Fin.init c'))).countH = 0 →
          ∃ N : ℕ, (step^[N] c').countH = 0 from this M c hH hM
      intro M
      induction M with
      | zero =>
        intro c' hH' hzero
        obtain ⟨N, hN⟩ := hT_case (step c') (step_last_H_zero c' hH' hzero)
        exact ⟨N + 1, by simpa [Function.iterate_succ_apply] using hN⟩
      | succ M ih =>
        intro c' hH' hzero
        by_cases hpos : (revSwap (Fin.init c')).countH = 0
        · obtain ⟨N, hN⟩ := hT_case (step c') (step_last_H_zero c' hH' hpos)
          exact ⟨N + 1, by simpa [Function.iterate_succ_apply] using hN⟩
        · obtain ⟨hH1, hrev1⟩ := step_last_H_pos c' hH' hpos
          rw [Function.iterate_succ_apply, ← hrev1] at hzero
          obtain ⟨N, hN⟩ := ih (step c') hH1 hzero
          exact ⟨N + 1, by simpa [Function.iterate_succ_apply] using hN⟩
    · exact hT_case c hT

private lemma terminates_of_step {n : ℕ} {c : CoinConfig n} (hc0 : c.countH ≠ 0)
    (hnext : ∃ N : ℕ, (c.flip c.countH).updateMultipleTimes N = none) :
    ∃ N : ℕ, c.updateMultipleTimes N = none := by
  let c' := c.flip c.countH
  by_cases hc'0 : c'.countH = 0
  · refine ⟨2, ?_⟩
    simp [CoinConfig.updateMultipleTimes, CoinConfig.update, hc0, c', hc'0]
  · have hshift : ∀ k : ℕ, c.updateMultipleTimes (k + 1) = c'.updateMultipleTimes k := by
      intro k
      induction k with
      | zero =>
        simp [CoinConfig.updateMultipleTimes, CoinConfig.update, hc0, c', hc'0]
      | succ k ih =>
        change c.updateMultipleTimes (k + 1) >>= CoinConfig.update =
          c'.updateMultipleTimes k >>= CoinConfig.update
        rw [ih]
    obtain ⟨N, hN⟩ := hnext
    exact ⟨N + 1, by rw [hshift N]; exact hN⟩

private lemma terminates_of_iter_step {n : ℕ} :
    ∀ (N : ℕ) (c : CoinConfig n), (step^[N] c).countH = 0 →
      ∃ M : ℕ, c.updateMultipleTimes M = none
  | 0, c, h0 => by
    simp only [Function.iterate_zero, id_eq] at h0
    exact ⟨0, by simp [CoinConfig.updateMultipleTimes, h0]⟩
  | N + 1, c, h0 => by
    by_cases hc0 : c.countH = 0
    · exact ⟨0, by simp [CoinConfig.updateMultipleTimes, hc0]⟩
    · rw [Function.iterate_succ_apply] at h0
      have hstep : step c = c.flip c.countH := by simp [step, hc0]
      rw [hstep] at h0
      exact terminates_of_step hc0 (terminates_of_iter_step N (c.flip c.countH) h0)

theorem imo_2019_p5_1 {n : ℕ} (_hn : n > 0) :
    ∀ (c : CoinConfig n), ∃ N : ℕ, c.updateMultipleTimes N = .none := by
  intro c
  obtain ⟨N, hN⟩ := exists_iter_step_zero n c
  exact terminates_of_iter_step N c hN
