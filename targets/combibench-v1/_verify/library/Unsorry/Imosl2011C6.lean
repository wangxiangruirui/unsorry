import Mathlib

def appears (W : ℤ → Fin 2) (U : Σ n, Fin n → Fin 2) : Prop :=
  ∃ k, ∀ i : Fin U.1, U.2 i = W (k + i)
def ubiquitous (W : ℤ → Fin 2) (U : Σ n, Fin n → Fin 2) : Prop :=
  appears W ⟨U.1 + 1, Fin.snoc U.2 0⟩ ∧
  appears W ⟨U.1 + 1, Fin.snoc U.2 1⟩ ∧
  appears W ⟨U.1 + 1, Fin.cons 0 U.2⟩ ∧
  appears W ⟨U.1 + 1, Fin.cons 1 U.2⟩

private lemma periodic_add_zmul {W : ℤ → Fin 2} {N : ℕ} (hW : Function.Periodic W N)
    (c x : ℤ) : W (x + c * (N : ℤ)) = W x := by
  induction c using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : x + ((k : ℤ) + 1) * (N : ℤ) = (x + (k : ℤ) * (N : ℤ)) + (N : ℤ) := by ring
    rw [h1, hW, ih]
  | pred k ih =>
    have h1 : x + (-(k : ℤ) - 1) * (N : ℤ) + (N : ℤ) = x + -(k : ℤ) * (N : ℤ) := by ring
    rw [← hW (x + (-(k : ℤ) - 1) * (N : ℤ)), h1, ih]

private lemma exists_disagree_of_ne {W : ℤ → Fin 2} {N : ℕ}
    (hW' : ∀ N', 0 < N' ∧ N' < N → ¬ Function.Periodic W N')
    {a b : Fin N} (hab : a ≠ b) :
    ∃ t : ℤ, W ((a.val : ℤ) + t) ≠ W ((b.val : ℤ) + t) := by
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd0 : 0 < b.val - a.val := Nat.sub_pos_of_lt hlt
    have hdN : b.val - a.val < N := lt_of_le_of_lt (Nat.sub_le _ _) b.isLt
    have hnp := hW' (b.val - a.val) ⟨hd0, hdN⟩
    unfold Function.Periodic at hnp
    push_neg at hnp
    rcases hnp with ⟨x, hx⟩
    refine ⟨x - (a.val : ℤ), ?_⟩
    have ha : (a.val : ℤ) + (x - (a.val : ℤ)) = x := by ring
    have hb : (b.val : ℤ) + (x - (a.val : ℤ)) = x + ((b.val - a.val : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]
      ring
    rw [ha, hb]
    exact hx.symm
  · have hd0 : 0 < a.val - b.val := Nat.sub_pos_of_lt hgt
    have hdN : a.val - b.val < N := lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
    have hnp := hW' (a.val - b.val) ⟨hd0, hdN⟩
    unfold Function.Periodic at hnp
    push_neg at hnp
    rcases hnp with ⟨x, hx⟩
    refine ⟨x - (b.val : ℤ), ?_⟩
    have hb : (b.val : ℤ) + (x - (b.val : ℤ)) = x := by ring
    have ha : (a.val : ℤ) + (x - (b.val : ℤ)) = x + ((a.val - b.val : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hgt)]
      ring
    rw [ha, hb]
    exact hx

private lemma exists_fin2_witness {α : Type*} {X : Finset α} {g : α → Fin 2}
    (h : ∃ a ∈ X, ∃ b ∈ X, g a ≠ g b) (v : Fin 2) :
    ∃ c ∈ X, g c = v := by
  rcases h with ⟨a, ha, b, hb, hab⟩
  have hga : g a = 0 ∨ g a = 1 := by omega
  have hgb : g b = 0 ∨ g b = 1 := by omega
  have hv : v = 0 ∨ v = 1 := by omega
  rcases hv with rfl | rfl
  · rcases hga with h0 | h1
    · exact ⟨a, ha, h0⟩
    · rcases hgb with h0' | h1'
      · exact ⟨b, hb, h0'⟩
      · exact absurd (h1.trans h1'.symm) hab
  · rcases hga with h0 | h1
    · rcases hgb with h0' | h1'
      · exact absurd (h0.trans h0'.symm) hab
      · exact ⟨b, hb, h1'⟩
    · exact ⟨a, ha, h1⟩

private lemma split_fin2_card {α : Type*} (X : Finset α) (g : α → Fin 2) (k : ℕ)
    (hcard : 2 * k < X.card) :
    ∃ v : Fin 2, k < (X.filter (fun a => g a = v)).card := by
  classical
  have hunion : X.filter (fun a => g a = 0) ∪ X.filter (fun a => g a = 1) = X := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha
      have : g a = 0 ∨ g a = 1 := by omega
      rcases this with h0 | h1
      · exact Or.inl ⟨ha, h0⟩
      · exact Or.inr ⟨ha, h1⟩
  have hdisj : Disjoint (X.filter (fun a => g a = 0)) (X.filter (fun a => g a = 1)) := by
    rw [Finset.disjoint_filter]
    intro a _ h0 h1
    have : (0 : Fin 2) = 1 := h0.symm.trans h1
    exact absurd this (by decide)
  have hsum : (X.filter (fun a => g a = 0)).card + (X.filter (fun a => g a = 1)).card = X.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  by_contra h
  push_neg at h
  have h0 := h 0
  have h1 := h 1
  omega

private lemma exists_ubiq_step (W : ℤ → Fin 2) (N : ℕ) (hN0 : 0 < N)
    (hW : Function.Periodic W N)
    (hW' : ∀ N', 0 < N' ∧ N' < N → ¬ Function.Periodic W N')
    (X : Finset (Fin N)) (p q : ℤ)
    (hcard : 1 < X.card) (hpq : p ≤ q)
    (hagree : ∀ a ∈ X, ∀ b ∈ X, ∀ t : ℤ, p ≤ t → t ≤ q → W ((a.val : ℤ) + t) = W ((b.val : ℤ) + t)) :
    ∃ (p' q' : ℤ) (U : Σ k, Fin k → Fin 2),
      p' ≤ p ∧ q ≤ q' ∧
      U.1 = (q' - p' + 1).toNat ∧
      ubiquitous W U ∧
      (∀ a ∈ X, ∀ b ∈ X, ∀ t : ℤ, p' ≤ t → t ≤ q' → W ((a.val : ℤ) + t) = W ((b.val : ℤ) + t)) := by
  classical
  obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨t₀, ht₀⟩ := exists_disagree_of_ne hW' hab₁
  have hexR : ∃ d : ℕ, 0 < d ∧ ∃ a ∈ X, ∃ b ∈ X, W ((a.val : ℤ) + (q + (d : ℤ))) ≠ W ((b.val : ℤ) + (q + (d : ℤ))) := by
    let c : ℤ := (q - t₀).toNat + 1
    have hc : q < t₀ + c * (N : ℤ) := by
      have h1 : (N : ℤ) ≥ 1 := by omega
      have h2 : c ≥ 1 := by omega
      have h3 : c * (N : ℤ) ≥ c := le_mul_of_one_le_right (by omega) h1
      omega
    refine ⟨(t₀ + c * (N : ℤ) - q).toNat, by omega, a₁, ha₁, b₁, hb₁, ?_⟩
    have hq : q + ((t₀ + c * (N : ℤ) - q).toNat : ℤ) = t₀ + c * (N : ℤ) := by omega
    rw [hq]
    have ha' : (a₁.val : ℤ) + (t₀ + c * (N : ℤ)) = ((a₁.val : ℤ) + t₀) + c * (N : ℤ) := by ring
    have hb' : (b₁.val : ℤ) + (t₀ + c * (N : ℤ)) = ((b₁.val : ℤ) + t₀) + c * (N : ℤ) := by ring
    rw [ha', hb', periodic_add_zmul hW c, periodic_add_zmul hW c]
    exact ht₀
  have hexL : ∃ d : ℕ, 0 < d ∧ ∃ a ∈ X, ∃ b ∈ X, W ((a.val : ℤ) + (p - (d : ℤ))) ≠ W ((b.val : ℤ) + (p - (d : ℤ))) := by
    let c : ℤ := -(((t₀ - p).toNat : ℤ) + 1)
    have hc : t₀ + c * (N : ℤ) < p := by
      have h1 : (N : ℤ) ≥ 1 := by omega
      have h2 : -c ≥ 1 := by omega
      have h3 : (-c) * (N : ℤ) ≥ -c := le_mul_of_one_le_right (by omega) h1
      have h4 : c * (N : ℤ) ≤ c := by linarith
      omega
    refine ⟨(p - (t₀ + c * (N : ℤ))).toNat, by omega, a₁, ha₁, b₁, hb₁, ?_⟩
    have hp : p - ((p - (t₀ + c * (N : ℤ))).toNat : ℤ) = t₀ + c * (N : ℤ) := by omega
    rw [hp]
    have ha' : (a₁.val : ℤ) + (t₀ + c * (N : ℤ)) = ((a₁.val : ℤ) + t₀) + c * (N : ℤ) := by ring
    have hb' : (b₁.val : ℤ) + (t₀ + c * (N : ℤ)) = ((b₁.val : ℤ) + t₀) + c * (N : ℤ) := by ring
    rw [ha', hb', periodic_add_zmul hW c, periodic_add_zmul hW c]
    exact ht₀
  let dR := Nat.find hexR
  have hdR_spec := Nat.find_spec hexR
  have hdR_pos : 0 < dR := hdR_spec.1
  have hdR_dis : ∃ a ∈ X, ∃ b ∈ X, W ((a.val : ℤ) + (q + (dR : ℤ))) ≠ W ((b.val : ℤ) + (q + (dR : ℤ))) :=
    hdR_spec.2
  have hdR_min : ∀ d : ℕ, 0 < d → d < dR →
      ∀ a ∈ X, ∀ b ∈ X, W ((a.val : ℤ) + (q + (d : ℤ))) = W ((b.val : ℤ) + (q + (d : ℤ))) := by
    intro d hd0 hlt a ha b hb
    by_contra hne
    exact Nat.find_min hexR hlt ⟨hd0, a, ha, b, hb, hne⟩
  let dL := Nat.find hexL
  have hdL_spec := Nat.find_spec hexL
  have hdL_pos : 0 < dL := hdL_spec.1
  have hdL_dis : ∃ a ∈ X, ∃ b ∈ X, W ((a.val : ℤ) + (p - (dL : ℤ))) ≠ W ((b.val : ℤ) + (p - (dL : ℤ))) :=
    hdL_spec.2
  have hdL_min : ∀ d : ℕ, 0 < d → d < dL →
      ∀ a ∈ X, ∀ b ∈ X, W ((a.val : ℤ) + (p - (d : ℤ))) = W ((b.val : ℤ) + (p - (d : ℤ))) := by
    intro d hd0 hlt a ha b hb
    by_contra hne
    exact Nat.find_min hexL hlt ⟨hd0, a, ha, b, hb, hne⟩
  let p' : ℤ := p - (dL : ℤ) + 1
  let q' : ℤ := q + (dR : ℤ) - 1
  have hp'p : p' ≤ p := by omega
  have hqq' : q ≤ q' := by omega
  have hagree' : ∀ a ∈ X, ∀ b ∈ X, ∀ t : ℤ, p' ≤ t → t ≤ q' →
      W ((a.val : ℤ) + t) = W ((b.val : ℤ) + t) := by
    intro a ha b hb t hpt htq
    by_cases h1 : t < p
    · have hd0 : 0 < (p - t).toNat := by omega
      have hdlt : (p - t).toNat < dL := by omega
      have ht : t = p - ((p - t).toNat : ℤ) := by omega
      rw [ht]
      exact hdL_min _ hd0 hdlt a ha b hb
    · by_cases h2 : q < t
      · have hd0 : 0 < (t - q).toNat := by omega
        have hdlt : (t - q).toNat < dR := by omega
        have ht : t = q + ((t - q).toNat : ℤ) := by omega
        rw [ht]
        exact hdR_min _ hd0 hdlt a ha b hb
      · exact hagree a ha b hb t (by omega) (by omega)
  let L : ℕ := (q' - p' + 1).toNat
  have hL_cast : (L : ℤ) = q' - p' + 1 := by omega
  let U : Σ k, Fin k → Fin 2 := ⟨L, fun i => W ((a₁.val : ℤ) + (p' + (i.val : ℤ)))⟩
  have hsnoc : ∀ v : Fin 2, appears W ⟨U.1 + 1, Fin.snoc U.2 v⟩ := by
    intro v
    have hdis : ∃ a ∈ X, ∃ b ∈ X, W ((a.val : ℤ) + (q' + 1)) ≠ W ((b.val : ℤ) + (q' + 1)) := by
      have hq'1 : q' + 1 = q + (dR : ℤ) := by omega
      simpa only [hq'1] using hdR_dis
    obtain ⟨c, hc, hcv⟩ := exists_fin2_witness (g := fun (a : Fin N) => W ((a.val : ℤ) + (q' + 1))) hdis v
    refine ⟨(c.val : ℤ) + p', fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last, Fin.val_last]
      have hidx : (c.val : ℤ) + p' + (U.1 : ℤ) = (c.val : ℤ) + (q' + 1) := by
        change (c.val : ℤ) + p' + (L : ℤ) = (c.val : ℤ) + (q' + 1)
        omega
      rw [hidx]
      exact hcv.symm
    · intro j
      simp only [Fin.snoc_castSucc, Fin.coe_castSucc]
      have hidx : (c.val : ℤ) + p' + (j.val : ℤ) = (c.val : ℤ) + (p' + (j.val : ℤ)) := by ring
      rw [hidx]
      have hj : j.val < L := j.isLt
      exact hagree' a₁ ha₁ c hc (p' + (j.val : ℤ)) (by omega) (by omega)
  have hcons : ∀ v : Fin 2, appears W ⟨U.1 + 1, Fin.cons v U.2⟩ := by
    intro v
    have hdis : ∃ a ∈ X, ∃ b ∈ X, W ((a.val : ℤ) + (p' - 1)) ≠ W ((b.val : ℤ) + (p' - 1)) := by
      have hp'1 : p' - 1 = p - (dL : ℤ) := by omega
      simpa only [hp'1] using hdL_dis
    obtain ⟨c, hc, hcv⟩ := exists_fin2_witness (g := fun (a : Fin N) => W ((a.val : ℤ) + (p' - 1))) hdis v
    refine ⟨(c.val : ℤ) + (p' - 1), fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero, Fin.val_zero, Nat.cast_zero, add_zero]
      exact hcv.symm
    · intro j
      simp only [Fin.cons_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have hidx : (c.val : ℤ) + (p' - 1) + ((j.val : ℤ) + 1) = (c.val : ℤ) + (p' + (j.val : ℤ)) := by ring
      rw [hidx]
      have hj : j.val < L := j.isLt
      exact hagree' a₁ ha₁ c hc (p' + (j.val : ℤ)) (by omega) (by omega)
  exact ⟨p', q', U, hp'p, hqq', rfl, ⟨hsnoc 0, hsnoc 1, hcons 0, hcons 1⟩, hagree'⟩

private lemma exists_ubiq_chain (W : ℤ → Fin 2) (N : ℕ) (hN0 : 0 < N)
    (hW : Function.Periodic W N)
    (hW' : ∀ N', 0 < N' ∧ N' < N → ¬ Function.Periodic W N') :
    ∀ (m : ℕ) (X : Finset (Fin N)) (p q : ℤ),
      2 ^ m < X.card → p ≤ q →
      (∀ a ∈ X, ∀ b ∈ X, ∀ t : ℤ, p ≤ t → t ≤ q → W ((a.val : ℤ) + t) = W ((b.val : ℤ) + t)) →
      ∃ (f : Fin (m + 1) → (Σ k, Fin k → Fin 2)),
        (∀ i, (q - p + 1).toNat ≤ (f i).1) ∧
        (∀ i j : Fin (m + 1), i < j → (f i).1 < (f j).1) ∧
        (∀ i, ubiquitous W (f i)) := by
  intro m
  induction m with
  | zero =>
    intro X p q hcard hpq hagree
    have h1 : 1 < X.card := by simpa using hcard
    obtain ⟨p', q', U, hp'p, hqq', hUlen, hUubiq, _⟩ :=
      exists_ubiq_step W N hN0 hW hW' X p q h1 hpq hagree
    refine ⟨fun _ => U, ?_, ?_, fun _ => hUubiq⟩
    · intro _; dsimp only; omega
    · intro i j hij; omega
  | succ m ih =>
    intro X p q hcard hpq hagree
    have h1 : 1 < X.card := by
      have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    obtain ⟨p', q', U, hp'p, hqq', hUlen, hUubiq, hagree'⟩ :=
      exists_ubiq_step W N hN0 hW hW' X p q h1 hpq hagree
    have h2 : 2 * 2 ^ m < X.card := by
      rw [← pow_succ']
      exact hcard
    obtain ⟨v, hv⟩ := split_fin2_card X (fun a => W ((a.val : ℤ) + (q' + 1))) (2 ^ m) h2
    let X' := X.filter (fun a => W ((a.val : ℤ) + (q' + 1)) = v)
    have hagree'' : ∀ a ∈ X', ∀ b ∈ X', ∀ t : ℤ, p' ≤ t → t ≤ q' + 1 →
        W ((a.val : ℤ) + t) = W ((b.val : ℤ) + t) := by
      intro a ha b hb t hpt htq
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      by_cases hlast : t = q' + 1
      · rw [hlast, ha'.2, hb'.2]
      · exact hagree' a ha'.1 b hb'.1 t hpt (by omega)
    obtain ⟨f', hf'len, hf'mono, hf'ubiq⟩ :=
      ih X' p' (q' + 1) hv (by omega) hagree''
    refine ⟨Fin.cons U f', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero]
        omega
      · intro j
        simp only [Fin.cons_succ]
        have := hf'len j
        omega
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · intro hij; exact absurd hij (lt_irrefl _)
        · intro j' _
          simp only [Fin.cons_zero, Fin.cons_succ]
          have := hf'len j'
          omega
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro hij; exact absurd hij (not_lt.mpr (Fin.zero_le _))
        · intro j' hij
          simp only [Fin.cons_succ]
          exact hf'mono i' j' (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa only [Fin.cons_zero] using hUubiq
      · intro j
        simpa only [Fin.cons_succ] using hf'ubiq j

theorem imosl_2011_c6 (W : ℤ → Fin 2) (n : ℕ+) (N : ℕ) (hN : 2 ^ n.1 < N)
    (hW : Function.Periodic W N) (hW' : ∀ N', 0 < N' ∧ N' < N → ¬ Function.Periodic W N') :
    ∃ (x : Fin n ↪ (Σ k, Fin k → Fin 2)), (∀ i, (x i).1 ≠ 0) ∧ (∀ i, ubiquitous W (x i)) := by
  have hn1 : 1 ≤ n.1 := n.2
  have hN0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
  let m : ℕ := n.1 - 1
  have hm : m + 1 = n.1 := Nat.sub_add_cancel hn1
  have hcardU : 2 * 2 ^ m < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin, ← pow_succ', hm]
    exact hN
  obtain ⟨v, hv⟩ := split_fin2_card (Finset.univ : Finset (Fin N)) (fun a => W (a.val : ℤ)) (2 ^ m) hcardU
  let X₁ := (Finset.univ : Finset (Fin N)).filter (fun a => W (a.val : ℤ) = v)
  have hagree₁ : ∀ a ∈ X₁, ∀ b ∈ X₁, ∀ t : ℤ, 0 ≤ t → t ≤ 0 →
      W ((a.val : ℤ) + t) = W ((b.val : ℤ) + t) := by
    intro a ha b hb t ht0 ht1
    have ht : t = 0 := by omega
    rw [ht, add_zero, add_zero, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
  obtain ⟨f, hflen, hfmono, hfubiq⟩ :=
    exists_ubiq_chain W N hN0 hW hW' m X₁ 0 0 hv (le_refl 0) hagree₁
  let g : Fin n → (Σ k, Fin k → Fin 2) := fun i => f (i.cast hm.symm)
  have hginj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hlen : (g i).1 = (g j).1 := congrArg Sigma.fst hij
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hfmono (i.cast hm.symm) (j.cast hm.symm) hlt
      exact absurd hlen (ne_of_lt this)
    · have := hfmono (j.cast hm.symm) (i.cast hm.symm) hgt
      exact absurd hlen.symm (ne_of_lt this)
  refine ⟨⟨g, hginj⟩, ?_, ?_⟩
  · intro i
    have := hflen (i.cast hm.symm)
    simp only [sub_self, zero_add, Int.toNat_one] at this
    change (f (i.cast hm.symm)).1 ≠ 0
    omega
  · intro i
    exact hfubiq (i.cast hm.symm)
