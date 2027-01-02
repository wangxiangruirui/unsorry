import Mathlib

def ValidSeq (c : ℝ) {n : ℕ} (x : Fin n → ℝ) : Prop := (∀ i : Fin n, 0 ≤ x i) ∧
  (∀ i : Fin n, Even (i : ℕ) → (∑ j ≤ i, x j) ≤ c * ((i : ℕ) + 1)) ∧
  (∀ i : Fin n, Odd (i : ℕ) → (∑ j ≤ i, (x j) ^ 2) ≤ ((i : ℕ) + 1))
def Wins (c : ℝ) (p : ℕ) {n : ℕ} (x : Fin n → ℝ) : Prop := ∃ i : Fin n, (i : ℕ) % 2 ≠ p ∧
  IsLeast {j : Fin n | ¬ ValidSeq c (Fin.take ((j : ℕ) + 1) (by omega) x)} i
abbrev Strategy : Type := ⦃k : ℕ⦄ → (Fin k → ℝ) → ℝ
def Strategy.play (s : Strategy) (p : ℕ) (opponentMoves : ℕ → ℝ) : (k : ℕ) → Fin k → ℝ
| 0 => Fin.elim0
| k + 1 => Fin.snoc (s.play p opponentMoves k)
    (if k % 2 = p then s (s.play p opponentMoves k) else opponentMoves k)
def Strategy.Winning (s : Strategy) (c : ℝ) (p : ℕ) : Prop :=
  ∀ opponentMoves : ℕ → ℝ, ∃ k : ℕ, Wins c p (s.play p opponentMoves k)

noncomputable def Imo2025p5.answer : Set ℝ × Set ℝ :=
  (Set.Ioi (1 / Real.sqrt 2), Set.Iio (1 / Real.sqrt 2))
export Imo2025p5 (answer)

/-! ### Basic properties of `Fin.take`, `ValidSeq`, and `Strategy.play` -/

private lemma sum_Iic_fin_eq {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    (∑ j ≤ i, g j) = ∑ r : Fin ((i : ℕ) + 1), g ⟨r.1, by omega⟩ := by
  refine Finset.sum_bij (fun j hj => (⟨j.1, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj))⟩ : Fin ((i : ℕ) + 1)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ _ a₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro r _
    refine ⟨⟨r.1, by omega⟩, Finset.mem_Iic.mpr (Fin.mk_le_mk.mpr (by omega)), ?_⟩
    exact Fin.ext rfl
  · intro j _
    rfl

private lemma sum_Iic_take {m n : ℕ} (h : m ≤ n) (x : Fin n → ℝ) (f : ℝ → ℝ) (i : Fin m) :
    (∑ j ≤ i, f (Fin.take m h x j)) = ∑ j ≤ i.castLE h, f (x j) := by
  rw [sum_Iic_fin_eq, sum_Iic_fin_eq]
  rfl

private lemma sum_Iic_take_id {m n : ℕ} (h : m ≤ n) (x : Fin n → ℝ) (i : Fin m) :
    (∑ j ≤ i, Fin.take m h x j) = ∑ j ≤ i.castLE h, x j :=
  sum_Iic_take h x id i

private lemma sum_Iic_last {m : ℕ} (g : Fin (m + 1) → ℝ) :
    (∑ j ≤ Fin.last m, g j) = ∑ j : Fin (m + 1), g j := by
  congr 1
  ext j
  simp [Fin.le_last]

private lemma validSeq_take {c : ℝ} {m n : ℕ} (h : m ≤ n) {x : Fin n → ℝ}
    (hx : ValidSeq c x) : ValidSeq c (Fin.take m h x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact hx.1 (i.castLE h)
  · intro i hi
    rw [sum_Iic_take_id h x i]
    exact hx.2.1 (i.castLE h) hi
  · intro i hi
    rw [sum_Iic_take h x (· ^ 2) i]
    exact hx.2.2 (i.castLE h) hi

private lemma validSeq_succ_iff {c : ℝ} {m : ℕ} (x : Fin (m + 1) → ℝ) :
    ValidSeq c x ↔
      ValidSeq c (Fin.take m (Nat.le_succ m) x) ∧
      0 ≤ x (Fin.last m) ∧
      (Even m → (∑ j : Fin (m + 1), x j) ≤ c * ((m : ℝ) + 1)) ∧
      (Odd m → (∑ j : Fin (m + 1), (x j) ^ 2) ≤ (m : ℝ) + 1) := by
  constructor
  · intro hx
    refine ⟨validSeq_take (Nat.le_succ m) hx, hx.1 (Fin.last m), ?_, ?_⟩
    · intro hm
      have := hx.2.1 (Fin.last m) hm
      simpa [sum_Iic_last] using this
    · intro hm
      have := hx.2.2 (Fin.last m) hm
      simpa [sum_Iic_last] using this
  · rintro ⟨hprev, hlast0, heven, hodd⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hi : (i : ℕ) < m
      · exact hprev.1 ⟨i.1, hi⟩
      · have hieq : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hieq]
        exact hlast0
    · intro i hi
      by_cases hlt : (i : ℕ) < m
      · let i' : Fin m := ⟨i.1, hlt⟩
        have hieq : i = i'.castLE (Nat.le_succ m) := Fin.ext rfl
        rw [hieq, ← sum_Iic_take_id (Nat.le_succ m) x i']
        exact hprev.2.1 i' hi
      · have hieq : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hieq, sum_Iic_last]
        exact heven (by simpa [hieq] using hi)
    · intro i hi
      by_cases hlt : (i : ℕ) < m
      · let i' : Fin m := ⟨i.1, hlt⟩
        have hieq : i = i'.castLE (Nat.le_succ m) := Fin.ext rfl
        rw [hieq, ← sum_Iic_take (Nat.le_succ m) x (· ^ 2) i']
        exact hprev.2.2 i' hi
      · have hieq : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hieq, sum_Iic_last]
        exact hodd (by simpa [hieq] using hi)

private lemma take_play (s : Strategy) (p : ℕ) (opp : ℕ → ℝ) {m k : ℕ} (h : m ≤ k) :
    Fin.take m h (s.play p opp k) = s.play p opp m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    funext i
    rfl
  | succ d ih =>
    funext i
    rw [Fin.take_apply]
    have hcast : i.castLE (by omega : m ≤ m + d + 1) = (i.castLE (by omega : m ≤ m + d)).castSucc :=
      Fin.ext rfl
    rw [hcast]
    simp only [Strategy.play, Fin.snoc_castSucc]
    exact congrFun (ih (by omega)) i

private lemma play_last (s : Strategy) (p : ℕ) (opp : ℕ → ℝ) (k : ℕ) :
    s.play p opp (k + 1) (Fin.last k) =
      if k % 2 = p then s (s.play p opp k) else opp k := by
  simp [Strategy.play, Fin.snoc_last]

private lemma play_castSucc (s : Strategy) (p : ℕ) (opp : ℕ → ℝ) (k : ℕ) (i : Fin k) :
    s.play p opp (k + 1) i.castSucc = s.play p opp k i := by
  simp [Strategy.play, Fin.snoc_castSucc]

private lemma play_apply_eq (s : Strategy) (p : ℕ) (opp : ℕ → ℝ) {k : ℕ} (j : Fin k) :
    s.play p opp k j = s.play p opp (j.1 + 1) (Fin.last j.1) := by
  have h := congrFun (take_play s p opp (by omega : j.1 + 1 ≤ k)) (Fin.last j.1)
  simpa [Fin.take] using h

private lemma exists_least_invalid {c : ℝ} {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n)
    (h : ¬ ValidSeq c x) :
    ∃ i : Fin n, IsLeast {j : Fin n | ¬ ValidSeq c (Fin.take ((j : ℕ) + 1) (by omega) x)} i := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun j : Fin n => ¬ ValidSeq c (Fin.take ((j : ℕ) + 1) (by omega) x))
  have hne : S.Nonempty := by
    refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro hv
    apply h
    have hv' := validSeq_take (by omega : n ≤ (n - 1) + 1) hv
    have heq : Fin.take n (by omega) (Fin.take ((n - 1) + 1) (by omega) x) = x := by
      funext j
      rfl
    rwa [heq] at hv'
  refine ⟨S.min' hne, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  · intro j hj
    exact Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

/-! ### Sum splitting and Cauchy-Schwarz -/

private lemma sum_fin_two_mul :
    ∀ (t : ℕ) (g : Fin (2 * t) → ℝ),
      (∑ j : Fin (2 * t), g j) =
        ∑ r : Fin t, (g ⟨2 * r.1, by omega⟩ + g ⟨2 * r.1 + 1, by omega⟩)
  | 0, _ => by simp
  | t + 1, g => by
    have h1 : (∑ j : Fin (2 * (t + 1)), g j) =
        (∑ j : Fin (2 * t + 1), g j.castSucc) + g (Fin.last (2 * t + 1)) :=
      Fin.sum_univ_castSucc g
    have h2 : (∑ j : Fin (2 * t + 1), g j.castSucc) =
        (∑ j : Fin (2 * t), g j.castSucc.castSucc) + g (Fin.last (2 * t)).castSucc :=
      Fin.sum_univ_castSucc (fun j : Fin (2 * t + 1) => g j.castSucc)
    rw [h1, h2, sum_fin_two_mul t (fun j : Fin (2 * t) => g j.castSucc.castSucc),
      Fin.sum_univ_castSucc, add_assoc]
    congr 1

private lemma sq_sum_le_mul_sum_sq {t : ℕ} (y : Fin t → ℝ) :
    (∑ r : Fin t, y r) ^ 2 ≤ (t : ℝ) * ∑ r : Fin t, (y r) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin t)) (fun _ => (1 : ℝ)) y
  simpa using h

private lemma sum_le_sqrt_two_mul_of_even_zero {t : ℕ} (x : Fin (2 * t) → ℝ)
    (heven : ∀ r : Fin t, x ⟨2 * r.1, by omega⟩ = 0)
    (hsq : (∑ j : Fin (2 * t), (x j) ^ 2) ≤ 2 * (t : ℝ)) :
    (∑ j : Fin (2 * t), x j) ≤ Real.sqrt 2 * (t : ℝ) := by
  let y : Fin t → ℝ := fun r => x ⟨2 * r.1 + 1, by omega⟩
  have hsum : (∑ j : Fin (2 * t), x j) = ∑ r : Fin t, y r := by
    rw [sum_fin_two_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [y, heven r]
  have hsq_eq : (∑ j : Fin (2 * t), (x j) ^ 2) = ∑ r : Fin t, (y r) ^ 2 := by
    rw [sum_fin_two_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [y, heven r]
  rw [hsq_eq] at hsq
  rw [hsum]
  have hcs := sq_sum_le_mul_sum_sq y
  have hle : (∑ r : Fin t, y r) ^ 2 ≤ (Real.sqrt 2 * (t : ℝ)) ^ 2 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (∑ r : Fin t, y r) ^ 2
        ≤ (t : ℝ) * ∑ r : Fin t, (y r) ^ 2 := hcs
      _ ≤ (t : ℝ) * (2 * (t : ℝ)) := by nlinarith
      _ = (Real.sqrt 2 * (t : ℝ)) ^ 2 := by nlinarith [hsq2]
  have hrhs : 0 ≤ Real.sqrt 2 * (t : ℝ) := by positivity
  nlinarith

/-! ### Mutual play of two strategies -/

private def mutualPlay (s₀ s₁ : Strategy) : (k : ℕ) → Fin k → ℝ
  | 0 => Fin.elim0
  | k + 1 => Fin.snoc (mutualPlay s₀ s₁ k)
      (if k % 2 = 0 then s₀ (mutualPlay s₀ s₁ k) else s₁ (mutualPlay s₀ s₁ k))

private def mutualMoves (s₀ s₁ : Strategy) (k : ℕ) : ℝ :=
  mutualPlay s₀ s₁ (k + 1) (Fin.last k)

private lemma play_zero_mutualMoves (s₀ s₁ : Strategy) :
    ∀ k : ℕ, s₀.play 0 (mutualMoves s₀ s₁) k = mutualPlay s₀ s₁ k
  | 0 => rfl
  | k + 1 => by
    simp only [Strategy.play, mutualPlay, mutualMoves, Fin.snoc_last,
      play_zero_mutualMoves s₀ s₁ k]
    split_ifs <;> rfl

private lemma play_one_mutualMoves (s₀ s₁ : Strategy) :
    ∀ k : ℕ, s₁.play 1 (mutualMoves s₀ s₁) k = mutualPlay s₀ s₁ k
  | 0 => rfl
  | k + 1 => by
    simp only [Strategy.play, mutualPlay, mutualMoves, Fin.snoc_last,
      play_one_mutualMoves s₀ s₁ k]
    by_cases h : k % 2 = 0
    · have h1 : ¬ k % 2 = 1 := by omega
      rw [if_neg h1, if_pos h]
    · have h1 : k % 2 = 1 := by omega
      rw [if_pos h1, if_neg h]

/-! ### Bazza's strategy: `c < 1 / √2` winning, `c ≤ 1 / √2` non-losing -/

private noncomputable def bazzaStrategy : Strategy := fun {k} x =>
  match k with
  | 0 => 0
  | m + 1 => Real.sqrt (2 - (x (Fin.last m)) ^ 2)

private lemma bazza_invariant {c : ℝ} (hc : c ≤ 1 / Real.sqrt 2) (opp : ℕ → ℝ) :
    ∀ t : ℕ, ValidSeq c (bazzaStrategy.play 1 opp (2 * t + 1)) →
      ValidSeq c (bazzaStrategy.play 1 opp (2 * t + 2)) ∧
      (∑ j : Fin (2 * t + 2), (bazzaStrategy.play 1 opp (2 * t + 2) j) ^ 2) = 2 * ((t : ℝ) + 1) ∧
      Real.sqrt 2 * ((t : ℝ) + 1) ≤
        (∑ j : Fin (2 * t + 2), bazzaStrategy.play 1 opp (2 * t + 2) j) ∧
      0 ≤ c + (t : ℝ) * (2 * c - Real.sqrt 2) := by
  intro t
  induction t with
  | zero =>
    intro hvalid
    have hu_nonneg : 0 ≤ bazzaStrategy.play 1 opp 1 (Fin.last 0) :=
      ((validSeq_succ_iff _).mp hvalid).2.1
    have hu_le : (∑ j : Fin 1, bazzaStrategy.play 1 opp 1 j) ≤ c * ((0 : ℝ) + 1) := by
      simpa using ((validSeq_succ_iff _).mp hvalid).2.2.1 ⟨0, rfl⟩
    set u := bazzaStrategy.play 1 opp 1 (Fin.last 0)
    have hsum1 : (∑ j : Fin 1, bazzaStrategy.play 1 opp 1 j) = u := by simp [u]
    rw [hsum1] at hu_le
    have hc_nonneg : 0 ≤ c := by linarith
    have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hu_le_inv : u ≤ 1 / Real.sqrt 2 := by linarith
    have hu_sq : u ^ 2 ≤ 2 := by
      have h1 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, hsqrt2_sq]
      nlinarith
    set v := bazzaStrategy.play 1 opp 2 (Fin.last 1)
    have hv_eq : v = Real.sqrt (2 - u ^ 2) := by
      simp only [v, play_last, show 1 % 2 = 1 from rfl, ↓reduceIte, bazzaStrategy, u]
    have hv_nonneg : 0 ≤ v := by rw [hv_eq]; exact Real.sqrt_nonneg _
    have hv_sq : v ^ 2 = 2 - u ^ 2 := by rw [hv_eq]; exact Real.sq_sqrt (by linarith)
    have huv_sum : Real.sqrt 2 ≤ u + v := by nlinarith [Real.sqrt_nonneg 2, hsqrt2_sq]
    have hsq2 : (∑ j : Fin 2, (bazzaStrategy.play 1 opp 2 j) ^ 2) = 2 * ((0 : ℝ) + 1) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_one]
      have h0 : bazzaStrategy.play 1 opp 2 (0 : Fin 1).castSucc = u := by
        rw [play_castSucc]; rfl
      rw [h0]
      change u ^ 2 + v ^ 2 = 2 * (0 + 1)
      linarith
    have hlin2 : Real.sqrt 2 * ((0 : ℝ) + 1) ≤ ∑ j : Fin 2, bazzaStrategy.play 1 opp 2 j := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_one]
      have h0 : bazzaStrategy.play 1 opp 2 (0 : Fin 1).castSucc = u := by
        rw [play_castSucc]; rfl
      rw [h0]
      change Real.sqrt 2 * (0 + 1) ≤ u + v
      linarith
    have hvalid2 : ValidSeq c (bazzaStrategy.play 1 opp 2) := by
      rw [validSeq_succ_iff]
      refine ⟨?_, hv_nonneg, ?_, ?_⟩
      · rw [take_play]
        exact hvalid
      · intro hev; obtain ⟨k, hk⟩ := hev; omega
      · intro _
        rw [hsq2]
        norm_num
    refine ⟨hvalid2, ?_, ?_, ?_⟩
    · simpa using hsq2
    · simpa using hlin2
    · simpa using hc_nonneg
  | succ t ih =>
    intro hvalid
    have hvalid_prev : ValidSeq c (bazzaStrategy.play 1 opp (2 * t + 1)) := by
      have h := validSeq_take (by omega : 2 * t + 1 ≤ 2 * (t + 1) + 1) hvalid
      rwa [take_play] at h
    obtain ⟨_, hsq_prev, hlin_prev, _⟩ := ih hvalid_prev
    have hsq_prev' :
        (∑ j : Fin (2 * (t + 1)), (bazzaStrategy.play 1 opp (2 * (t + 1)) j) ^ 2) =
          2 * ((t : ℝ) + 1) := hsq_prev
    have hlin_prev' :
        Real.sqrt 2 * ((t : ℝ) + 1) ≤
          ∑ j : Fin (2 * (t + 1)), bazzaStrategy.play 1 opp (2 * (t + 1)) j := hlin_prev
    set u := bazzaStrategy.play 1 opp (2 * (t + 1) + 1) (Fin.last (2 * (t + 1)))
    have hu_nonneg : 0 ≤ u := ((validSeq_succ_iff _).mp hvalid).2.1
    have hsum_le :
        (∑ j : Fin (2 * (t + 1) + 1), bazzaStrategy.play 1 opp (2 * (t + 1) + 1) j) ≤
          c * (((2 * (t + 1) : ℕ) : ℝ) + 1) :=
      ((validSeq_succ_iff _).mp hvalid).2.2.1 ⟨t + 1, by omega⟩
    have hsum_split :
        (∑ j : Fin (2 * (t + 1) + 1), bazzaStrategy.play 1 opp (2 * (t + 1) + 1) j) =
          (∑ j : Fin (2 * (t + 1)), bazzaStrategy.play 1 opp (2 * (t + 1)) j) + u := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      exact play_castSucc bazzaStrategy 1 opp (2 * (t + 1)) j
    rw [hsum_split] at hsum_le
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2c_le : 2 * c - Real.sqrt 2 ≤ 0 := by
      have h1 : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
        field_simp [hsqrt2_pos.ne']
        linarith [hsqrt2_sq]
      linarith
    have hu_bound : u ≤ c + ((t + 1 : ℕ) : ℝ) * (2 * c - Real.sqrt 2) := by
      push_cast at hsum_le ⊢
      linarith
    have hbound_nonneg : 0 ≤ c + ((t + 1 : ℕ) : ℝ) * (2 * c - Real.sqrt 2) := by
      linarith
    have hu_le_inv : u ≤ 1 / Real.sqrt 2 := by
      have hnonpos : ((t + 1 : ℕ) : ℝ) * (2 * c - Real.sqrt 2) ≤ 0 := by nlinarith
      linarith
    have hu_sq : u ^ 2 ≤ 2 := by
      have h1 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, hsqrt2_sq]
      nlinarith
    set v := bazzaStrategy.play 1 opp (2 * (t + 1) + 2) (Fin.last (2 * (t + 1) + 1))
    have hv_eq : v = Real.sqrt (2 - u ^ 2) := by
      have hmod : (2 * (t + 1) + 1) % 2 = 1 := by omega
      simp only [v, play_last, hmod, ↓reduceIte, bazzaStrategy, u]
    have hv_nonneg : 0 ≤ v := by rw [hv_eq]; exact Real.sqrt_nonneg _
    have hv_sq : v ^ 2 = 2 - u ^ 2 := by rw [hv_eq]; exact Real.sq_sqrt (by linarith)
    have huv_sum : Real.sqrt 2 ≤ u + v := by nlinarith [hsqrt2_pos, hsqrt2_sq]
    have hsq_new :
        (∑ j : Fin (2 * (t + 1) + 2), (bazzaStrategy.play 1 opp (2 * (t + 1) + 2) j) ^ 2) =
          2 * (((t + 1 : ℕ) : ℝ) + 1) := by
      rw [Fin.sum_univ_castSucc]
      have hinit :
          (∑ j : Fin (2 * (t + 1) + 1),
            (bazzaStrategy.play 1 opp (2 * (t + 1) + 2) j.castSucc) ^ 2) =
          (∑ j : Fin (2 * (t + 1) + 1),
            (bazzaStrategy.play 1 opp (2 * (t + 1) + 1) j) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [play_castSucc]
      rw [hinit, Fin.sum_univ_castSucc]
      have hinit2 :
          (∑ j : Fin (2 * (t + 1)),
            (bazzaStrategy.play 1 opp (2 * (t + 1) + 1) j.castSucc) ^ 2) =
          (∑ j : Fin (2 * (t + 1)), (bazzaStrategy.play 1 opp (2 * (t + 1)) j) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact congrArg (· ^ 2) (play_castSucc bazzaStrategy 1 opp (2 * (t + 1)) j)
      rw [hinit2, hsq_prev']
      change 2 * ((t : ℝ) + 1) + u ^ 2 + v ^ 2 = 2 * (((t + 1 : ℕ) : ℝ) + 1)
      push_cast
      linarith
    have hlin_new :
        Real.sqrt 2 * (((t + 1 : ℕ) : ℝ) + 1) ≤
          ∑ j : Fin (2 * (t + 1) + 2), bazzaStrategy.play 1 opp (2 * (t + 1) + 2) j := by
      rw [Fin.sum_univ_castSucc]
      have hinit :
          (∑ j : Fin (2 * (t + 1) + 1),
            bazzaStrategy.play 1 opp (2 * (t + 1) + 2) j.castSucc) =
          (∑ j : Fin (2 * (t + 1) + 1),
            bazzaStrategy.play 1 opp (2 * (t + 1) + 1) j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [play_castSucc]
      rw [hinit, hsum_split]
      change Real.sqrt 2 * (((t + 1 : ℕ) : ℝ) + 1) ≤
        (∑ j : Fin (2 * (t + 1)), bazzaStrategy.play 1 opp (2 * (t + 1)) j) + u + v
      push_cast
      linarith
    have hvalid_new : ValidSeq c (bazzaStrategy.play 1 opp (2 * (t + 1) + 2)) := by
      rw [validSeq_succ_iff]
      refine ⟨?_, hv_nonneg, ?_, ?_⟩
      · rw [take_play]
        exact hvalid
      · intro hev; obtain ⟨k, hk⟩ := hev; omega
      · intro _
        rw [hsq_new]
        push_cast
        linarith
    exact ⟨hvalid_new, hsq_new, hlin_new, hbound_nonneg⟩

private lemma bazza_wins_of_lt {c : ℝ} (hc : c < 1 / Real.sqrt 2) :
    bazzaStrategy.Winning c 1 := by
  intro opp
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdelta_pos : 0 < Real.sqrt 2 - 2 * c := by
    have h1 : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
      field_simp [hsqrt2_pos.ne']
      linarith [hsqrt2_sq]
    linarith
  obtain ⟨T, hT⟩ := exists_nat_gt (c / (Real.sqrt 2 - 2 * c))
  have hT_neg : c + (T : ℝ) * (2 * c - Real.sqrt 2) < 0 := by
    have hmul : c < (T : ℝ) * (Real.sqrt 2 - 2 * c) := (div_lt_iff₀ hdelta_pos).mp hT
    linarith
  refine ⟨2 * T + 1, ?_⟩
  have hnot_valid : ¬ ValidSeq c (bazzaStrategy.play 1 opp (2 * T + 1)) := by
    intro hv
    have hge := (bazza_invariant hc.le opp T hv).2.2.2
    linarith
  obtain ⟨i, hi_least⟩ := exists_least_invalid (bazzaStrategy.play 1 opp (2 * T + 1))
    (by omega) hnot_valid
  refine ⟨i, ?_, hi_least⟩
  intro hodd_mod
  let t := i.1 / 2
  have hi_eq : i.1 = 2 * t + 1 := by omega
  let jprev : Fin (2 * T + 1) := ⟨2 * t, by omega⟩
  have hjprev_lt : jprev < i := Fin.mk_lt_mk.mpr (by omega)
  have hjprev_valid : ValidSeq c (Fin.take ((jprev : ℕ) + 1) (by omega)
      (bazzaStrategy.play 1 opp (2 * T + 1))) := by
    by_contra hnv
    exact not_le_of_gt hjprev_lt (hi_least.2 hnv)
  rw [take_play] at hjprev_valid
  have hnext_valid : ValidSeq c (bazzaStrategy.play 1 opp (2 * t + 2)) :=
    (bazza_invariant hc.le opp t hjprev_valid).1
  have hi_valid : ValidSeq c (Fin.take ((i : ℕ) + 1) (by omega)
      (bazzaStrategy.play 1 opp (2 * T + 1))) := by
    rw [take_play]
    have hi_len : (i : ℕ) + 1 = 2 * t + 2 := by omega
    rw [hi_len]
    exact hnext_valid
  exact hi_least.1 hi_valid

private lemma not_alice_winning_of_le {c : ℝ} (hc : c ≤ 1 / Real.sqrt 2) (s : Strategy) :
    ¬ s.Winning c 0 := by
  intro hwin
  obtain ⟨k, i, hi_mod, hi_least⟩ := hwin (mutualMoves s bazzaStrategy)
  have hplay_eq : s.play 0 (mutualMoves s bazzaStrategy) k =
      bazzaStrategy.play 1 (mutualMoves s bazzaStrategy) k := by
    rw [play_zero_mutualMoves, play_one_mutualMoves]
  rw [hplay_eq] at hi_least
  let t := i.1 / 2
  have hi_eq : i.1 = 2 * t + 1 := by omega
  let jprev : Fin k := ⟨2 * t, by omega⟩
  have hjprev_lt : jprev < i := Fin.mk_lt_mk.mpr (by omega)
  have hjprev_valid : ValidSeq c (Fin.take ((jprev : ℕ) + 1) (by omega)
      (bazzaStrategy.play 1 (mutualMoves s bazzaStrategy) k)) := by
    by_contra hnv
    exact not_le_of_gt hjprev_lt (hi_least.2 hnv)
  rw [take_play] at hjprev_valid
  have hnext_valid : ValidSeq c (bazzaStrategy.play 1 (mutualMoves s bazzaStrategy) (2 * t + 2)) :=
    (bazza_invariant hc (mutualMoves s bazzaStrategy) t hjprev_valid).1
  have hi_valid : ValidSeq c (Fin.take ((i : ℕ) + 1) (by omega)
      (bazzaStrategy.play 1 (mutualMoves s bazzaStrategy) k)) := by
    rw [take_play]
    have hi_len : (i : ℕ) + 1 = 2 * t + 2 := by omega
    rw [hi_len]
    exact hnext_valid
  exact hi_least.1 hi_valid

/-! ### Alice's strategy: `c ≥ 1 / √2` non-losing, `c > 1 / √2` winning -/

private lemma not_bazza_winning_of_ge {c : ℝ} (hc : 1 / Real.sqrt 2 ≤ c) (s : Strategy) :
    ¬ s.Winning c 1 := by
  intro hwin
  obtain ⟨k, i, hi_mod, hi_least⟩ := hwin (fun _ => 0)
  have hi_even : i.1 % 2 = 0 := by omega
  let t := i.1 / 2
  have hi_eq : i.1 = 2 * t := by omega
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc_pos : 0 ≤ c := by
    have : 0 < 1 / Real.sqrt 2 := div_pos one_pos hsqrt2_pos
    linarith
  have hi_valid : ValidSeq c (Fin.take ((i : ℕ) + 1) (by omega) (s.play 1 (fun _ => 0) k)) := by
    rw [take_play]
    have hplay_even : ∀ r : ℕ, s.play 1 (fun _ => 0) (2 * r + 1) (Fin.last (2 * r)) = 0 := by
      intro r
      rw [play_last]
      have hmod : ¬ (2 * r) % 2 = 1 := by omega
      rw [if_neg hmod]
    cases ht : t with
    | zero =>
      have hi0 : i.1 = 0 := by omega
      rw [hi0]
      rw [validSeq_succ_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
      · simpa using (hplay_even 0).ge
      · intro _
        rw [Fin.sum_univ_one]
        have : s.play 1 (fun _ => 0) 1 0 = 0 := hplay_even 0
        rw [this]
        simp only [Nat.cast_zero, zero_add, mul_one]
        exact hc_pos
      · intro hodd; obtain ⟨u, hu⟩ := hodd; omega
    | succ t' =>
      let jprev : Fin k := ⟨2 * t' + 1, by omega⟩
      have hjprev_lt : jprev < i := Fin.mk_lt_mk.mpr (by omega)
      have hjprev_valid : ValidSeq c (s.play 1 (fun _ => 0) (2 * (t' + 1))) := by
        have h : ValidSeq c (Fin.take ((jprev : ℕ) + 1) (by omega)
            (s.play 1 (fun _ => 0) k)) := by
          by_contra hnv
          exact not_le_of_gt hjprev_lt (hi_least.2 hnv)
        rw [take_play] at h
        exact h
      have hi_eq' : i.1 = 2 * (t' + 1) := by omega
      rw [hi_eq', validSeq_succ_iff]
      have hlast0 : s.play 1 (fun _ => 0) (2 * (t' + 1) + 1) (Fin.last (2 * (t' + 1))) = 0 :=
        hplay_even (t' + 1)
      refine ⟨?_, hlast0.ge, ?_, ?_⟩
      · rw [take_play]
        exact hjprev_valid
      · intro _
        rw [Fin.sum_univ_castSucc, hlast0, add_zero]
        have hinit :
            (∑ j : Fin (2 * (t' + 1)),
              s.play 1 (fun _ => 0) (2 * (t' + 1) + 1) j.castSucc) =
            ∑ j : Fin (2 * (t' + 1)), s.play 1 (fun _ => 0) (2 * (t' + 1)) j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [play_castSucc]
        rw [hinit]
        have hsq_bound :
            (∑ j : Fin (2 * (t' + 1)), (s.play 1 (fun _ => 0) (2 * (t' + 1)) j) ^ 2) ≤
              2 * ((t' + 1 : ℕ) : ℝ) := by
          have h := ((validSeq_succ_iff (m := 2 * t' + 1) _).mp hjprev_valid).2.2.2 ⟨t', rfl⟩
          calc (∑ j : Fin (2 * (t' + 1)), (s.play 1 (fun _ => 0) (2 * (t' + 1)) j) ^ 2)
              ≤ ((2 * t' + 1 : ℕ) : ℝ) + 1 := h
            _ = 2 * ((t' + 1 : ℕ) : ℝ) := by push_cast; ring
        have hcs :
            (∑ j : Fin (2 * (t' + 1)), s.play 1 (fun _ => 0) (2 * (t' + 1)) j) ≤
              Real.sqrt 2 * ((t' + 1 : ℕ) : ℝ) := by
          refine sum_le_sqrt_two_mul_of_even_zero _ ?_ hsq_bound
          intro r
          rw [play_apply_eq]
          exact hplay_even r.1
        have h2c_ge : Real.sqrt 2 ≤ 2 * c := by
          have h1 : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
            field_simp [hsqrt2_pos.ne']
            linarith [hsqrt2_sq]
          linarith
        have hmul : Real.sqrt 2 * ((t' + 1 : ℕ) : ℝ) ≤ c * (((2 * (t' + 1) : ℕ) : ℝ) + 1) := by
          push_cast
          nlinarith
        linarith
      · intro hodd; obtain ⟨u, hu⟩ := hodd; omega
  exact hi_least.1 hi_valid

private noncomputable def aliceStrategy (c : ℝ) (T : ℕ) : Strategy := fun {k} x =>
  if k = 2 * T then c * ((2 * T : ℝ) + 1) - ∑ j : Fin k, x j else 0

private lemma alice_wins_of_gt {c : ℝ} (hc : 1 / Real.sqrt 2 < c) :
    ∃ s : Strategy, s.Winning c 0 := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc_pos : 0 < c := lt_trans (div_pos one_pos hsqrt2_pos) hc
  have hdelta_pos : 0 < 2 * c - Real.sqrt 2 := by
    have h1 : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
      field_simp [hsqrt2_pos.ne']
      linarith [hsqrt2_sq]
    linarith
  obtain ⟨T0, hT0⟩ := exists_nat_gt (4 / (2 * c - Real.sqrt 2) ^ 2)
  let T : ℕ := T0 + 1
  have hT_pos : 1 ≤ T := by omega
  have hT_sq : (2 * (T : ℝ) + 2) < ((T : ℝ) * (2 * c - Real.sqrt 2)) ^ 2 := by
    have hT_gt : 4 / (2 * c - Real.sqrt 2) ^ 2 < (T : ℝ) := by
      have : (T0 : ℝ) < (T : ℝ) := by exact_mod_cast (show T0 < T0 + 1 by omega)
      linarith
    have h4 : 4 < (T : ℝ) * (2 * c - Real.sqrt 2) ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hdelta_pos)).mp hT_gt
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
    nlinarith
  refine ⟨aliceStrategy c T, fun opp => ?_⟩
  let s := aliceStrategy c T
  refine ⟨2 * T + 2, ?_⟩
  have heven_zero : ∀ r : ℕ, r < T → s.play 0 opp (2 * r + 1) (Fin.last (2 * r)) = 0 := by
    intro r hr
    rw [play_last]
    have hmod : (2 * r) % 2 = 0 := by omega
    have hne : 2 * r ≠ 2 * T := by omega
    simp [s, aliceStrategy, hmod, hne]
  have hnot_valid : ¬ ValidSeq c (s.play 0 opp (2 * T + 2)) := by
    intro hv
    have hv_prev : ValidSeq c (s.play 0 opp (2 * T)) := by
      have h := validSeq_take (by omega : 2 * T ≤ 2 * T + 2) hv
      rwa [take_play] at h
    have hsq_prev :
        (∑ j : Fin (2 * T), (s.play 0 opp (2 * T) j) ^ 2) ≤ 2 * (T : ℝ) := by
      have h := hv_prev.2.2 ⟨2 * T - 1, by omega⟩ ⟨T - 1, by show 2 * T - 1 = 2 * (T - 1) + 1; omega⟩
      have hsum_all :
          (∑ j ≤ (⟨2 * T - 1, by omega⟩ : Fin (2 * T)), (s.play 0 opp (2 * T) j) ^ 2) =
            ∑ j : Fin (2 * T), (s.play 0 opp (2 * T) j) ^ 2 := by
        congr 1
        ext j
        simp [Fin.le_iff_val_le_val]
        omega
      rw [hsum_all] at h
      have hcast : ((2 * T - 1 : ℕ) : ℝ) + 1 = 2 * (T : ℝ) := by
        have : 2 * T - 1 + 1 = 2 * T := by omega
        exact_mod_cast this
      linarith
    have hcs : (∑ j : Fin (2 * T), s.play 0 opp (2 * T) j) ≤ Real.sqrt 2 * (T : ℝ) := by
      refine sum_le_sqrt_two_mul_of_even_zero _ ?_ hsq_prev
      intro r
      rw [play_apply_eq]
      exact heven_zero r.1 r.2
    have hx2T :
        s.play 0 opp (2 * T + 2) ⟨2 * T, by omega⟩ =
          c * ((2 * T : ℝ) + 1) - ∑ j : Fin (2 * T), s.play 0 opp (2 * T) j := by
      rw [play_apply_eq, play_last]
      have hmod : (2 * T) % 2 = 0 := by omega
      simp [s, aliceStrategy, hmod]
    have hx2T_ge : (T : ℝ) * (2 * c - Real.sqrt 2) ≤ s.play 0 opp (2 * T + 2) ⟨2 * T, by omega⟩ := by
      rw [hx2T]
      linarith
    have hsq_all :
        (∑ j : Fin (2 * T + 2), (s.play 0 opp (2 * T + 2) j) ^ 2) ≤ 2 * (T : ℝ) + 2 := by
      have h := ((validSeq_succ_iff _).mp hv).2.2.2 ⟨T, by omega⟩
      push_cast at h
      linarith
    have hsingle :
        (s.play 0 opp (2 * T + 2) ⟨2 * T, by omega⟩) ^ 2 ≤
          ∑ j : Fin (2 * T + 2), (s.play 0 opp (2 * T + 2) j) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin (2 * T + 2) => (s.play 0 opp (2 * T + 2) j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ _)
    have hTdelta_nonneg : 0 ≤ (T : ℝ) * (2 * c - Real.sqrt 2) := by positivity
    have hsq_ge : ((T : ℝ) * (2 * c - Real.sqrt 2)) ^ 2 ≤
        (s.play 0 opp (2 * T + 2) ⟨2 * T, by omega⟩) ^ 2 := by nlinarith
    linarith
  obtain ⟨i, hi_least⟩ := exists_least_invalid (s.play 0 opp (2 * T + 2)) (by omega) hnot_valid
  refine ⟨i, ?_, hi_least⟩
  intro heven_mod
  let t := i.1 / 2
  have hi_eq : i.1 = 2 * t := by omega
  have ht_le : t ≤ T := by omega
  have hi_valid : ValidSeq c (Fin.take ((i : ℕ) + 1) (by omega) (s.play 0 opp (2 * T + 2))) := by
    rw [take_play]
    cases ht : t with
    | zero =>
      have hi0 : i.1 = 0 := by omega
      rw [hi0, validSeq_succ_iff]
      have h0 : s.play 0 opp 1 (Fin.last 0) = 0 := heven_zero 0 hT_pos
      refine ⟨?_, h0.ge, ?_, ?_⟩
      · exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
      · intro _
        rw [Fin.sum_univ_one]
        have h0' : s.play 0 opp 1 0 = 0 := h0
        rw [h0']
        simp only [Nat.cast_zero, zero_add, mul_one]
        exact hc_pos.le
      · intro hodd; obtain ⟨u, hu⟩ := hodd; omega
    | succ t' =>
      let jprev : Fin (2 * T + 2) := ⟨2 * t' + 1, by omega⟩
      have hjprev_lt : jprev < i := Fin.mk_lt_mk.mpr (by omega)
      have hjprev_valid : ValidSeq c (s.play 0 opp (2 * (t' + 1))) := by
        have h : ValidSeq c (Fin.take ((jprev : ℕ) + 1) (by omega)
            (s.play 0 opp (2 * T + 2))) := by
          by_contra hnv
          exact not_le_of_gt hjprev_lt (hi_least.2 hnv)
        rw [take_play] at h
        exact h
      have hi_eq' : i.1 = 2 * (t' + 1) := by omega
      have hsq_prev :
          (∑ j : Fin (2 * (t' + 1)), (s.play 0 opp (2 * (t' + 1)) j) ^ 2) ≤
            2 * ((t' + 1 : ℕ) : ℝ) := by
        have h := ((validSeq_succ_iff (m := 2 * t' + 1) _).mp hjprev_valid).2.2.2 ⟨t', rfl⟩
        calc (∑ j : Fin (2 * (t' + 1)), (s.play 0 opp (2 * (t' + 1)) j) ^ 2)
            ≤ ((2 * t' + 1 : ℕ) : ℝ) + 1 := h
          _ = 2 * ((t' + 1 : ℕ) : ℝ) := by push_cast; ring
      have hcs :
          (∑ j : Fin (2 * (t' + 1)), s.play 0 opp (2 * (t' + 1)) j) ≤
            Real.sqrt 2 * ((t' + 1 : ℕ) : ℝ) := by
        refine sum_le_sqrt_two_mul_of_even_zero _ ?_ hsq_prev
        intro r
        rw [play_apply_eq]
        exact heven_zero r.1 (by omega)
      rw [hi_eq', validSeq_succ_iff]
      have hinit_sum :
          (∑ j : Fin (2 * (t' + 1)),
            s.play 0 opp (2 * (t' + 1) + 1) j.castSucc) =
          ∑ j : Fin (2 * (t' + 1)), s.play 0 opp (2 * (t' + 1)) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [play_castSucc]
      have hbound_rhs : Real.sqrt 2 * ((t' + 1 : ℕ) : ℝ) ≤ c * (((2 * (t' + 1) : ℕ) : ℝ) + 1) := by
        push_cast
        nlinarith
      by_cases hEqT : t' + 1 = T
      · have hlast :
            s.play 0 opp (2 * (t' + 1) + 1) (Fin.last (2 * (t' + 1))) =
              c * (((2 * (t' + 1) : ℕ) : ℝ) + 1) -
                ∑ j : Fin (2 * (t' + 1)), s.play 0 opp (2 * (t' + 1)) j := by
          rw [play_last]
          have hmod : (2 * (t' + 1)) % 2 = 0 := by omega
          rw [if_pos hmod]
          change aliceStrategy c T (s.play 0 opp (2 * (t' + 1))) = _
          unfold aliceStrategy
          rw [if_pos (by omega : 2 * (t' + 1) = 2 * T)]
          congr 1
          rw [← hEqT]
          push_cast
          ring
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [take_play]
          exact hjprev_valid
        · rw [hlast]
          linarith
        · intro _
          rw [Fin.sum_univ_castSucc, hinit_sum, hlast]
          linarith
        · intro hodd; obtain ⟨u, hu⟩ := hodd; omega
      · have hlast0 : s.play 0 opp (2 * (t' + 1) + 1) (Fin.last (2 * (t' + 1))) = 0 :=
          heven_zero (t' + 1) (by omega)
        refine ⟨?_, hlast0.ge, ?_, ?_⟩
        · rw [take_play]
          exact hjprev_valid
        · intro _
          rw [Fin.sum_univ_castSucc, hinit_sum, hlast0, add_zero]
          linarith
        · intro hodd; obtain ⟨u, hu⟩ := hodd; omega
  exact hi_least.1 hi_valid

theorem imo2025p5 :
    ({c : ℝ | ∃ s : Strategy, s.Winning c 0}, {c : ℝ | ∃ s : Strategy, s.Winning c 1}) =
      answer := by
  apply Prod.ext
  · ext c
    simp only [Set.mem_setOf_eq, Imo2025p5.answer, Set.mem_Ioi]
    constructor
    · rintro ⟨s, hs⟩
      by_contra hle
      exact not_alice_winning_of_le (not_lt.mp hle) s hs
    · exact alice_wins_of_gt
  · ext c
    simp only [Set.mem_setOf_eq, Imo2025p5.answer, Set.mem_Iio]
    constructor
    · rintro ⟨s, hs⟩
      by_contra hge
      exact not_bazza_winning_of_ge (not_lt.mp hge) s hs
    · intro hc
      exact ⟨bazzaStrategy, bazza_wins_of_lt hc⟩
