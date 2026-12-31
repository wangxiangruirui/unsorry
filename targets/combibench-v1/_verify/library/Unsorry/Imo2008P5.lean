import Mathlib

def switch_lamp (n : ℕ+) (switch_label : Fin (2 * n)) (lamps_state : List Bool) : List Bool :=
  List.mapIdx (fun j (x : Bool) => if j = switch_label then ¬x else x) lamps_state
def lamps_final_state (n : ℕ+) (switch_list : List (Fin (2 * n))) : List Bool :=
  match switch_list with
  | [] => (List.ofFn (fun _ : Fin (2 * n) => false))
  | h :: t => switch_lamp n h (lamps_final_state n t)
def final_goal (n : ℕ+) := List.ofFn (fun (i : Fin (2 * n)) => if i.val < n then true else false)
def N (n k : ℕ+) := @Finset.univ (Fin k → Fin (2 * n)) _ |>.filter
  (fun f => lamps_final_state n (List.ofFn f) = final_goal n) |>.card
def M (n k : ℕ+) := @Finset.univ (Fin k → Fin (2 * n)) _ |>.filter
  (fun f => ∀ (i : Fin k), f i < ⟨n.1, lt_two_mul_self n.2⟩) |>.filter
  (fun f => lamps_final_state n (List.ofFn f) = final_goal n) |>.card

private def sgn (b : Bool) : ℤ := if b then -1 else 1

private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> rfl

private lemma sum_sgn_pow (m : ℕ) :
    ∑ b : Bool, sgn b ^ m = if Odd m then 0 else 2 := by
  rw [Fintype.sum_bool]
  simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_pow]
  rcases Nat.even_or_odd m with he | ho
  · have hno : ¬ Odd m := Nat.not_odd_iff_even.mpr he
    rw [if_neg hno, Even.neg_one_pow he]
    norm_num
  · rw [if_pos ho, Odd.neg_one_pow ho]
    norm_num

private lemma sum_sgn_mul_pow (m : ℕ) :
    ∑ b : Bool, sgn b * sgn b ^ m = if Odd m then 2 else 0 := by
  rw [Fintype.sum_bool]
  simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_pow, one_mul]
  rcases Nat.even_or_odd m with he | ho
  · have hno : ¬ Odd m := Nat.not_odd_iff_even.mpr he
    rw [if_neg hno, Even.neg_one_pow he]
    norm_num
  · rw [if_pos ho, Odd.neg_one_pow ho]
    norm_num

private lemma lamps_final_state_eq_ofFn (n : ℕ+) (L : List (Fin (2 * n))) :
    lamps_final_state n L =
      List.ofFn (fun j : Fin (2 * n) => decide (Odd (L.count j))) := by
  induction L with
  | nil =>
    simp [lamps_final_state]
  | cons h t ih =>
    simp only [lamps_final_state, ih, switch_lamp]
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      have hidx : idx < 2 * n.1 := by simpa using h2
      simp only [List.getElem_mapIdx, List.getElem_ofFn]
      by_cases heq : idx = h.1
      · have hj : (⟨idx, hidx⟩ : Fin (2 * n)) = h := Fin.ext heq
        rw [if_pos heq, hj, List.count_cons_self]
        cases hodd : decide (Odd (t.count h))
        · have hne : ¬ Odd (t.count h) := by simpa using hodd
          have hev : Even (t.count h) := Nat.not_odd_iff_even.mp hne
          simp [hev.add_one]
        · have ho : Odd (t.count h) := by simpa using hodd
          have hno : ¬ Odd (t.count h + 1) := Nat.not_odd_iff_even.mpr (ho.add_odd odd_one)
          simp [hno]
      · have hne : (⟨idx, hidx⟩ : Fin (2 * n)) ≠ h := fun e => heq (congr_arg Fin.val e)
        rw [if_neg heq, List.count_cons_of_ne (Ne.symm hne)]

private lemma count_ofFn {m : ℕ} {α : Type*} [DecidableEq α] (f : Fin m → α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter fun i : Fin m => f i = a).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
    by_cases h : f 0 = a
    · rw [h, List.count_cons_self, ih, if_pos rfl, add_comm]
    · rw [List.count_cons_of_ne h, ih, if_neg h, zero_add]

private lemma lamps_iff_odd_card (n k : ℕ+) (f : Fin k → Fin (2 * n)) :
    lamps_final_state n (List.ofFn f) = final_goal n ↔
      ∀ j : Fin (2 * n), Odd ((Finset.univ.filter fun i : Fin k => f i = j).card) ↔ j.val < n.1 := by
  rw [lamps_final_state_eq_ofFn, final_goal, List.ofFn_inj]
  constructor
  · intro h j
    have hj := congrFun h j
    rw [count_ofFn] at hj
    by_cases hlt : j.val < (n : ℕ)
    · rw [if_pos hlt] at hj
      have hlt' : j.val < n.1 := hlt
      simpa [hlt'] using hj
    · rw [if_neg hlt] at hj
      have hlt' : ¬ j.val < n.1 := hlt
      simpa [hlt'] using hj
  · intro h
    funext j
    rw [count_ofFn]
    by_cases hlt : j.val < (n : ℕ)
    · rw [if_pos hlt, decide_eq_true_iff]
      exact (h j).mpr hlt
    · rw [if_neg hlt, decide_eq_false_iff_not]
      intro ho
      exact hlt ((h j).mp ho)

private lemma prod_sgn_eq_prod_pow {m r : ℕ} (ε : Fin m → Bool) (f : Fin r → Fin m) :
    ∏ i : Fin r, sgn (ε (f i)) =
      ∏ j : Fin m, sgn (ε j) ^ (Finset.univ.filter fun i : Fin r => f i = j).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin r => f i = j), sgn (ε (f i)) = sgn (ε j) := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]

private lemma sum_pow_eq_sum_prod {m r : ℕ} (g : Fin m → ℤ) :
    (∑ j : Fin m, g j) ^ r = ∑ f : Fin r → Fin m, ∏ i : Fin r, g (f i) := by
  calc (∑ j : Fin m, g j) ^ r
      = ∏ _i : Fin r, ∑ j : Fin m, g j := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ∑ f : Fin r → Fin m, ∏ i : Fin r, g (f i) := by
        rw [Fintype.prod_sum]

private lemma char_sum_N (n k : ℕ+) :
    (2 : ℤ) ^ (2 * n.1) * (N n k : ℤ) =
      ∑ ε : Fin (2 * n.1) → Bool,
        (∏ j : Fin n.1, sgn (ε ⟨j.1, by omega⟩)) * (∑ j : Fin (2 * n.1), sgn (ε j)) ^ k.1 := by
  have hstep1 :
      ∑ ε : Fin (2 * n.1) → Bool,
        (∏ j : Fin n.1, sgn (ε ⟨j.1, by omega⟩)) * (∑ j : Fin (2 * n.1), sgn (ε j)) ^ k.1 =
      ∑ f : Fin k.1 → Fin (2 * n.1),
        ∑ ε : Fin (2 * n.1) → Bool,
          (∏ j : Fin n.1, sgn (ε ⟨j.1, by omega⟩)) * ∏ i : Fin k.1, sgn (ε (f i)) := by
    simp_rw [sum_pow_eq_sum_prod, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hstep1]
  have hinner : ∀ f : Fin k.1 → Fin (2 * n.1),
      (∑ ε : Fin (2 * n.1) → Bool,
        (∏ j : Fin n.1, sgn (ε ⟨j.1, by omega⟩)) * ∏ i : Fin k.1, sgn (ε (f i))) =
      if (∀ j : Fin (2 * n.1), Odd ((Finset.univ.filter fun i : Fin k.1 => f i = j).card) ↔ j.1 < n.1)
        then (2 : ℤ) ^ (2 * n.1) else 0 := by
    intro f
    have hrew : ∀ ε : Fin (2 * n.1) → Bool,
        (∏ j : Fin n.1, sgn (ε ⟨j.1, by omega⟩)) * ∏ i : Fin k.1, sgn (ε (f i)) =
        ∏ j : Fin (2 * n.1),
          (if j.1 < n.1 then sgn (ε j) * sgn (ε j) ^ (Finset.univ.filter fun i : Fin k.1 => f i = j).card
           else sgn (ε j) ^ (Finset.univ.filter fun i : Fin k.1 => f i = j).card) := by
      intro ε
      rw [prod_sgn_eq_prod_pow ε f]
      have hleft : ∏ j : Fin n.1, sgn (ε ⟨j.1, by omega⟩) =
          ∏ j : Fin (2 * n.1), if j.1 < n.1 then sgn (ε j) else 1 := by
        rw [← Finset.prod_filter]
        refine Finset.prod_bij (fun j _ => (⟨j.1, by omega⟩ : Fin (2 * n.1))) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
        · intro j₁ _ j₂ _ h
          exact Fin.ext (congr_arg (fun z : Fin (2 * n.1) => z.1) h)
        · intro j hj
          have hlt : j.1 < n.1 := (Finset.mem_filter.mp hj).2
          exact ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro j _; rfl
      rw [hleft, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> ring
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (j : Fin (2 * n.1)) (b : Bool) =>
      if j.1 < n.1 then sgn b * sgn b ^ (Finset.univ.filter fun i : Fin k.1 => f i = j).card
      else sgn b ^ (Finset.univ.filter fun i : Fin k.1 => f i = j).card)]
    have hfac : ∀ j : Fin (2 * n.1),
        (∑ b : Bool, if j.1 < n.1 then
            sgn b * sgn b ^ (Finset.univ.filter fun i : Fin k.1 => f i = j).card
          else sgn b ^ (Finset.univ.filter fun i : Fin k.1 => f i = j).card) =
        if (Odd ((Finset.univ.filter fun i : Fin k.1 => f i = j).card) ↔ j.1 < n.1) then 2 else 0 := by
      intro j
      by_cases hlt : j.1 < n.1
      · simp only [hlt, ↓reduceIte, iff_true]
        exact sum_sgn_mul_pow _
      · simp only [hlt, ↓reduceIte, iff_false]
        rw [sum_sgn_pow]
        by_cases ho : Odd ((Finset.univ.filter fun i : Fin k.1 => f i = j).card) <;> simp [ho]
    simp_rw [hfac]
    by_cases hall : ∀ j : Fin (2 * n.1),
        Odd ((Finset.univ.filter fun i : Fin k.1 => f i = j).card) ↔ j.1 < n.1
    · rw [if_pos hall]
      have h2 : ∀ j ∈ (Finset.univ : Finset (Fin (2 * n.1))),
          (if Odd ((Finset.univ.filter fun i : Fin k.1 => f i = j).card) ↔ j.1 < n.1 then (2 : ℤ) else 0) = 2 :=
        fun j _ => if_pos (hall j)
      rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hall]
      have ⟨j₀, hj₀⟩ : ∃ j : Fin (2 * n.1),
          ¬ (Odd ((Finset.univ.filter fun i : Fin k.1 => f i = j).card) ↔ j.1 < n.1) := by
        simpa only [not_forall] using hall
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  simp only [N]
  congr 1
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact lamps_iff_odd_card n k f

private lemma char_sum_M (n k : ℕ+) :
    (2 : ℤ) ^ n.1 * (M n k : ℤ) =
      ∑ x : Fin n.1 → Bool,
        (∏ j : Fin n.1, sgn (x j)) * (∑ j : Fin n.1, sgn (x j)) ^ k.1 := by
  have hstep1 :
      ∑ x : Fin n.1 → Bool,
        (∏ j : Fin n.1, sgn (x j)) * (∑ j : Fin n.1, sgn (x j)) ^ k.1 =
      ∑ g : Fin k.1 → Fin n.1,
        ∑ x : Fin n.1 → Bool,
          (∏ j : Fin n.1, sgn (x j)) * ∏ i : Fin k.1, sgn (x (g i)) := by
    simp_rw [sum_pow_eq_sum_prod, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hstep1]
  have hinner : ∀ g : Fin k.1 → Fin n.1,
      (∑ x : Fin n.1 → Bool,
        (∏ j : Fin n.1, sgn (x j)) * ∏ i : Fin k.1, sgn (x (g i))) =
      if (∀ j : Fin n.1, Odd ((Finset.univ.filter fun i : Fin k.1 => g i = j).card))
        then (2 : ℤ) ^ n.1 else 0 := by
    intro g
    have hrew : ∀ x : Fin n.1 → Bool,
        (∏ j : Fin n.1, sgn (x j)) * ∏ i : Fin k.1, sgn (x (g i)) =
        ∏ j : Fin n.1, sgn (x j) * sgn (x j) ^ (Finset.univ.filter fun i : Fin k.1 => g i = j).card := by
      intro x
      rw [prod_sgn_eq_prod_pow x g, ← Finset.prod_mul_distrib]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (j : Fin n.1) (b : Bool) =>
      sgn b * sgn b ^ (Finset.univ.filter fun i : Fin k.1 => g i = j).card)]
    simp_rw [sum_sgn_mul_pow]
    by_cases hall : ∀ j : Fin n.1, Odd ((Finset.univ.filter fun i : Fin k.1 => g i = j).card)
    · rw [if_pos hall]
      have h2 : ∀ j ∈ (Finset.univ : Finset (Fin n.1)),
          (if Odd ((Finset.univ.filter fun i : Fin k.1 => g i = j).card) then (2 : ℤ) else 0) = 2 :=
        fun j _ => if_pos (hall j)
      rw [Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [if_neg hall]
      push_neg at hall
      rcases hall with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  simp only [M]
  congr 1
  have hn_eq : (n : ℕ) = n.1 := rfl
  refine Finset.card_bij
    (fun f hf => fun i : Fin k.1 =>
      (⟨(f i).1, (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 i⟩ : Fin n.1))
    ?_ ?_ ?_
  · intro f hf
    have hgoal : lamps_final_state n (List.ofFn f) = final_goal n := (Finset.mem_filter.mp hf).2
    have hodd := (lamps_iff_odd_card n k f).mp hgoal
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
    have hj := (hodd ⟨j.1, by omega⟩).mpr j.isLt
    convert hj using 2
    ext i
    simp [Fin.ext_iff]
  · intro f₁ _ f₂ _ heq
    funext i
    have hi := congrFun heq i
    exact Fin.ext (congr_arg (fun z : Fin n.1 => z.1) hi)
  · intro g hg
    have hg_odd : ∀ j : Fin n.1, Odd ((Finset.univ.filter fun i : Fin k.1 => g i = j).card) :=
      (Finset.mem_filter.mp hg).2
    let f : Fin k → Fin (2 * n) := fun i => ⟨(g i).1, by have := (g i).isLt; omega⟩
    refine ⟨f, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (g i).isLt⟩, ?_⟩
      rw [lamps_iff_odd_card]
      intro j
      by_cases hlt : j.1 < n.1
      · simp only [hlt, iff_true]
        have hj := hg_odd ⟨j.1, hlt⟩
        convert hj using 2
        ext i
        simp [f, Fin.ext_iff]
      · simp only [hlt, iff_false]
        have hempty : (Finset.univ.filter fun i : Fin k => f i = j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro i hi
          have heq := congr_arg Fin.val (Finset.mem_filter.mp hi).2
          dsimp only [f] at heq
          have := (g i).isLt
          omega
        rw [hempty, Finset.card_empty]
        exact Nat.not_odd_zero
    · funext i
      exact Fin.ext rfl

private lemma pairing_cancellation (n k : ℕ+) :
    (∑ ε : Fin (2 * n.1) → Bool,
        (∏ j : Fin n.1, sgn (ε ⟨j.1, by omega⟩)) * (∑ j : Fin (2 * n.1), sgn (ε j)) ^ k.1) =
      (2 : ℤ) ^ k.1 *
        ∑ x : Fin n.1 → Bool,
          (∏ j : Fin n.1, sgn (x j)) * (∑ j : Fin n.1, sgn (x j)) ^ k.1 := by
  let splitEquiv : (Fin (2 * n.1) → Bool) ≃ (Fin n.1 → Bool) × (Fin n.1 → Bool) :=
    { toFun := fun ε => (fun j => ε ⟨j.1, by omega⟩, fun j => ε ⟨j.1 + n.1, by omega⟩)
      invFun := fun p j => if h : j.1 < n.1 then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - n.1, by omega⟩
      left_inv := fun ε => by
        funext j
        by_cases h : j.1 < n.1
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1
          exact Fin.ext (by dsimp only; omega)
      right_inv := fun ⟨x, y⟩ => by
        ext j
        · simp [j.isLt]
        · have hnot : ¬ j.1 + n.1 < n.1 := by omega
          simp [hnot] }
  let F : (Fin n.1 → Bool) × (Fin n.1 → Bool) → ℤ :=
    fun p => (∏ j : Fin n.1, sgn (p.1 j)) * (∑ j : Fin n.1, (sgn (p.1 j) + sgn (p.2 j))) ^ k.1
  have hsum_eq :
      (∑ ε : Fin (2 * n.1) → Bool,
        (∏ j : Fin n.1, sgn (ε ⟨j.1, by omega⟩)) * (∑ j : Fin (2 * n.1), sgn (ε j)) ^ k.1) =
      ∑ p : (Fin n.1 → Bool) × (Fin n.1 → Bool), F p := by
    refine Fintype.sum_equiv splitEquiv _ _ fun ε => ?_
    dsimp only [F, splitEquiv, Equiv.coe_fn_mk]
    congr 1
    congr 1
    rw [Finset.sum_add_distrib]
    have hsplit : ∑ j : Fin (2 * n.1), sgn (ε j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n.1) => j.1 < n.1), sgn (ε j)) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n.1) => ¬ j.1 < n.1), sgn (ε j)) := by
      rw [← Finset.sum_union]
      · congr 1
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (iff_true_intro (em _)).symm
      · rw [Finset.disjoint_left]
        intro j h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hsplit]
    congr 1
    · refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin n.1)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h
        dsimp only at h
        exact Fin.ext (congr_arg (fun z : Fin n.1 => z.1) h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      · intro j _
        rfl
    · refine Finset.sum_bij (fun j hj => (⟨j.1 - n.1, by
        have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin n.1)) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ h
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        have hv := congr_arg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro j _
        exact ⟨⟨j.1 + n.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
      · intro j hj
        have hge : ¬ j.1 < n.1 := (Finset.mem_filter.mp hj).2
        have hjeq : j = ⟨j.1 - n.1 + n.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact congr_arg (fun x => sgn (ε x)) hjeq
  rw [hsum_eq]
  let Diag := (Finset.univ : Finset ((Fin n.1 → Bool) × (Fin n.1 → Bool))).filter fun p => p.1 = p.2
  let Off := (Finset.univ : Finset ((Fin n.1 → Bool) × (Fin n.1 → Bool))).filter fun p => p.1 ≠ p.2
  have hpart : (∑ p : (Fin n.1 → Bool) × (Fin n.1 → Bool), F p) =
      (∑ p ∈ Diag, F p) + (∑ p ∈ Off, F p) := by
    rw [← Finset.sum_union]
    · congr 1; ext p; simp [Diag, Off, em]
    · rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hOff_zero : ∑ p ∈ Off, F p = 0 := by
    let diffSet : (Fin n.1 → Bool) × (Fin n.1 → Bool) → Finset (Fin n.1) :=
      fun p => Finset.univ.filter fun j => p.1 j ≠ p.2 j
    have hdiff_ne : ∀ p ∈ Off, (diffSet p).Nonempty := by
      intro p hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      funext j
      by_contra hje
      have : j ∈ diffSet p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hje⟩
      rw [hempty] at this
      exact Finset.notMem_empty _ this
    let τ : (Fin n.1 → Bool) × (Fin n.1 → Bool) → (Fin n.1 → Bool) × (Fin n.1 → Bool) :=
      fun p =>
        if h : (diffSet p).Nonempty then
          let j₀ := (diffSet p).min' h
          (Function.update p.1 j₀ (!p.1 j₀), Function.update p.2 j₀ (!p.2 j₀))
        else p
    have hdiff_τ : ∀ p ∈ Off, diffSet (τ p) = diffSet p := by
      intro p hp
      have hne := hdiff_ne p hp
      dsimp only [τ]
      rw [dif_pos hne]
      set j₀ := (diffSet p).min' hne
      ext j
      simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj : j = j₀
      · subst hj
        simp only [Function.update_self, ne_eq, Bool.not_inj_iff]
      · simp only [Function.update_of_ne hj]
    have hτ_mem : ∀ p ∈ Off, τ p ∈ Off := by
      intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro heq
      have hne := hdiff_ne p hp
      rw [← hdiff_τ p hp] at hne
      rcases hne with ⟨j, hj⟩
      have hneq := (Finset.mem_filter.mp hj).2
      rw [heq] at hneq
      exact hneq rfl
    have hτ_inv : ∀ p ∈ Off, τ (τ p) = p := by
      intro p hp
      have hne := hdiff_ne p hp
      have hne' : (diffSet (τ p)).Nonempty := by rw [hdiff_τ p hp]; exact hne
      have hmin : (diffSet (τ p)).min' hne' = (diffSet p).min' hne := by
        simp_rw [hdiff_τ p hp]
      have hτp : τ p = (Function.update p.1 ((diffSet p).min' hne) (!p.1 ((diffSet p).min' hne)),
          Function.update p.2 ((diffSet p).min' hne) (!p.2 ((diffSet p).min' hne))) := by
        dsimp only [τ]; rw [dif_pos hne]
      have hττp : τ (τ p) =
          (Function.update (τ p).1 ((diffSet (τ p)).min' hne') (!(τ p).1 ((diffSet (τ p)).min' hne')),
           Function.update (τ p).2 ((diffSet (τ p)).min' hne') (!(τ p).2 ((diffSet (τ p)).min' hne'))) := by
        dsimp only [τ]; rw [dif_pos hne']
      rw [hττp, hmin, hτp]
      set j₀ := (diffSet p).min' hne
      ext j
      · by_cases hj : j = j₀
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      · by_cases hj : j = j₀
        · subst hj; simp
        · simp [Function.update_of_ne hj]
    have hF_neg : ∀ p ∈ Off, F (τ p) = -F p := by
      intro p hp
      have hne := hdiff_ne p hp
      dsimp only [F, τ]
      rw [dif_pos hne]
      set j₀ := (diffSet p).min' hne
      have hj₀_ne : p.1 j₀ ≠ p.2 j₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      have hsum_same :
          ∑ j : Fin n.1,
            (sgn (Function.update p.1 j₀ (!p.1 j₀) j) +
             sgn (Function.update p.2 j₀ (!p.2 j₀) j)) =
          ∑ j : Fin n.1, (sgn (p.1 j) + sgn (p.2 j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = j₀
        · subst hj
          simp only [Function.update_self, sgn_not]
          cases h1 : p.1 j₀ <;> cases h2 : p.2 j₀
          · exact absurd (h1.trans h2.symm) hj₀_ne
          · rfl
          · rfl
          · exact absurd (h1.trans h2.symm) hj₀_ne
        · simp only [Function.update_of_ne hj]
      have hprod_neg :
          ∏ j : Fin n.1, sgn (Function.update p.1 j₀ (!p.1 j₀) j) =
          -(∏ j : Fin n.1, sgn (p.1 j)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
        simp only [Function.update_self, sgn_not]
        have hrest :
            ∏ j ∈ Finset.univ.erase j₀, sgn (Function.update p.1 j₀ (!p.1 j₀) j) =
            ∏ j ∈ Finset.univ.erase j₀, sgn (p.1 j) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest, neg_mul]
      rw [hsum_same, hprod_neg, neg_mul]
    have hsum_neg : ∑ p ∈ Off, F p = -(∑ p ∈ Off, F p) := by
      calc ∑ p ∈ Off, F p
          = ∑ p ∈ Off, F (τ p) := by
              symm
              refine Finset.sum_bij (fun p _ => τ p) hτ_mem ?_ ?_ (fun _ _ => rfl)
              · intro p₁ hp₁ p₂ hp₂ heq
                have := congr_arg τ heq
                rwa [hτ_inv p₁ hp₁, hτ_inv p₂ hp₂] at this
              · intro p hp
                exact ⟨τ p, hτ_mem p hp, hτ_inv p hp⟩
        _ = ∑ p ∈ Off, -F p := Finset.sum_congr rfl hF_neg
        _ = -(∑ p ∈ Off, F p) := Finset.sum_neg_distrib F
    omega
  have hDiag : ∑ p ∈ Diag, F p =
      (2 : ℤ) ^ k.1 * ∑ x : Fin n.1 → Bool,
        (∏ j : Fin n.1, sgn (x j)) * (∑ j : Fin n.1, sgn (x j)) ^ k.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext heq (h1.symm.trans (heq.trans h2))
    · intro x _
      exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      dsimp only [F]
      rw [← heq]
      have h2sum : ∑ j : Fin n.1, (sgn (p.1 j) + sgn (p.1 j)) = 2 * ∑ j : Fin n.1, sgn (p.1 j) := by
        rw [Finset.sum_add_distrib, two_mul]
      rw [h2sum, mul_pow]
      ring
  rw [hpart, hOff_zero, add_zero, hDiag]

private lemma M_pos (n k : ℕ+) (hnk : k ≥ n) (heven : Even (k.1 - n.1)) : 0 < M n k := by
  have hn_eq : (n : ℕ) = n.1 := rfl
  have hk_eq : (k : ℕ) = k.1 := rfl
  have hn_pos : 0 < n.1 := n.2
  have hk_ge : n.1 ≤ k.1 := hnk
  let f : Fin k → Fin (2 * n) := fun i =>
    if h : i.1 < n.1 then ⟨i.1, by omega⟩ else ⟨0, by omega⟩
  refine Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩⟩
  · intro i
    dsimp only [f]
    split_ifs with h
    · exact h
    · exact n.2
  · rw [lamps_iff_odd_card]
    intro j
    by_cases hlt : j.1 < n.1
    · simp only [hlt, iff_true]
      by_cases hj0 : j.1 = 0
      · have hfilt : (Finset.univ.filter fun i : Fin k => f i = j) =
            Finset.univ.filter fun i : Fin k => i.1 = 0 ∨ n.1 ≤ i.1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          split_ifs with hi
          · simp only [Fin.ext_iff, hj0]; omega
          · simp only [Fin.ext_iff, hj0]
            simp [show n.1 ≤ i.1 by omega]
        rw [hfilt]
        have hcard : (Finset.univ.filter fun i : Fin k => i.1 = 0 ∨ n.1 ≤ i.1).card =
            1 + (k.1 - n.1) := by
          have hcomp : (Finset.univ.filter fun i : Fin k => i.1 = 0 ∨ n.1 ≤ i.1).card +
              (Finset.univ.filter fun i : Fin k => ¬ (i.1 = 0 ∨ n.1 ≤ i.1)).card = k.1 := by
            rw [← Finset.card_union_of_disjoint]
            · have huniv : (Finset.univ.filter fun i : Fin k => i.1 = 0 ∨ n.1 ≤ i.1) ∪
                  (Finset.univ.filter fun i : Fin k => ¬ (i.1 = 0 ∨ n.1 ≤ i.1)) = Finset.univ := by
                ext i
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                exact iff_true_intro (em _)
              rw [huniv, Finset.card_univ, Fintype.card_fin]
              rfl
            · rw [Finset.disjoint_left]
              intro i h1 h2
              exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hmid : (Finset.univ.filter fun i : Fin k => ¬ (i.1 = 0 ∨ n.1 ≤ i.1)).card = n.1 - 1 := by
            have hbij : (Finset.univ.filter fun i : Fin k => ¬ (i.1 = 0 ∨ n.1 ≤ i.1)).card =
                (Finset.Ico 1 n.1).card := by
              refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
              · intro i hi
                have h := (Finset.mem_filter.mp hi).2
                push_neg at h
                dsimp only
                rw [Finset.mem_Ico]
                omega
              · intro i₁ _ i₂ _ h; exact Fin.ext h
              · intro m hm
                rw [Finset.mem_Ico] at hm
                exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
            rw [hbij, Nat.card_Ico]
          omega
        rw [hcard]
        rcases heven with ⟨t, ht⟩
        exact ⟨t, by omega⟩
      · have hfilt : (Finset.univ.filter fun i : Fin k => f i = j) =
            {⟨j.1, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
          split_ifs with hi
          · simp only [Fin.ext_iff]
          · simp only [Fin.ext_iff]; omega
        rw [hfilt, Finset.card_singleton]
        exact odd_one
    · simp only [hlt, iff_false]
      have hempty : (Finset.univ.filter fun i : Fin k => f i = j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have heq := congr_arg Fin.val (Finset.mem_filter.mp hi).2
        dsimp only [f] at heq
        split_ifs at heq with hi'
        · dsimp only at heq; omega
        · dsimp only at heq; omega
      rw [hempty, Finset.card_empty]
      exact Nat.not_odd_zero

theorem imo_2008_p5 (n k : ℕ+) (hnk : k ≥ n) (hnk' : Even (k - n)) :
    N n k / M n k = ((fun n k => 2 ^ (k.1 - n.1)) : ℕ+ → ℕ+ → ℝ ) n k := by
  have heven : Even (k.1 - n.1) := by
    rcases hnk' with ⟨r, hr⟩
    have hr_val : ((k - n : ℕ+) : ℕ) = r.1 + r.1 := congr_arg PNat.val hr
    have hpos_r : 0 < r.1 := r.2
    have hlt : n < k := by
      by_contra hle
      have hsub : ((k - n : ℕ+) : ℕ) = 1 := by
        rw [PNat.sub_coe, if_neg hle]
      omega
    have hsub : ((k - n : ℕ+) : ℕ) = k.1 - n.1 := by
      rw [PNat.sub_coe, if_pos hlt]
      rfl
    exact ⟨r.1, by omega⟩
  have hNM_int : (2 : ℤ) ^ (2 * n.1) * (N n k : ℤ) =
      (2 : ℤ) ^ (2 * n.1) * ((2 : ℤ) ^ (k.1 - n.1) * (M n k : ℤ)) := by
    have h1 := char_sum_N n k
    have h2 := char_sum_M n k
    have h3 := pairing_cancellation n k
    rw [h1, h3, ← h2]
    have hle : n.1 ≤ k.1 := hnk
    have hexp : k.1 + n.1 = 2 * n.1 + (k.1 - n.1) := by omega
    calc (2 : ℤ) ^ k.1 * ((2 : ℤ) ^ n.1 * (M n k : ℤ))
        = (2 : ℤ) ^ (k.1 + n.1) * (M n k : ℤ) := by rw [pow_add]; ring
      _ = (2 : ℤ) ^ (2 * n.1 + (k.1 - n.1)) * (M n k : ℤ) := by rw [hexp]
      _ = (2 : ℤ) ^ (2 * n.1) * ((2 : ℤ) ^ (k.1 - n.1) * (M n k : ℤ)) := by rw [pow_add]; ring
  have hNM : N n k = 2 ^ (k.1 - n.1) * M n k := by
    have hcancel : (N n k : ℤ) = (2 : ℤ) ^ (k.1 - n.1) * (M n k : ℤ) :=
      mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (2 * n.1) ≠ 0) hNM_int
    exact_mod_cast hcancel
  have hM : 0 < M n k := M_pos n k hnk heven
  dsimp only
  rw [hNM]
  push_cast
  have hM_ne : (M n k : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_right₀ _ hM_ne]
