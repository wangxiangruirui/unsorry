import Mathlib

def clean (S : Set ℕ+) (n : ℕ) : Prop :=
  ∃! (S' : Finset ℕ+),
    ((S' : Set _) ⊆ S) ∧ (Odd S'.card) ∧ (∑ s ∈ S', (s : ℕ) = n)

private def pnatUpTo (n : ℕ) : Finset ℕ+ :=
  (Finset.range n).image fun i => ⟨i + 1, Nat.succ_pos i⟩

private lemma mem_pnatUpTo {n : ℕ} {x : ℕ+} : x ∈ pnatUpTo n ↔ (x : ℕ) ≤ n := by
  simp only [pnatUpTo, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    change i + 1 ≤ n
    omega
  · intro hx
    refine ⟨(x : ℕ) - 1, ?_, ?_⟩
    · have hpos : 0 < (x : ℕ) := x.pos
      omega
    · apply Subtype.ext
      change (x : ℕ) - 1 + 1 = (x : ℕ)
      have hpos : 0 < (x : ℕ) := x.pos
      omega

private lemma subset_pnatUpTo_of_sum_eq {A : Finset ℕ+} {n : ℕ}
    (hsum : ∑ s ∈ A, (s : ℕ) = n) : A ⊆ pnatUpTo n := by
  intro x hx
  rw [mem_pnatUpTo, ← hsum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx

private noncomputable def oddReps (U : Set ℕ+) (n : ℕ) : Finset (Finset ℕ+) :=
  letI := Classical.propDecidable
  (pnatUpTo n).powerset.filter fun A => (A : Set ℕ+) ⊆ U ∧ Odd A.card ∧ ∑ s ∈ A, (s : ℕ) = n

private noncomputable def evenReps (U : Set ℕ+) (n : ℕ) : Finset (Finset ℕ+) :=
  letI := Classical.propDecidable
  (pnatUpTo n).powerset.filter fun A => (A : Set ℕ+) ⊆ U ∧ Even A.card ∧ ∑ s ∈ A, (s : ℕ) = n

private lemma mem_oddReps {U : Set ℕ+} {n : ℕ} {A : Finset ℕ+} :
    A ∈ oddReps U n ↔ (A : Set ℕ+) ⊆ U ∧ Odd A.card ∧ ∑ s ∈ A, (s : ℕ) = n := by
  classical
  simp only [oddReps, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨subset_pnatUpTo_of_sum_eq h.2.2, h⟩⟩

private lemma mem_evenReps {U : Set ℕ+} {n : ℕ} {A : Finset ℕ+} :
    A ∈ evenReps U n ↔ (A : Set ℕ+) ⊆ U ∧ Even A.card ∧ ∑ s ∈ A, (s : ℕ) = n := by
  classical
  simp only [evenReps, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨subset_pnatUpTo_of_sum_eq h.2.2, h⟩⟩

private lemma oddReps_card_eq_one_of_clean {S : Set ℕ+} {n : ℕ} (h : clean S n) :
    (oddReps S n).card = 1 := by
  rcases h with ⟨A, hA, huniq⟩
  have heq : oddReps S n = {A} := by
    ext B
    rw [mem_oddReps, Finset.mem_singleton]
    exact ⟨fun hB => huniq B hB, fun hB => hB ▸ hA⟩
  rw [heq, Finset.card_singleton]

private lemma oddReps_mono {U V : Set ℕ+} (hUV : U ⊆ V) (n : ℕ) :
    oddReps U n ⊆ oddReps V n := by
  intro A hA
  rw [mem_oddReps] at hA ⊢
  exact ⟨hA.1.trans hUV, hA.2⟩

private lemma evenReps_mono {U V : Set ℕ+} (hUV : U ⊆ V) (n : ℕ) :
    evenReps U n ⊆ evenReps V n := by
  intro A hA
  rw [mem_evenReps] at hA ⊢
  exact ⟨hA.1.trans hUV, hA.2⟩

private lemma oddReps_zero (U : Set ℕ+) : (oddReps U 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro A hA
  rcases mem_oddReps.mp hA with ⟨_, hodd, hsum⟩
  have hA0 : A = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hle : (x : ℕ) ≤ 0 := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
    have hpos : 0 < (x : ℕ) := x.pos
    omega
  rw [hA0, Finset.card_empty] at hodd
  rcases hodd with ⟨k, hk⟩
  omega

private lemma evenReps_zero (U : Set ℕ+) : (evenReps U 0).card = 1 := by
  have heq : evenReps U 0 = {∅} := by
    ext A
    rw [mem_evenReps, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, hsum⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hle : (x : ℕ) ≤ 0 := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
      have hpos : 0 < (x : ℕ) := x.pos
      omega
    · rintro rfl
      exact ⟨by simp, by simp, by simp⟩
  rw [heq, Finset.card_singleton]

private lemma oddReps_split {U : Set ℕ+} {a : ℕ+} (ha : a ∈ U) (m : ℕ) :
    (oddReps U (m + (a : ℕ))).card =
      (oddReps (U \ {a}) (m + (a : ℕ))).card + (evenReps (U \ {a}) m).card := by
  classical
  let P1 := (oddReps U (m + (a : ℕ))).filter fun A => a ∉ A
  let P2 := (oddReps U (m + (a : ℕ))).filter fun A => a ∈ A
  have hpart : (oddReps U (m + (a : ℕ))).card = P1.card + P2.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext A
      simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro A h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hP1 : P1 = oddReps (U \ {a}) (m + (a : ℕ)) := by
    ext A
    simp only [P1, Finset.mem_filter, mem_oddReps]
    constructor
    · rintro ⟨⟨hsub, hodd, hsum⟩, hna⟩
      refine ⟨fun x hx => ⟨hsub hx, fun hxa => hna (hxa ▸ hx)⟩, hodd, hsum⟩
    · rintro ⟨hsub, hodd, hsum⟩
      exact ⟨⟨fun x hx => (hsub hx).1, hodd, hsum⟩, fun haA => (hsub haA).2 rfl⟩
  have hP2 : P2.card = (evenReps (U \ {a}) m).card := by
    refine Finset.card_bij (fun A _ => A.erase a) ?_ ?_ ?_
    · intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAodd, haA⟩
      rcases mem_oddReps.mp hAodd with ⟨hsub, hodd, hsum⟩
      rw [mem_evenReps]
      refine ⟨fun x hx => ⟨hsub (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem haA]
        rcases hodd with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      · dsimp only
        have hadd : (a : ℕ) + ∑ s ∈ A.erase a, (s : ℕ) = ∑ s ∈ A, (s : ℕ) :=
          Finset.add_sum_erase A (fun s : ℕ+ => (s : ℕ)) haA
        omega
    · intro A₁ hA₁ A₂ hA₂ heq
      dsimp only at heq
      have ha₁ : a ∈ A₁ := (Finset.mem_filter.mp hA₁).2
      have ha₂ : a ∈ A₂ := (Finset.mem_filter.mp hA₂).2
      rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
    · intro B hB
      rcases mem_evenReps.mp hB with ⟨hsub, heven, hsum⟩
      have hna : a ∉ B := fun haB => (hsub haB).2 rfl
      refine ⟨insert a B, ?_, Finset.erase_insert hna⟩
      refine Finset.mem_filter.mpr ⟨mem_oddReps.mpr ⟨?_, ?_, ?_⟩, Finset.mem_insert_self a B⟩
      · intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxB
        · exact ha
        · exact (hsub hxB).1
      · rw [Finset.card_insert_of_notMem hna]
        rcases heven with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      · rw [Finset.sum_insert hna, hsum, add_comm]
  rw [hpart, hP1, hP2]

private lemma evenReps_split {U : Set ℕ+} {a : ℕ+} (ha : a ∈ U) (m : ℕ) :
    (evenReps U (m + (a : ℕ))).card =
      (evenReps (U \ {a}) (m + (a : ℕ))).card + (oddReps (U \ {a}) m).card := by
  classical
  let P1 := (evenReps U (m + (a : ℕ))).filter fun A => a ∉ A
  let P2 := (evenReps U (m + (a : ℕ))).filter fun A => a ∈ A
  have hpart : (evenReps U (m + (a : ℕ))).card = P1.card + P2.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext A
      simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro A h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hP1 : P1 = evenReps (U \ {a}) (m + (a : ℕ)) := by
    ext A
    simp only [P1, Finset.mem_filter, mem_evenReps]
    constructor
    · rintro ⟨⟨hsub, heven, hsum⟩, hna⟩
      refine ⟨fun x hx => ⟨hsub hx, fun hxa => hna (hxa ▸ hx)⟩, heven, hsum⟩
    · rintro ⟨hsub, heven, hsum⟩
      exact ⟨⟨fun x hx => (hsub hx).1, heven, hsum⟩, fun haA => (hsub haA).2 rfl⟩
  have hP2 : P2.card = (oddReps (U \ {a}) m).card := by
    refine Finset.card_bij (fun A _ => A.erase a) ?_ ?_ ?_
    · intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAeven, haA⟩
      rcases mem_evenReps.mp hAeven with ⟨hsub, heven, hsum⟩
      rw [mem_oddReps]
      refine ⟨fun x hx => ⟨hsub (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem haA]
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨a, haA⟩
        rcases heven with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      · dsimp only
        have hadd : (a : ℕ) + ∑ s ∈ A.erase a, (s : ℕ) = ∑ s ∈ A, (s : ℕ) :=
          Finset.add_sum_erase A (fun s : ℕ+ => (s : ℕ)) haA
        omega
    · intro A₁ hA₁ A₂ hA₂ heq
      dsimp only at heq
      have ha₁ : a ∈ A₁ := (Finset.mem_filter.mp hA₁).2
      have ha₂ : a ∈ A₂ := (Finset.mem_filter.mp hA₂).2
      rw [← Finset.insert_erase ha₁, ← Finset.insert_erase ha₂, heq]
    · intro B hB
      rcases mem_oddReps.mp hB with ⟨hsub, hodd, hsum⟩
      have hna : a ∉ B := fun haB => (hsub haB).2 rfl
      refine ⟨insert a B, ?_, Finset.erase_insert hna⟩
      refine Finset.mem_filter.mpr ⟨mem_evenReps.mpr ⟨?_, ?_, ?_⟩, Finset.mem_insert_self a B⟩
      · intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxB
        · exact ha
        · exact (hsub hxB).1
      · rw [Finset.card_insert_of_notMem hna]
        rcases hodd with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩
      · rw [Finset.sum_insert hna, hsum, add_comm]
  rw [hpart, hP1, hP2]

private lemma prod_one_sub_pow (F : Finset ℕ+) (x : ℝ) :
    ∏ s ∈ F, (1 - x ^ (s : ℕ)) =
      ∑ A ∈ F.powerset, (-1 : ℝ) ^ A.card * x ^ (∑ s ∈ A, (s : ℕ)) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun A hA => ?_
        have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
        rw [Finset.card_insert_of_notMem haA, Finset.sum_insert haA, pow_succ, pow_add]
        ring
      · intro A hA B hB heq
        have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
        have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
        rw [← Finset.erase_insert haA, ← Finset.erase_insert haB, heq]
    · rw [Finset.disjoint_left]
      intro A h1 h2
      rcases Finset.mem_image.mp h2 with ⟨B, _, rfl⟩
      exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a B))

private lemma prod_one_sub_pow_eq_sum_diff (F : Finset ℕ+) (x : ℝ) :
    ∏ s ∈ F, (1 - x ^ (s : ℕ)) =
      ∑ n ∈ Finset.range ((∑ s ∈ F, (s : ℕ)) + 1),
        (((evenReps (F : Set ℕ+) n).card : ℝ) - ((oddReps (F : Set ℕ+) n).card : ℝ)) * x ^ n := by
  rw [prod_one_sub_pow]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range ((∑ s ∈ F, (s : ℕ)) + 1))
    (g := fun A : Finset ℕ+ => ∑ s ∈ A, (s : ℕ))]
  · refine Finset.sum_congr rfl fun n _ => ?_
    let fib : Finset (Finset ℕ+) := F.powerset.filter fun A : Finset ℕ+ => ∑ s ∈ A, (s : ℕ) = n
    have hpart : fib = evenReps (F : Set ℕ+) n ∪ oddReps (F : Set ℕ+) n := by
      ext A
      simp only [fib, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset,
        mem_evenReps, mem_oddReps]
      constructor
      · rintro ⟨hAF, hsum⟩
        rcases Nat.even_or_odd A.card with he | ho
        · exact Or.inl ⟨Finset.coe_subset.mpr hAF, he, hsum⟩
        · exact Or.inr ⟨Finset.coe_subset.mpr hAF, ho, hsum⟩
      · rintro (⟨hsub, _, hsum⟩ | ⟨hsub, _, hsum⟩)
        · exact ⟨Finset.coe_subset.mp hsub, hsum⟩
        · exact ⟨Finset.coe_subset.mp hsub, hsum⟩
    have hdisj : Disjoint (evenReps (F : Set ℕ+) n) (oddReps (F : Set ℕ+) n) := by
      rw [Finset.disjoint_left]
      intro A he ho
      have h1 := (mem_evenReps.mp he).2.1
      have h2 := (mem_oddReps.mp ho).2.1
      rcases h1 with ⟨k, hk⟩
      rcases h2 with ⟨j, hj⟩
      omega
    change ∑ A ∈ fib, (-1 : ℝ) ^ A.card * x ^ (∑ s ∈ A, (s : ℕ)) = _
    rw [hpart, Finset.sum_union hdisj]
    have hE : ∑ A ∈ evenReps (F : Set ℕ+) n, (-1 : ℝ) ^ A.card * x ^ (∑ s ∈ A, (s : ℕ)) =
        ((evenReps (F : Set ℕ+) n).card : ℝ) * x ^ n := by
      have hterm : ∀ A ∈ evenReps (F : Set ℕ+) n,
          (-1 : ℝ) ^ A.card * x ^ (∑ s ∈ A, (s : ℕ)) = x ^ n := by
        intro A hA
        rcases mem_evenReps.mp hA with ⟨_, heven, hsum⟩
        rw [hsum, Even.neg_one_pow heven, one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hO : ∑ A ∈ oddReps (F : Set ℕ+) n, (-1 : ℝ) ^ A.card * x ^ (∑ s ∈ A, (s : ℕ)) =
        -((oddReps (F : Set ℕ+) n).card : ℝ) * x ^ n := by
      have hterm : ∀ A ∈ oddReps (F : Set ℕ+) n,
          (-1 : ℝ) ^ A.card * x ^ (∑ s ∈ A, (s : ℕ)) = -(x ^ n) := by
        intro A hA
        rcases mem_oddReps.mp hA with ⟨_, hodd, hsum⟩
        rw [hsum, Odd.neg_one_pow hodd, neg_one_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hE, hO]
    ring
  · intro A hA
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hA))

private lemma one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - x ^ k ≤ (k : ℝ) * (1 - x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    have hpow : x ^ k ≤ 1 := pow_le_one₀ hx0 hx1
    rw [pow_succ]
    nlinarith

private lemma sum_Ico_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (a b : ℕ) :
    ∑ n ∈ Finset.Ico a b, x ^ n ≤ x ^ a / (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  rw [le_div_iff₀ h1x]
  by_cases hab : a ≤ b
  · have hmul_eq : ∀ d, a ≤ d → (∑ n ∈ Finset.Ico a d, x ^ n) * (1 - x) = x ^ a - x ^ d := by
      intro d hd
      induction d with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; simp
      | succ d ihd =>
        by_cases had : a ≤ d
        · have hIco' : Finset.Ico a (d + 1) = insert d (Finset.Ico a d) := by
            ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot' : d ∉ Finset.Ico a d := by simp
          rw [hIco', Finset.sum_insert hnot', add_mul, ihd had, pow_succ]
          ring
        · have ha_eq : a = d + 1 := by omega
          subst ha_eq; simp
    rw [hmul_eq b hab]
    have hpow_nonneg : 0 ≤ x ^ b := pow_nonneg hx0 _
    linarith
  · have hEmpty : Finset.Ico a b = ∅ := by
      ext n; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    rw [hEmpty, Finset.sum_empty, zero_mul]
    exact pow_nonneg hx0 a

private lemma exists_pow_lt_real {x ε : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hε : 0 < ε) :
    ∃ n : ℕ, x ^ n < ε := by
  let t : ℝ := (1 - x) / x
  have ht : 0 < t := div_pos (by linarith) hx0
  have h1t : 1 + t = 1 / x := by
    dsimp only [t]
    field_simp
    ring
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * t ≤ (1 + t) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [pow_succ]
      have hnt : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg n) (le_of_lt ht)
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (ε * t))
  refine ⟨n, ?_⟩
  have hnt_gt : 1 / ε < (n : ℝ) * t := by
    have h1 : 1 / (ε * t) * t < (n : ℝ) * t := mul_lt_mul_of_pos_right hn ht
    have h2 : 1 / (ε * t) * t = 1 / ε := by field_simp
    linarith
  have hpos_den : 0 < (1 + t) ^ n := pow_pos (by linarith) n
  have hinv_gt : 1 / ε < (1 + t) ^ n := by linarith [hbern n]
  have hpow_eq : x ^ n = 1 / (1 + t) ^ n := by
    rw [h1t, one_div_pow, one_div_one_div]
  rw [hpow_eq, div_lt_iff₀ hpos_den]
  have h3 := (div_lt_iff₀ hε).mp hinv_gt
  linarith

private lemma sum_pow_coeff_zero_of_bound :
    ∀ (d : ℕ) (c : ℕ → ℝ) (K : ℝ),
      (∀ y : ℝ, 0 < y → y < 1 → |∑ i ∈ Finset.range (d + 1), c i * y ^ i| ≤ K * y ^ (d + 1)) →
      ∀ i ≤ d, c i = 0
  | d, c, K, hbound => by
    have hc0 : c 0 = 0 := by
      by_contra hne
      have habs : 0 < |c 0| := abs_pos.mpr hne
      let B : ℝ := ∑ i ∈ Finset.range d, |c (i + 1)|
      have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hden : 0 < 2 * (|K| + B + 1) := by positivity
      let y : ℝ := min (1 / 2) (|c 0| / (2 * (|K| + B + 1)))
      have hy0 : 0 < y := lt_min (by norm_num) (div_pos habs hden)
      have hy1 : y < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hsplit : ∑ i ∈ Finset.range (d + 1), c i * y ^ i =
          c 0 + y * ∑ i ∈ Finset.range d, c (i + 1) * y ^ i := by
        rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ']
        ring
      have htail : |∑ i ∈ Finset.range d, c (i + 1) * y ^ i| ≤ B := by
        calc |∑ i ∈ Finset.range d, c (i + 1) * y ^ i|
            ≤ ∑ i ∈ Finset.range d, |c (i + 1) * y ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range d, |c (i + 1)| := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_of_pos (pow_pos hy0 i)]
              have hpow1 : y ^ i ≤ 1 := pow_le_one₀ (le_of_lt hy0) (le_of_lt hy1)
              nlinarith [abs_nonneg (c (i + 1))]
      have hpow_le : y ^ (d + 1) ≤ y := by
        rw [pow_succ']
        have h1 : y ^ d ≤ 1 := pow_le_one₀ (le_of_lt hy0) (le_of_lt hy1)
        nlinarith
      have hmain := hbound y hy0 hy1
      rw [hsplit] at hmain
      have htri : |c 0| ≤ |c 0 + y * ∑ i ∈ Finset.range d, c (i + 1) * y ^ i| +
          |y * ∑ i ∈ Finset.range d, c (i + 1) * y ^ i| := by
        have h := abs_add_le (c 0 + y * ∑ i ∈ Finset.range d, c (i + 1) * y ^ i)
          (-(y * ∑ i ∈ Finset.range d, c (i + 1) * y ^ i))
        simpa [abs_neg] using h
      have hKy : K * y ^ (d + 1) ≤ |K| * y := by
        have h1 : K * y ^ (d + 1) ≤ |K| * y ^ (d + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg (le_of_lt hy0) _)
        have h2 : |K| * y ^ (d + 1) ≤ |K| * y :=
          mul_le_mul_of_nonneg_left hpow_le (abs_nonneg K)
        linarith
      have htail_y : |y * ∑ i ∈ Finset.range d, c (i + 1) * y ^ i| ≤ B * y := by
        rw [abs_mul, abs_of_pos hy0]
        nlinarith
      have hy_small : (|K| + B) * y < |c 0| := by
        have hyle : y ≤ |c 0| / (2 * (|K| + B + 1)) := min_le_right _ _
        have h1 : (|K| + B) * y ≤ (|K| + B) * (|c 0| / (2 * (|K| + B + 1))) :=
          mul_le_mul_of_nonneg_left hyle (by positivity)
        have h2 : (|K| + B) * (|c 0| / (2 * (|K| + B + 1))) < |c 0| := by
          rw [mul_div_assoc', div_lt_iff₀ hden]
          nlinarith [abs_nonneg K]
        linarith
      linarith
    match d with
    | 0 =>
      intro i hi
      have : i = 0 := by omega
      subst this; exact hc0
    | d' + 1 =>
      have hbound' : ∀ y : ℝ, 0 < y → y < 1 →
          |∑ i ∈ Finset.range (d' + 1), c (i + 1) * y ^ i| ≤ K * y ^ (d' + 1) := by
        intro y hy0 hy1
        have h := hbound y hy0 hy1
        have hsplit : ∑ i ∈ Finset.range (d' + 1 + 1), c i * y ^ i =
            y * ∑ i ∈ Finset.range (d' + 1), c (i + 1) * y ^ i := by
          rw [Finset.sum_range_succ', hc0, zero_mul, add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ']
          ring
        rw [hsplit, abs_mul, abs_of_pos hy0, pow_succ'] at h
        have h' : y * |∑ i ∈ Finset.range (d' + 1), c (i + 1) * y ^ i| ≤ y * (K * y ^ (d' + 1)) := by
          linarith
        exact le_of_mul_le_mul_left h' hy0
      have ih := sum_pow_coeff_zero_of_bound d' (fun i => c (i + 1)) K hbound'
      intro i hi
      cases i with
      | zero => exact hc0
      | succ j => exact ih j (by omega)

theorem imosl_2015_c6 (S : Set ℕ+) (hS : S.Nonempty): ∀ (N : ℕ), ∃ (m : ℕ), N < m ∧ ¬ clean S m := by
  intro N
  by_contra h_all
  push_neg at h_all
  have hinf : S.Infinite := by
    intro hfin
    let F : Finset ℕ+ := hfin.toFinset
    let m := max N (∑ s ∈ F, (s : ℕ)) + 1
    rcases h_all m (by omega) with ⟨S', ⟨hsub, _, hsum⟩, _⟩
    have hSF : S' ⊆ F := fun x hx => hfin.mem_toFinset.mpr (hsub hx)
    have hle : ∑ s ∈ S', (s : ℕ) ≤ ∑ s ∈ F, (s : ℕ) := Finset.sum_le_sum_of_subset hSF
    omega
  have hex_gt : ∀ K : ℕ, ∃ a ∈ S, K < (a : ℕ) := by
    intro K
    by_contra hle
    push_neg at hle
    apply hinf
    refine (pnatUpTo K).finite_toSet.subset ?_
    intro x hx
    exact Finset.mem_coe.mpr (mem_pnatUpTo.mpr (hle x hx))
  have hex_finset : ∀ k : ℕ, ∃ A : Finset ℕ+, (A : Set ℕ+) ⊆ S ∧ A.card = k := by
    intro k
    induction k with
    | zero => exact ⟨∅, by simp, rfl⟩
    | succ k ih =>
      obtain ⟨A, hAS, hAcard⟩ := ih
      obtain ⟨a, haS, hagt⟩ := hex_gt (∑ s ∈ A, (s : ℕ))
      have ha_not : a ∉ A := by
        intro haA
        have hle : (a : ℕ) ≤ ∑ s ∈ A, (s : ℕ) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) haA
        omega
      refine ⟨insert a A, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxA
        · exact haS
        · exact hAS hxA
      · rw [Finset.card_insert_of_notMem ha_not, hAcard]
  have hodd_one : ∀ n, N < n → (oddReps S n).card = 1 :=
    fun n hn => oddReps_card_eq_one_of_clean (h_all n hn)
  have heven_le : ∀ n : ℕ, (evenReps S n).card ≤ 1 := by
    intro n
    obtain ⟨a, haS, hagt⟩ := hex_gt (max N n)
    have hle : (evenReps S n).card ≤ (oddReps S (n + (a : ℕ))).card := by
      refine Finset.card_le_card_of_injOn (fun B => insert a B) ?_ ?_
      · intro B hB
        rcases mem_evenReps.mp (Finset.mem_coe.mp hB) with ⟨hsub, heven, hsum⟩
        have hna : a ∉ B := by
          intro haB
          have h1 : (a : ℕ) ≤ ∑ s ∈ B, (s : ℕ) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) haB
          omega
        refine Finset.mem_coe.mpr (mem_oddReps.mpr ⟨?_, ?_, ?_⟩)
        · intro x hx
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxB
          · exact haS
          · exact hsub hxB
        · rw [Finset.card_insert_of_notMem hna]
          rcases heven with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        · rw [Finset.sum_insert hna, hsum, add_comm]
      · intro B₁ hB₁ B₂ hB₂ heq
        dsimp only at heq
        have hna₁ : a ∉ B₁ := by
          intro haB
          have h1 : (a : ℕ) ≤ ∑ s ∈ B₁, (s : ℕ) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) haB
          have hs := (mem_evenReps.mp (Finset.mem_coe.mp hB₁)).2.2
          omega
        have hna₂ : a ∉ B₂ := by
          intro haB
          have h1 : (a : ℕ) ≤ ∑ s ∈ B₂, (s : ℕ) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) haB
          have hs := (mem_evenReps.mp (Finset.mem_coe.mp hB₂)).2.2
          omega
        rw [← Finset.erase_insert hna₁, ← Finset.erase_insert hna₂, heq]
    have h1 := hodd_one (n + (a : ℕ)) (by omega)
    omega
  obtain ⟨a₀, ha₀S⟩ := hS
  let T : Set ℕ+ := S \ {a₀}
  let d : ℕ := (a₀ : ℕ)
  have hd_pos : 0 < d := a₀.pos
  have hstep : ∀ m, N < m →
      (oddReps T m).card ≤ (oddReps T (m + 2 * d)).card ∧
      ((evenReps S (m + d)).card = 0 →
        (oddReps T m).card = 0 ∧ (oddReps T (m + 2 * d)).card = 1) := by
    intro m hm
    have ho : (oddReps T (m + 2 * d)).card + (evenReps T (m + d)).card = 1 := by
      have h1 := oddReps_split ha₀S (m + d)
      have h2 := hodd_one (m + d + d) (by omega)
      have heq : m + d + d = m + 2 * d := by omega
      change (oddReps S (m + d + d)).card =
        (oddReps T (m + d + d)).card + (evenReps T (m + d)).card at h1
      rw [h2, heq] at h1
      omega
    have he : (evenReps T (m + d)).card + (oddReps T m).card = (evenReps S (m + d)).card := by
      have h1 := evenReps_split ha₀S m
      exact h1.symm
    have hle1 := heven_le (m + d)
    omega
  have hM_ex : ∃ M : ℕ, N ≤ M ∧ ∀ n, M < n → (oddReps S n).card = 1 ∧ (evenReps S n).card = 1 := by
    classical
    let seq : Fin (2 * d) → ℕ → ℕ :=
      fun r k => (oddReps T (N + 1 + r.val + k * (2 * d))).card
    have hseq_mono : ∀ r k₁ k₂, k₁ ≤ k₂ → seq r k₁ ≤ seq r k₂ := by
      intro r k₁ k₂ hle
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hle
      clear hle
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 := (hstep (N + 1 + r.val + (k₁ + t) * (2 * d)) (by omega)).1
        have heq : N + 1 + r.val + (k₁ + t) * (2 * d) + 2 * d =
            N + 1 + r.val + (k₁ + (t + 1)) * (2 * d) := by ring
        rw [heq] at h1
        exact le_trans ih h1
    let K : Fin (2 * d) → ℕ := fun r =>
      if h : ∃ k, seq r k = 1 then Nat.find h else 0
    let Kmax : ℕ := (Finset.univ : Finset (Fin (2 * d))).sup K
    let M : ℕ := N + 1 + (Kmax + 1) * (2 * d) + d
    refine ⟨M, by omega, ?_⟩
    intro n hn
    refine ⟨hodd_one n (by omega), ?_⟩
    have hle1 := heven_le n
    by_contra hne1
    have hzero : (evenReps S n).card = 0 := by omega
    let m : ℕ := n - d
    have hm_gt : N < m := by omega
    have hmd : m + d = n := by omega
    rw [← hmd] at hzero
    obtain ⟨h0, h1⟩ := (hstep m hm_gt).2 hzero
    let q : ℕ := (m - (N + 1)) / (2 * d)
    let r : Fin (2 * d) := ⟨(m - (N + 1)) % (2 * d), Nat.mod_lt _ (by omega)⟩
    have hm_eq : m = N + 1 + r.val + q * (2 * d) := by
      have hdm := Nat.div_add_mod (m - (N + 1)) (2 * d)
      rw [mul_comm] at hdm
      dsimp only [q, r]
      omega
    have hm2_eq : m + 2 * d = N + 1 + r.val + (q + 1) * (2 * d) := by
      rw [hm_eq]; ring
    have hseq0 : seq r q = 0 := by
      dsimp only [seq]; rw [← hm_eq]; exact h0
    have hseq1 : seq r (q + 1) = 1 := by
      dsimp only [seq]; rw [← hm2_eq]; exact h1
    have hex1 : ∃ k, seq r k = 1 := ⟨q + 1, hseq1⟩
    have hKr_le : K r ≤ q := by
      have hK_le : K r ≤ Kmax := Finset.le_sup (Finset.mem_univ r)
      have hq_ge : Kmax + 1 ≤ q := by
        dsimp only [q, m, M] at *
        have hmul : (Kmax + 1) * (2 * d) ≤ n - d - (N + 1) := by omega
        exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * d)).mpr hmul
      omega
    have hfind : seq r (K r) = 1 := by
      simp only [K, dif_pos hex1]
      exact Nat.find_spec hex1
    have hge1 : 1 ≤ seq r q := hfind ▸ hseq_mono r (K r) q hKr_le
    omega
  obtain ⟨M, _, hM⟩ := hM_ex
  let D : ℕ → ℝ := fun n => ((evenReps S n).card : ℝ) - ((oddReps S n).card : ℝ)
  let B : ℝ → ℝ := fun x => ∑ n ∈ Finset.range (M + 1), D n * x ^ n
  obtain ⟨A, hAS, hAcard⟩ := hex_finset (M + 2)
  let R₀ : ℕ := max M (∑ a ∈ A, (a : ℕ))
  let Cconst : ℝ := ((M + 1 : ℕ) : ℝ) * ((2 ^ M + 1 : ℕ) : ℝ) + 1
  let L : ℝ := (∏ b ∈ A, ((b : ℕ) : ℝ)) * Cconst
  have hB_bound : ∀ x : ℝ, 0 < x → x < 1 → |B x| ≤ (L + 1) * (1 - x) ^ (M + 1) := by
    classical
    intro x hx0 hx1
    have h1x : 0 < 1 - x := by linarith
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_real hx0 hx1 (pow_pos h1x (M + 2))
    let R : ℕ := max R₀ n₀
    let S_R : Finset ℕ+ := (pnatUpTo R).filter fun s => s ∈ S
    let U_R : Finset ℕ+ := S_R \ A
    have hSR_sub : (S_R : Set ℕ+) ⊆ S := by
      intro s hs
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
    have hUR_sub : (U_R : Set ℕ+) ⊆ S := by
      intro s hs
      exact hSR_sub (Finset.mem_sdiff.mp (Finset.mem_coe.mp hs)).1
    have hA_sub_SR : A ⊆ S_R := by
      intro a ha
      refine Finset.mem_filter.mpr ⟨mem_pnatUpTo.mpr ?_, hAS ha⟩
      have hle : (a : ℕ) ≤ ∑ s ∈ A, (s : ℕ) :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha
      omega
    have hSR_eq : S_R = A ∪ U_R := by
      ext s
      simp only [U_R, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun hs => by by_cases h : s ∈ A <;> simp [h, hs],
        by rintro (h | ⟨h, _⟩); exact hA_sub_SR h; exact h⟩
    have hdisj_AU : Disjoint A U_R := Finset.disjoint_sdiff
    have hfac : ∏ s ∈ S_R, (1 - x ^ (s : ℕ)) =
        (∏ b ∈ A, (1 - x ^ (b : ℕ))) * (∏ u ∈ U_R, (1 - x ^ (u : ℕ))) := by
      rw [hSR_eq, Finset.prod_union hdisj_AU]
    have hA_prod_bound : |∏ b ∈ A, (1 - x ^ (b : ℕ))| ≤
        (∏ b ∈ A, ((b : ℕ) : ℝ)) * (1 - x) ^ (M + 2) := by
      have hnn : ∀ b ∈ A, 0 ≤ 1 - x ^ (b : ℕ) := fun b _ =>
        sub_nonneg.mpr (pow_le_one₀ (le_of_lt hx0) (le_of_lt hx1))
      rw [abs_of_nonneg (Finset.prod_nonneg hnn)]
      calc ∏ b ∈ A, (1 - x ^ (b : ℕ))
          ≤ ∏ b ∈ A, ((b : ℕ) : ℝ) * (1 - x) :=
            Finset.prod_le_prod hnn fun b _ => one_sub_pow_le_mul (le_of_lt hx0) (le_of_lt hx1) b
        _ = (∏ b ∈ A, ((b : ℕ) : ℝ)) * (1 - x) ^ A.card := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (∏ b ∈ A, ((b : ℕ) : ℝ)) * (1 - x) ^ (M + 2) := by rw [hAcard]
    have hQ_bound : |∏ u ∈ U_R, (1 - x ^ (u : ℕ))| ≤ Cconst / (1 - x) := by
      rw [prod_one_sub_pow_eq_sum_diff]
      let sumU := ∑ u ∈ U_R, (u : ℕ)
      have hcoeff_small : ∀ n ≤ M,
          |(((evenReps (U_R : Set ℕ+) n).card : ℝ) - ((oddReps (U_R : Set ℕ+) n).card : ℝ))| ≤
            ((2 ^ M + 1 : ℕ) : ℝ) := by
        intro n hn
        have he1 : (evenReps (U_R : Set ℕ+) n).card ≤ 1 :=
          le_trans (Finset.card_le_card (evenReps_mono hUR_sub n)) (heven_le n)
        have ho_le : (oddReps (U_R : Set ℕ+) n).card ≤ 2 ^ M := by
          have hsub : oddReps (U_R : Set ℕ+) n ⊆ (pnatUpTo M).powerset := by
            intro F' hF'
            rw [Finset.mem_powerset]
            intro s hs
            rw [mem_pnatUpTo]
            have hle : (s : ℕ) ≤ ∑ z ∈ F', (z : ℕ) :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs
            have hsum := (mem_oddReps.mp hF').2.2
            omega
          calc (oddReps (U_R : Set ℕ+) n).card
              ≤ (pnatUpTo M).powerset.card := Finset.card_le_card hsub
            _ = 2 ^ (pnatUpTo M).card := Finset.card_powerset _
            _ ≤ 2 ^ M := by
                refine Nat.pow_le_pow_right (by norm_num) ?_
                calc (pnatUpTo M).card ≤ (Finset.range M).card := Finset.card_image_le
                  _ = M := Finset.card_range M
        have h1 : (((evenReps (U_R : Set ℕ+) n).card : ℝ)) ≤ 1 := by exact_mod_cast he1
        have h2 : (((oddReps (U_R : Set ℕ+) n).card : ℝ)) ≤ (2 : ℝ) ^ M := by exact_mod_cast ho_le
        have h3 : (0 : ℝ) ≤ (evenReps (U_R : Set ℕ+) n).card := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ (oddReps (U_R : Set ℕ+) n).card := Nat.cast_nonneg _
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ M := by positivity
        rw [abs_le]
        push_cast
        constructor <;> linarith
      have hcoeff_big : ∀ n, M < n →
          |(((evenReps (U_R : Set ℕ+) n).card : ℝ) - ((oddReps (U_R : Set ℕ+) n).card : ℝ))| ≤ 1 := by
        intro n hn
        have he1 : (evenReps (U_R : Set ℕ+) n).card ≤ 1 :=
          le_trans (Finset.card_le_card (evenReps_mono hUR_sub n)) (hM n hn).2.le
        have ho1 : (oddReps (U_R : Set ℕ+) n).card ≤ 1 :=
          le_trans (Finset.card_le_card (oddReps_mono hUR_sub n)) (hM n hn).1.le
        have h1 : (((evenReps (U_R : Set ℕ+) n).card : ℝ)) ≤ 1 := by exact_mod_cast he1
        have h2 : (((oddReps (U_R : Set ℕ+) n).card : ℝ)) ≤ 1 := by exact_mod_cast ho1
        have h3 : (0 : ℝ) ≤ (evenReps (U_R : Set ℕ+) n).card := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ (oddReps (U_R : Set ℕ+) n).card := Nat.cast_nonneg _
        rw [abs_le]
        constructor <;> linarith
      calc |∑ n ∈ Finset.range (sumU + 1),
              (((evenReps (U_R : Set ℕ+) n).card : ℝ) - ((oddReps (U_R : Set ℕ+) n).card : ℝ)) * x ^ n|
          ≤ ∑ n ∈ Finset.range (sumU + 1),
              |(((evenReps (U_R : Set ℕ+) n).card : ℝ) - ((oddReps (U_R : Set ℕ+) n).card : ℝ)) * x ^ n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range (M + 1), ((2 ^ M + 1 : ℕ) : ℝ) +
              ∑ n ∈ Finset.Ico (M + 1) (sumU + 1), x ^ n := by
            have hpart : Finset.range (sumU + 1) ⊆
                Finset.range (M + 1) ∪ Finset.Ico (M + 1) (sumU + 1) := by
              intro n hn
              simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at hn ⊢
              omega
            have hdisj : Disjoint (Finset.range (M + 1)) (Finset.Ico (M + 1) (sumU + 1)) := by
              rw [Finset.disjoint_left]
              intro n h1 h2
              rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
            calc ∑ n ∈ Finset.range (sumU + 1),
                    |(((evenReps (U_R : Set ℕ+) n).card : ℝ) - ((oddReps (U_R : Set ℕ+) n).card : ℝ)) * x ^ n|
                ≤ ∑ n ∈ Finset.range (M + 1) ∪ Finset.Ico (M + 1) (sumU + 1),
                    |(((evenReps (U_R : Set ℕ+) n).card : ℝ) - ((oddReps (U_R : Set ℕ+) n).card : ℝ)) * x ^ n| :=
                  Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ => abs_nonneg _
              _ = ∑ n ∈ Finset.range (M + 1),
                    |(((evenReps (U_R : Set ℕ+) n).card : ℝ) - ((oddReps (U_R : Set ℕ+) n).card : ℝ)) * x ^ n| +
                  ∑ n ∈ Finset.Ico (M + 1) (sumU + 1),
                    |(((evenReps (U_R : Set ℕ+) n).card : ℝ) - ((oddReps (U_R : Set ℕ+) n).card : ℝ)) * x ^ n| :=
                  Finset.sum_union hdisj
              _ ≤ ∑ n ∈ Finset.range (M + 1), ((2 ^ M + 1 : ℕ) : ℝ) +
                  ∑ n ∈ Finset.Ico (M + 1) (sumU + 1), x ^ n := by
                  refine add_le_add ?_ ?_
                  · refine Finset.sum_le_sum fun n hn => ?_
                    rw [abs_mul, abs_of_pos (pow_pos hx0 n)]
                    have hc := hcoeff_small n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
                    have hpow1 : x ^ n ≤ 1 := pow_le_one₀ (le_of_lt hx0) (le_of_lt hx1)
                    nlinarith [abs_nonneg (((evenReps (U_R : Set ℕ+) n).card : ℝ) -
                      ((oddReps (U_R : Set ℕ+) n).card : ℝ))]
                  · refine Finset.sum_le_sum fun n hn => ?_
                    rw [abs_mul, abs_of_pos (pow_pos hx0 n)]
                    have hc := hcoeff_big n (Finset.mem_Ico.mp hn).1
                    nlinarith [pow_pos hx0 n]
        _ ≤ ((M + 1 : ℕ) : ℝ) * ((2 ^ M + 1 : ℕ) : ℝ) + x ^ (M + 1) / (1 - x) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            exact add_le_add_left (sum_Ico_pow_le (le_of_lt hx0) hx1 (M + 1) (sumU + 1)) _
        _ ≤ Cconst / (1 - x) := by
            have hpow1 : x ^ (M + 1) ≤ 1 := pow_le_one₀ (le_of_lt hx0) (le_of_lt hx1)
            have h1 : x ^ (M + 1) / (1 - x) ≤ 1 / (1 - x) := div_le_div_of_nonneg_right hpow1 (le_of_lt h1x)
            have h2 : ((M + 1 : ℕ) : ℝ) * ((2 ^ M + 1 : ℕ) : ℝ) ≤
                ((M + 1 : ℕ) : ℝ) * ((2 ^ M + 1 : ℕ) : ℝ) / (1 - x) := by
              rw [le_div_iff₀ h1x]
              have hnn : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * ((2 ^ M + 1 : ℕ) : ℝ) := by positivity
              nlinarith
            dsimp only [Cconst]
            rw [add_div]
            linarith
    have hPR_bound : |∏ s ∈ S_R, (1 - x ^ (s : ℕ))| ≤ L * (1 - x) ^ (M + 1) := by
      rw [hfac, abs_mul]
      calc |∏ b ∈ A, (1 - x ^ (b : ℕ))| * |∏ u ∈ U_R, (1 - x ^ (u : ℕ))|
          ≤ ((∏ b ∈ A, ((b : ℕ) : ℝ)) * (1 - x) ^ (M + 2)) * (Cconst / (1 - x)) :=
            mul_le_mul hA_prod_bound hQ_bound (abs_nonneg _) (by positivity)
        _ = L * (1 - x) ^ (M + 1) := by
            dsimp only [L]
            have hpow : (1 - x) ^ (M + 2) = (1 - x) ^ (M + 1) * (1 - x) := pow_succ (1 - x) (M + 1)
            rw [hpow]
            field_simp [ne_of_gt h1x]
    have hreps_eq_SR : ∀ n ≤ R,
        evenReps (S_R : Set ℕ+) n = evenReps S n ∧ oddReps (S_R : Set ℕ+) n = oddReps S n := by
      intro n hn
      constructor <;> (ext F'; simp only [mem_evenReps, mem_oddReps]; constructor)
      · rintro ⟨hsub, h1, h2⟩; exact ⟨hsub.trans hSR_sub, h1, h2⟩
      · rintro ⟨hsub, h1, h2⟩
        refine ⟨?_, h1, h2⟩
        intro s hs
        rw [Finset.mem_coe]
        refine Finset.mem_filter.mpr ⟨mem_pnatUpTo.mpr ?_, hsub hs⟩
        have hle : (s : ℕ) ≤ ∑ z ∈ F', (z : ℕ) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs
        omega
      · rintro ⟨hsub, h1, h2⟩; exact ⟨hsub.trans hSR_sub, h1, h2⟩
      · rintro ⟨hsub, h1, h2⟩
        refine ⟨?_, h1, h2⟩
        intro s hs
        rw [Finset.mem_coe]
        refine Finset.mem_filter.mpr ⟨mem_pnatUpTo.mpr ?_, hsub hs⟩
        have hle : (s : ℕ) ≤ ∑ z ∈ F', (z : ℕ) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs
        omega
    have htail_diff : |∏ s ∈ S_R, (1 - x ^ (s : ℕ)) - B x| ≤ (1 - x) ^ (M + 1) := by
      rw [prod_one_sub_pow_eq_sum_diff]
      let sumS := ∑ s ∈ S_R, (s : ℕ)
      let fSR : ℕ → ℝ := fun n =>
        (((evenReps (S_R : Set ℕ+) n).card : ℝ) - ((oddReps (S_R : Set ℕ+) n).card : ℝ)) * x ^ n
      have hB_eq : B x = ∑ n ∈ Finset.range (M + 1), fSR n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hle : n ≤ R := by
          have : n < M + 1 := Finset.mem_range.mp hn
          omega
        rcases hreps_eq_SR n hle with ⟨he, ho⟩
        simp only [fSR, D, he, ho]
      have hzero_mid : ∀ n, M < n → n ≤ R → fSR n = 0 := by
        intro n hMn hnR
        rcases hreps_eq_SR n hnR with ⟨he, ho⟩
        rcases hM n hMn with ⟨ho1, he1⟩
        simp only [fSR, he, ho, he1, ho1, sub_self, zero_mul]
      have hdiff_eq : (∑ n ∈ Finset.range (sumS + 1), fSR n) - B x =
          ∑ n ∈ Finset.Ico (R + 1) (sumS + 1), fSR n := by
        rw [hB_eq]
        by_cases hRM : M ≤ sumS
        · have hsub1 : Finset.range (M + 1) ⊆ Finset.range (sumS + 1) :=
            Finset.range_mono (by omega)
          have hsdiff : Finset.range (sumS + 1) \ Finset.range (M + 1) =
              Finset.Ico (M + 1) (sumS + 1) := by
            ext n; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
          rw [← Finset.sum_sdiff hsub1, add_sub_cancel_right, hsdiff]
          symm
          refine Finset.sum_subset ?_ ?_
          · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
          · intro n hn hnot
            simp only [Finset.mem_Ico] at hn hnot
            exact hzero_mid n (by omega) (by omega)
        · have hEmpty : Finset.Ico (R + 1) (sumS + 1) = ∅ := by
            ext n; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
          rw [hEmpty, Finset.sum_empty, sub_eq_zero]
          refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
          intro n hn hnot
          simp only [Finset.mem_range] at hn hnot
          have hEmptyE : evenReps (S_R : Set ℕ+) n = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro F' hF'
            rcases mem_evenReps.mp hF' with ⟨hsub, _, hsum⟩
            have hle : ∑ s ∈ F', (s : ℕ) ≤ sumS :=
              Finset.sum_le_sum_of_subset (Finset.coe_subset.mp hsub)
            omega
          have hEmptyO : oddReps (S_R : Set ℕ+) n = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro F' hF'
            rcases mem_oddReps.mp hF' with ⟨hsub, _, hsum⟩
            have hle : ∑ s ∈ F', (s : ℕ) ≤ sumS :=
              Finset.sum_le_sum_of_subset (Finset.coe_subset.mp hsub)
            omega
          simp [fSR, hEmptyE, hEmptyO]
      change |(∑ n ∈ Finset.range (sumS + 1), fSR n) - B x| ≤ (1 - x) ^ (M + 1)
      rw [hdiff_eq]
      calc |∑ n ∈ Finset.Ico (R + 1) (sumS + 1), fSR n|
          ≤ ∑ n ∈ Finset.Ico (R + 1) (sumS + 1), |fSR n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico (R + 1) (sumS + 1), x ^ n := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hMn : M < n := by have := (Finset.mem_Ico.mp hn).1; omega
            have he1 : (evenReps (S_R : Set ℕ+) n).card ≤ 1 :=
              le_trans (Finset.card_le_card (evenReps_mono hSR_sub n)) (hM n hMn).2.le
            have ho1 : (oddReps (S_R : Set ℕ+) n).card ≤ 1 :=
              le_trans (Finset.card_le_card (oddReps_mono hSR_sub n)) (hM n hMn).1.le
            have h1 : (((evenReps (S_R : Set ℕ+) n).card : ℝ)) ≤ 1 := by exact_mod_cast he1
            have h2 : (((oddReps (S_R : Set ℕ+) n).card : ℝ)) ≤ 1 := by exact_mod_cast ho1
            have h3 : (0 : ℝ) ≤ (evenReps (S_R : Set ℕ+) n).card := Nat.cast_nonneg _
            have h4 : (0 : ℝ) ≤ (oddReps (S_R : Set ℕ+) n).card := Nat.cast_nonneg _
            dsimp only [fSR]
            rw [abs_mul, abs_of_pos (pow_pos hx0 n)]
            have habs1 : |((evenReps (S_R : Set ℕ+) n).card : ℝ) -
                ((oddReps (S_R : Set ℕ+) n).card : ℝ)| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith
            nlinarith [pow_pos hx0 n]
        _ ≤ x ^ (R + 1) / (1 - x) := sum_Ico_pow_le (le_of_lt hx0) hx1 (R + 1) (sumS + 1)
        _ ≤ (1 - x) ^ (M + 1) := by
            rw [div_le_iff₀ h1x]
            have hpow_le : x ^ (R + 1) ≤ x ^ n₀ :=
              pow_le_pow_of_le_one (le_of_lt hx0) (le_of_lt hx1) (by omega)
            have hpow_eq : (1 - x) ^ (M + 1) * (1 - x) = (1 - x) ^ (M + 2) :=
              (pow_succ (1 - x) (M + 1)).symm
            linarith
    have htri : |B x| ≤ |∏ s ∈ S_R, (1 - x ^ (s : ℕ))| + |∏ s ∈ S_R, (1 - x ^ (s : ℕ)) - B x| := by
      have h2 := abs_add_le (∏ s ∈ S_R, (1 - x ^ (s : ℕ))) (B x - ∏ s ∈ S_R, (1 - x ^ (s : ℕ)))
      have heq : (∏ s ∈ S_R, (1 - x ^ (s : ℕ))) + (B x - ∏ s ∈ S_R, (1 - x ^ (s : ℕ))) = B x := by ring
      rw [heq, abs_sub_comm (B x)] at h2
      exact h2
    linarith
  let c : ℕ → ℝ := fun i =>
    ∑ n ∈ Finset.Ico i (M + 1), D n * ((-1 : ℝ) ^ i * (Nat.choose n i : ℝ))
  have hB_expand : ∀ y : ℝ, B (1 - y) = ∑ i ∈ Finset.range (M + 1), c i * y ^ i := by
    intro y
    dsimp only [B, c]
    have hterm : ∀ n ∈ Finset.range (M + 1),
        D n * (1 - y) ^ n =
          ∑ i ∈ Finset.range (M + 1),
            if i ≤ n then D n * ((-1 : ℝ) ^ i * (Nat.choose n i : ℝ)) * y ^ i else 0 := by
      intro n hn
      have hnM : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have h1y : (1 - y) ^ n = ∑ i ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ i * (Nat.choose n i : ℝ)) * y ^ i := by
        rw [sub_eq_add_neg, add_comm, add_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
        ring
      rw [h1y, Finset.mul_sum]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (M + 1)).filter (fun i => i ≤ n) = Finset.range (n + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_mul]
    have hIco : (Finset.range (M + 1)).filter (fun n => i ≤ n) = Finset.Ico i (M + 1) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← Finset.sum_filter, hIco]
  have hc_zero : ∀ i ≤ M, c i = 0 := by
    refine sum_pow_coeff_zero_of_bound M c (L + 1) ?_
    intro y hy0 hy1
    rw [← hB_expand y]
    have h := hB_bound (1 - y) (by linarith) (by linarith)
    simpa using h
  have hB0 : B 0 = 1 := by
    dsimp only [B]
    rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range M, D (k + 1) * (0 : ℝ) ^ (k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp
    rw [hrest, zero_add, pow_zero, mul_one]
    simp only [D, evenReps_zero, oddReps_zero]
    norm_num
  have hB0' : B 0 = 0 := by
    have h1 := hB_expand 1
    simp only [sub_self, one_pow, mul_one] at h1
    rw [h1]
    exact Finset.sum_eq_zero fun i hi => hc_zero i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  linarith
