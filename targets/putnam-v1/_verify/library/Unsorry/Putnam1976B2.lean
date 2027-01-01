import Mathlib

open Polynomial Filter Topology
abbrev putnam_1976_b2_solution : ℕ × Set (List (ℤ × ℤ)) := (8, {[(0, 0)], [(2, 0)], [(0, 1)], [(0, 2)], [(0, 3)], [(0, 4)], [(0, 5)], [(0, 6)]})

theorem putnam_1976_b2 (G : Type*) [Group G]
(A B : G)
(word : List (ℤ × ℤ) → G)
(hword : word = fun w : List (ℤ × ℤ) => (List.map (fun t : ℤ × ℤ => A^(t.1)*B^(t.2)) w).prod)
(hG : ∀ g : G, ∃ w : List (ℤ × ℤ), g = word w)
(hA : A^4 = 1 ∧ A^2 ≠ 1)
(hB : B^7 = 1 ∧ B ≠ 1)
(h1 : A*B*A^(-(1 : ℤ))*B = 1)
(S : Set G)
(hS : S = {g : G | ∃ C : G, C^2 = g})
: S.ncard = putnam_1976_b2_solution.1 ∧ S = {word w | w ∈ putnam_1976_b2_solution.2} := by
  subst hword hS
  have hconj : A * B * A⁻¹ = B⁻¹ := by
    have h1' : A * B * A⁻¹ * B = 1 := by simpa using h1
    exact eq_inv_of_mul_eq_one_left h1'
  have hBA : B * A = A * B⁻¹ := by
    have h2 := congrArg (fun g => g⁻¹) hconj
    simp only [mul_inv_rev, inv_inv] at h2
    calc B * A = (A * (B⁻¹ * A⁻¹)) * A := congrArg (· * A) h2.symm
      _ = A * B⁻¹ := by simp only [mul_assoc, inv_mul_cancel, mul_one]
  have hBpowA : ∀ k : ℤ, B ^ k * A = A * B ^ (-k) := by
    intro k
    have hsemi : SemiconjBy A B⁻¹ B := by
      unfold SemiconjBy
      exact hBA.symm
    have hz : SemiconjBy A (B⁻¹ ^ k) (B ^ k) := hsemi.zpow_right k
    unfold SemiconjBy at hz
    rw [inv_zpow, ← zpow_neg] at hz
    exact hz.symm
  have hBpowAinv : ∀ k : ℤ, B ^ k * A⁻¹ = A⁻¹ * B ^ (-k) := by
    intro k
    have h := hBpowA (-k)
    rw [neg_neg] at h
    calc B ^ k * A⁻¹ = A⁻¹ * (A * B ^ k) * A⁻¹ := by group
      _ = A⁻¹ * (B ^ (-k) * A) * A⁻¹ := by rw [h]
      _ = A⁻¹ * B ^ (-k) := by group
  have hcomm_zpow : ∀ m k : ℤ, ∃ k' : ℤ, B ^ k * A ^ m = A ^ m * B ^ k' := by
    intro m
    induction m using Int.induction_on with
    | zero => intro k; exact ⟨k, by simp⟩
    | succ n ih =>
      intro k
      obtain ⟨k', hk'⟩ := ih k
      refine ⟨-k', ?_⟩
      rw [zpow_add_one, ← mul_assoc, hk', mul_assoc, hBpowA k', ← mul_assoc]
    | pred n ih =>
      intro k
      obtain ⟨k', hk'⟩ := ih k
      refine ⟨-k', ?_⟩
      rw [zpow_sub_one, ← mul_assoc, hk', mul_assoc, hBpowAinv k', ← mul_assoc]
  have hnormal : ∀ g : G, ∃ m k : ℤ, g = A ^ m * B ^ k := by
    intro g
    obtain ⟨w, rfl⟩ := hG g
    induction w with
    | nil => exact ⟨0, 0, by simp⟩
    | cons hd tl ih =>
      obtain ⟨m, k, htl⟩ := ih
      dsimp only at htl
      simp only [List.map_cons, List.prod_cons]
      rw [htl]
      obtain ⟨k', hk'⟩ := hcomm_zpow m hd.2
      refine ⟨hd.1 + m, k' + k, ?_⟩
      rw [zpow_add, zpow_add]
      calc A ^ hd.1 * B ^ hd.2 * (A ^ m * B ^ k)
          = A ^ hd.1 * (B ^ hd.2 * A ^ m) * B ^ k := by group
        _ = A ^ hd.1 * (A ^ m * B ^ k') * B ^ k := by rw [hk']
        _ = A ^ hd.1 * A ^ m * (B ^ k' * B ^ k) := by group
  have hA4z : A ^ (4 : ℤ) = 1 := by exact_mod_cast hA.1
  have hB7z : B ^ (7 : ℤ) = 1 := by exact_mod_cast hB.1
  have hAmod : ∀ m : ℤ, A ^ m = A ^ (m % 4) := by
    intro m
    have hdiv : m = 4 * (m / 4) + m % 4 := (Int.mul_ediv_add_emod m 4).symm
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, hA4z, one_zpow, one_mul]
  have hBmod : ∀ k : ℤ, B ^ k = B ^ (k % 7) := by
    intro k
    have hdiv : k = 7 * (k / 7) + k % 7 := (Int.mul_ediv_add_emod k 7).symm
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, hB7z, one_zpow, one_mul]
  have hBpowA2 : ∀ k : ℤ, B ^ k * A ^ (2 : ℤ) = A ^ (2 : ℤ) * B ^ k := by
    intro k
    calc B ^ k * A ^ (2 : ℤ) = B ^ k * A * A := by rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one]; group
      _ = A * (B ^ (-k) * A) := by rw [hBpowA k]; group
      _ = A * (A * B ^ (-(-k))) := by rw [hBpowA (-k)]
      _ = A ^ (2 : ℤ) * B ^ k := by rw [neg_neg, show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one]; group
  have hBpowA3 : ∀ k : ℤ, B ^ k * A ^ (3 : ℤ) = A ^ (3 : ℤ) * B ^ (-k) := by
    intro k
    calc B ^ k * A ^ (3 : ℤ) = (B ^ k * A ^ (2 : ℤ)) * A := by
          rw [show (3 : ℤ) = 2 + 1 from rfl, zpow_add, zpow_one]; group
      _ = A ^ (2 : ℤ) * (B ^ k * A) := by rw [hBpowA2 k]; group
      _ = A ^ (2 : ℤ) * (A * B ^ (-k)) := by rw [hBpowA k]
      _ = A ^ (3 : ℤ) * B ^ (-k) := by
          rw [show (3 : ℤ) = 2 + 1 from rfl, zpow_add, zpow_one]; group
  let T : Set G := {1, A ^ 2, B, B ^ 2, B ^ 3, B ^ 4, B ^ 5, B ^ 6}
  have hT_eq_words : {g : G | ∃ w ∈ putnam_1976_b2_solution.2,
      (List.map (fun t : ℤ × ℤ => A ^ t.1 * B ^ t.2) w).prod = g} = T := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, zpow_zero, one_mul, mul_one, zpow_one, T]
    have ha2 : A ^ (2 : ℤ) = A ^ 2 := zpow_natCast A 2
    have hb2 : B ^ (2 : ℤ) = B ^ 2 := zpow_natCast B 2
    have hb3 : B ^ (3 : ℤ) = B ^ 3 := zpow_natCast B 3
    have hb4 : B ^ (4 : ℤ) = B ^ 4 := zpow_natCast B 4
    have hb5 : B ^ (5 : ℤ) = B ^ 5 := zpow_natCast B 5
    have hb6 : B ^ (6 : ℤ) = B ^ 6 := zpow_natCast B 6
    rw [ha2, hb2, hb3, hb4, hb5, hb6]
    tauto
  have hBpow_mem : ∀ k : ℤ, B ^ k ∈ T := by
    intro k
    rw [hBmod k]
    have hlo : 0 ≤ k % 7 := Int.emod_nonneg k (by norm_num)
    have hhi : k % 7 < 7 := Int.emod_lt_of_pos k (by norm_num)
    have hcases : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨
        k % 7 = 4 ∨ k % 7 = 5 ∨ k % 7 = 6 := by omega
    rcases hcases with h | h | h | h | h | h | h <;> rw [h]
    · simp only [zpow_zero, T, Set.mem_insert_iff, Set.mem_singleton_iff, true_or]
    · simp only [zpow_one, T, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
    · rw [show B ^ (2 : ℤ) = B ^ 2 from zpow_natCast B 2]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [show B ^ (3 : ℤ) = B ^ 3 from zpow_natCast B 3]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [show B ^ (4 : ℤ) = B ^ 4 from zpow_natCast B 4]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · rw [show B ^ (5 : ℤ) = B ^ 5 from zpow_natCast B 5]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · rw [show B ^ (6 : ℤ) = B ^ 6 from zpow_natCast B 6]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hST : {g : G | ∃ C : G, C ^ 2 = g} = T := by
    ext g
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨C, rfl⟩
      obtain ⟨m, k, rfl⟩ := hnormal C
      rw [hAmod m]
      have hlo : 0 ≤ m % 4 := Int.emod_nonneg m (by norm_num)
      have hhi : m % 4 < 4 := Int.emod_lt_of_pos m (by norm_num)
      have hcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases hcases with h | h | h | h <;> rw [h]
      · simp only [zpow_zero, one_mul, sq, ← zpow_add]
        exact hBpow_mem (k + k)
      · have hsq : (A ^ (1 : ℤ) * B ^ k) ^ 2 = A ^ 2 := by
          rw [zpow_one, sq]
          calc A * B ^ k * (A * B ^ k) = A * (B ^ k * A) * B ^ k := by group
            _ = A * (A * B ^ (-k)) * B ^ k := by rw [hBpowA k]
            _ = A * A * (B ^ (-k) * B ^ k) := by group
            _ = A ^ 2 := by rw [zpow_neg, inv_mul_cancel, mul_one, sq]
        rw [hsq]
        exact Or.inr (Or.inl rfl)
      · have hsq : (A ^ (2 : ℤ) * B ^ k) ^ 2 = B ^ (k + k) := by
          rw [sq]
          calc A ^ (2 : ℤ) * B ^ k * (A ^ (2 : ℤ) * B ^ k)
              = A ^ (2 : ℤ) * (B ^ k * A ^ (2 : ℤ)) * B ^ k := by simp only [mul_assoc]
            _ = A ^ (2 : ℤ) * (A ^ (2 : ℤ) * B ^ k) * B ^ k := by rw [hBpowA2 k]
            _ = (A ^ (2 : ℤ) * A ^ (2 : ℤ)) * (B ^ k * B ^ k) := by simp only [mul_assoc]
            _ = A ^ (4 : ℤ) * B ^ (k + k) := by rw [← zpow_add, ← zpow_add]; rfl
            _ = B ^ (k + k) := by rw [hA4z, one_mul]
        rw [hsq]
        exact hBpow_mem (k + k)
      · have hsq : (A ^ (3 : ℤ) * B ^ k) ^ 2 = A ^ 2 := by
          rw [sq]
          calc A ^ (3 : ℤ) * B ^ k * (A ^ (3 : ℤ) * B ^ k)
              = A ^ (3 : ℤ) * (B ^ k * A ^ (3 : ℤ)) * B ^ k := by simp only [mul_assoc]
            _ = A ^ (3 : ℤ) * (A ^ (3 : ℤ) * B ^ (-k)) * B ^ k := by rw [hBpowA3 k]
            _ = (A ^ (3 : ℤ) * A ^ (3 : ℤ)) * (B ^ (-k) * B ^ k) := by simp only [mul_assoc]
            _ = A ^ (6 : ℤ) := by rw [zpow_neg, inv_mul_cancel, mul_one, ← zpow_add]; rfl
            _ = A ^ (4 : ℤ) * A ^ (2 : ℤ) := by rw [← zpow_add]; rfl
            _ = A ^ 2 := by rw [hA4z, one_mul]; exact zpow_natCast A 2
        rw [hsq]
        exact Or.inr (Or.inl rfl)
    · intro hg
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with h | h | h | h | h | h | h | h <;> rw [h]
      · exact ⟨1, by simp⟩
      · exact ⟨A, rfl⟩
      · exact ⟨B ^ 4, by rw [← pow_mul, show 4 * 2 = 7 + 1 from rfl, pow_add, hB.1, one_mul, pow_one]⟩
      · exact ⟨B, rfl⟩
      · exact ⟨B ^ 5, by rw [← pow_mul, show 5 * 2 = 7 + 3 from rfl, pow_add, hB.1, one_mul]⟩
      · exact ⟨B ^ 2, by rw [← pow_mul]⟩
      · exact ⟨B ^ 6, by rw [← pow_mul, show 6 * 2 = 7 + 5 from rfl, pow_add, hB.1, one_mul]⟩
      · exact ⟨B ^ 3, by rw [← pow_mul]⟩
  have hordB : orderOf B = 7 := by
    have hdvd : orderOf B ∣ 7 := orderOf_dvd_of_pow_eq_one hB.1
    have hne1 : orderOf B ≠ 1 := by
      intro h1'
      exact hB.2 (orderOf_eq_one_iff.mp h1')
    exact (Nat.Prime.eq_one_or_self_of_dvd (by norm_num) _ hdvd).resolve_left hne1
  have hBpow_inj : ∀ i j : ℕ, i < 7 → j < 7 → B ^ i = B ^ j → i = j := by
    intro i j hi hj heq
    wlog hle : i ≤ j generalizing i j
    · exact (this j i hj hi heq.symm (by omega)).symm
    have hdiff : B ^ (j - i) = 1 := by
      have h1' : B ^ i * B ^ (j - i) = B ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, heq]
      exact mul_left_cancel h1'
    have hdvd : 7 ∣ j - i := by
      rw [← hordB]
      exact orderOf_dvd_of_pow_eq_one hdiff
    omega
  have hA2_ne_B : ∀ j : ℕ, A ^ 2 ≠ B ^ j := by
    intro j heq
    have h1' : (A ^ 2) ^ 7 = 1 := by
      rw [heq, ← pow_mul, mul_comm j 7, pow_mul, hB.1, one_pow]
    have h2' : (A ^ 2) ^ 7 = A ^ 2 := by
      rw [← pow_mul, show 2 * 7 = 4 * 3 + 2 from rfl, pow_add, pow_mul, hA.1, one_pow, one_mul]
    rw [h2'] at h1'
    exact hA.2 h1'
  have hT_card : T.ncard = 8 := by
    classical
    let F : Finset G := {1, A ^ 2, B, B ^ 2, B ^ 3, B ^ 4, B ^ 5, B ^ 6}
    have hTF : T = (F : Set G) := by
      simp only [T, F, Finset.coe_insert, Finset.coe_singleton]
    have hBne : ∀ i j : ℕ, i < 7 → j < 7 → i ≠ j → B ^ i ≠ B ^ j :=
      fun i j hi hj hne h => hne (hBpow_inj i j hi hj h)
    rw [hTF, Set.ncard_coe_finset]
    dsimp only [F]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hBne 5 6 (by omega) (by omega) (by omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hBne 4 5 (by omega) (by omega) (by omega), hBne 4 6 (by omega) (by omega) (by omega)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hBne 3 4 (by omega) (by omega) (by omega), hBne 3 5 (by omega) (by omega) (by omega),
        hBne 3 6 (by omega) (by omega) (by omega)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hBne 2 3 (by omega) (by omega) (by omega), hBne 2 4 (by omega) (by omega) (by omega),
        hBne 2 5 (by omega) (by omega) (by omega), hBne 2 6 (by omega) (by omega) (by omega)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by simpa using hBne 1 2 (by omega) (by omega) (by omega),
        by simpa using hBne 1 3 (by omega) (by omega) (by omega),
        by simpa using hBne 1 4 (by omega) (by omega) (by omega),
        by simpa using hBne 1 5 (by omega) (by omega) (by omega),
        by simpa using hBne 1 6 (by omega) (by omega) (by omega)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by simpa using hA2_ne_B 1, hA2_ne_B 2, hA2_ne_B 3, hA2_ne_B 4, hA2_ne_B 5, hA2_ne_B 6⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by simpa using (hA2_ne_B 0).symm,
        by simpa using hBne 0 1 (by omega) (by omega) (by omega),
        by simpa using hBne 0 2 (by omega) (by omega) (by omega),
        by simpa using hBne 0 3 (by omega) (by omega) (by omega),
        by simpa using hBne 0 4 (by omega) (by omega) (by omega),
        by simpa using hBne 0 5 (by omega) (by omega) (by omega),
        by simpa using hBne 0 6 (by omega) (by omega) (by omega)⟩
  exact ⟨by rw [hST, hT_card], by rw [hST, hT_eq_words]⟩
