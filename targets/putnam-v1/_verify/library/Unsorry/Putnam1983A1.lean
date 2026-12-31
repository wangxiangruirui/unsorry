import Mathlib

abbrev putnam_1983_a1_solution : ℕ := 2301

private lemma phi_inj :
    Function.Injective (fun p : ℕ × ℕ => (2 : ℤ) ^ p.1 * (5 : ℤ) ^ p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hnat : 2 ^ a₁ * 5 ^ b₁ = 2 ^ a₂ * 5 ^ b₂ := by
    have hcast : ((2 ^ a₁ * 5 ^ b₁ : ℕ) : ℤ) = ((2 ^ a₂ * 5 ^ b₂ : ℕ) : ℤ) := by
      push_cast
      exact h
    exact Int.ofNat.inj hcast
  have hle : ∀ x₁ y₁ x₂ y₂ : ℕ, 2 ^ x₁ * 5 ^ y₁ = 2 ^ x₂ * 5 ^ y₂ → x₁ ≤ x₂ := by
    intro x₁ y₁ x₂ y₂ heq
    have hdvd : 2 ^ x₁ ∣ 2 ^ x₂ * 5 ^ y₂ := ⟨5 ^ y₁, heq.symm⟩
    have hcop : Nat.Coprime (2 ^ x₁) (5 ^ y₂) :=
      ((by decide : Nat.Coprime 2 5).pow_left x₁).pow_right y₂
    have hdvd2 : 2 ^ x₁ ∣ 2 ^ x₂ := hcop.dvd_of_dvd_mul_right hdvd
    have hpow_le : 2 ^ x₁ ≤ 2 ^ x₂ := Nat.le_of_dvd (by positivity) hdvd2
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
  have ha : a₁ = a₂ := le_antisymm (hle a₁ b₁ a₂ b₂ hnat) (hle a₂ b₂ a₁ b₁ hnat.symm)
  subst ha
  have hb5 : 5 ^ b₁ = 5 ^ b₂ :=
    Nat.mul_left_cancel (by positivity : 0 < 2 ^ a₁) hnat
  have hb : b₁ = b₂ := Nat.pow_right_injective (by decide : 2 ≤ 5) hb5
  subst hb
  rfl

private lemma int_pow_10_40 : (10 : ℤ) ^ 40 = ((2 ^ 40 * 5 ^ 40 : ℕ) : ℤ) := by
  calc (10 : ℤ) ^ 40 = (2 * 5 : ℤ) ^ 40 := congrArg (· ^ 40) (by norm_num)
    _ = (2 : ℤ) ^ 40 * (5 : ℤ) ^ 40 := mul_pow 2 5 40
    _ = ((2 ^ 40 * 5 ^ 40 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]

private lemma int_pow_20_30 : (20 : ℤ) ^ 30 = ((2 ^ 60 * 5 ^ 30 : ℕ) : ℤ) := by
  calc (20 : ℤ) ^ 30 = ((2 : ℤ) ^ 2 * 5) ^ 30 := congrArg (· ^ 30) (by norm_num)
    _ = ((2 : ℤ) ^ 2) ^ 30 * (5 : ℤ) ^ 30 := mul_pow ((2 : ℤ) ^ 2) 5 30
    _ = (2 : ℤ) ^ (2 * 30) * (5 : ℤ) ^ 30 := by rw [← pow_mul]
    _ = (2 : ℤ) ^ 60 * (5 : ℤ) ^ 30 := congrArg (fun k => (2 : ℤ) ^ k * (5 : ℤ) ^ 30) (by norm_num)
    _ = ((2 ^ 60 * 5 ^ 30 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]

private lemma dvd_pow_two_five (A₀ B₀ m : ℕ) (hm : m ∣ 2 ^ A₀ * 5 ^ B₀) :
    ∃ a ≤ A₀, ∃ b ≤ B₀, m = 2 ^ a * 5 ^ b := by
  rcases Nat.dvd_mul.mp hm with ⟨d₁, d₂, hd₁, hd₂, rfl⟩
  rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 2)).mp hd₁ with ⟨a, ha, rfl⟩
  rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).mp hd₂ with ⟨b, hb, rfl⟩
  exact ⟨a, ha, b, hb, rfl⟩

private lemma pos_dvd_pow_iff (A₀ B₀ : ℕ) (n : ℤ) :
    (n > 0 ∧ n ∣ ((2 ^ A₀ * 5 ^ B₀ : ℕ) : ℤ)) ↔
      ∃ a ≤ A₀, ∃ b ≤ B₀, (2 : ℤ) ^ a * (5 : ℤ) ^ b = n := by
  constructor
  · rintro ⟨hn_pos, hd⟩
    set m : ℕ := n.toNat
    have hm : (m : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [← hm] at hd
    rcases dvd_pow_two_five A₀ B₀ m (Int.ofNat_dvd.mp hd) with ⟨a, ha, b, hb, hm_eq⟩
    refine ⟨a, ha, b, hb, ?_⟩
    rw [← hm, hm_eq]
    push_cast
    rfl
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨by positivity, ⟨(2 : ℤ) ^ (A₀ - a) * (5 : ℤ) ^ (B₀ - b), ?_⟩⟩
    push_cast
    calc
      (2 : ℤ) ^ A₀ * (5 : ℤ) ^ B₀
          = (2 : ℤ) ^ (a + (A₀ - a)) * (5 : ℤ) ^ (b + (B₀ - b)) := by
            rw [Nat.add_sub_of_le ha, Nat.add_sub_of_le hb]
      _ = ((2 : ℤ) ^ a * (2 : ℤ) ^ (A₀ - a)) * ((5 : ℤ) ^ b * (5 : ℤ) ^ (B₀ - b)) := by
            rw [pow_add, pow_add]
      _ = (2 : ℤ) ^ a * (5 : ℤ) ^ b * ((2 : ℤ) ^ (A₀ - a) * (5 : ℤ) ^ (B₀ - b)) := by ring

private lemma encard_pos_dvd_two_five_union (a₁ b₁ a₂ b₂ : ℕ) :
    {n : ℤ | n > 0 ∧ (n ∣ ((2 ^ a₁ * 5 ^ b₁ : ℕ) : ℤ) ∨ n ∣ ((2 ^ a₂ * 5 ^ b₂ : ℕ) : ℤ))}.encard =
      ((a₁ + 1) * (b₁ + 1) + (a₂ + 1) * (b₂ + 1) - (min a₁ a₂ + 1) * (min b₁ b₂ + 1) : ℕ) := by
  let A : Finset (ℕ × ℕ) := Finset.range (a₁ + 1) ×ˢ Finset.range (b₁ + 1)
  let B : Finset (ℕ × ℕ) := Finset.range (a₂ + 1) ×ˢ Finset.range (b₂ + 1)
  let E : Finset (ℕ × ℕ) := A ∪ B
  let φ : ℕ × ℕ → ℤ := fun p => (2 : ℤ) ^ p.1 * (5 : ℤ) ^ p.2
  have hS : {n : ℤ | n > 0 ∧ (n ∣ ((2 ^ a₁ * 5 ^ b₁ : ℕ) : ℤ) ∨
      n ∣ ((2 ^ a₂ * 5 ^ b₂ : ℕ) : ℤ))} = ((E.image φ : Finset ℤ) : Set ℤ) := by
    ext n
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨hn_pos, hd | hd⟩
      · rcases (pos_dvd_pow_iff a₁ b₁ n).mp ⟨hn_pos, hd⟩ with ⟨a, ha, b, hb, hab⟩
        refine ⟨(a, b), Finset.mem_union_left B ?_, hab⟩
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      · rcases (pos_dvd_pow_iff a₂ b₂ n).mp ⟨hn_pos, hd⟩ with ⟨a, ha, b, hb, hab⟩
        refine ⟨(a, b), Finset.mem_union_right A ?_, hab⟩
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      rcases Finset.mem_union.mp hp with hA | hB
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hA
        have h := (pos_dvd_pow_iff a₁ b₁ (φ (a, b))).mpr ⟨a, by omega, b, by omega, rfl⟩
        exact ⟨h.1, Or.inl h.2⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hB
        have h := (pos_dvd_pow_iff a₂ b₂ (φ (a, b))).mpr ⟨a, by omega, b, by omega, rfl⟩
        exact ⟨h.1, Or.inr h.2⟩
  have hAB : A ∩ B = Finset.range (min a₁ a₂ + 1) ×ˢ Finset.range (min b₁ b₂ + 1) := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_inter, Finset.mem_product, Finset.mem_range,
      Nat.lt_succ_iff, le_min_iff]
    tauto
  have hE_card : E.card =
      (a₁ + 1) * (b₁ + 1) + (a₂ + 1) * (b₂ + 1) - (min a₁ a₂ + 1) * (min b₁ b₂ + 1) := by
    have hinc := Finset.card_union_add_card_inter A B
    have hA_card : A.card = (a₁ + 1) * (b₁ + 1) := by
      simp only [A, Finset.card_product, Finset.card_range]
    have hB_card : B.card = (a₂ + 1) * (b₂ + 1) := by
      simp only [B, Finset.card_product, Finset.card_range]
    have hAB_card : (A ∩ B).card = (min a₁ a₂ + 1) * (min b₁ b₂ + 1) := by
      rw [hAB, Finset.card_product, Finset.card_range, Finset.card_range]
    rw [hA_card, hB_card, hAB_card] at hinc
    dsimp only [E]
    exact Nat.eq_sub_of_add_eq hinc
  rw [hS, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective E phi_inj, hE_card]

theorem putnam_1983_a1 : {n : ℤ | n > 0 ∧ (n ∣ 10 ^ 40 ∨ n ∣ 20 ^ 30)}.encard = putnam_1983_a1_solution := by
  rw [int_pow_10_40, int_pow_20_30]
  exact (encard_pos_dvd_two_five_union 40 40 60 30).trans
    (congrArg Nat.cast (by norm_num : (40 + 1) * (40 + 1) + (60 + 1) * (30 + 1) -
      (min 40 60 + 1) * (min 40 30 + 1) = putnam_1983_a1_solution))
