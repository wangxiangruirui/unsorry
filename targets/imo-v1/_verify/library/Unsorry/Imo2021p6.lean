import Mathlib

open scoped Finset

private lemma base_m_injective {m : ℕ} (hm : 2 ≤ m) :
    ∀ {r : ℕ} (d₁ d₂ : Fin r → Fin m),
      (∑ k : Fin r, (d₁ k : ℕ) * m ^ (k : ℕ)) = (∑ k : Fin r, (d₂ k : ℕ) * m ^ (k : ℕ)) →
      d₁ = d₂ := by
  intro r
  induction r with
  | zero =>
    intro d₁ d₂ _
    exact Subsingleton.elim d₁ d₂
  | succ r ih =>
    intro d₁ d₂ hsum
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hpull : ∀ d : Fin (r + 1) → Fin m,
        ∑ i : Fin r, (d i.succ : ℕ) * (m * m ^ (i : ℕ)) =
          m * ∑ i : Fin r, (d i.succ : ℕ) * m ^ (i : ℕ) := by
      intro d
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hpull d₁, hpull d₂] at hsum
    have hmod : ((d₁ 0 : ℕ) + m * ∑ i : Fin r, (d₁ i.succ : ℕ) * m ^ (i : ℕ)) % m =
        ((d₂ 0 : ℕ) + m * ∑ i : Fin r, (d₂ i.succ : ℕ) * m ^ (i : ℕ)) % m :=
      congrArg (· % m) hsum
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (d₁ 0).isLt, Nat.mod_eq_of_lt (d₂ 0).isLt] at hmod
    have h0 : d₁ 0 = d₂ 0 := Fin.ext hmod
    have htail_mul : m * ∑ i : Fin r, (d₁ i.succ : ℕ) * m ^ (i : ℕ) =
        m * ∑ i : Fin r, (d₂ i.succ : ℕ) * m ^ (i : ℕ) := by
      omega
    have htail : ∑ i : Fin r, (d₁ i.succ : ℕ) * m ^ (i : ℕ) =
        ∑ i : Fin r, (d₂ i.succ : ℕ) * m ^ (i : ℕ) :=
      Nat.mul_left_cancel (by omega : 0 < m) htail_mul
    have hsucc : (fun i : Fin r => d₁ i.succ) = (fun i : Fin r => d₂ i.succ) :=
      ih _ _ htail
    funext i
    refine Fin.cases h0 (fun j => congrFun hsucc j) i

theorem imo2021p6 {m : ℕ} (hm : 2 ≤ m) (A : Finset ℤ) (B : Fin m → Finset ℤ) (hBA : ∀ i, B i ⊆ A)
    (hB : ∀ k, ∑ i ∈ B k, i = m ^ ((k : ℕ) + 1)) : (m : ℚ) / 2 ≤ #A := by
  let coeff (d : Fin m → Fin m) (a : ℤ) : ℕ :=
    ∑ k : Fin m, if a ∈ B k then (d k : ℕ) else 0
  have hcoeff_lt : ∀ (d : Fin m → Fin m) (a : ℤ), coeff d a < m ^ 2 := by
    intro d a
    have hle : coeff d a ≤ ∑ _k : Fin m, (m - 1) := by
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs
      · have := (d k).isLt
        omega
      · omega
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    have hlt : m * (m - 1) < m ^ 2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact lt_of_le_of_lt hle hlt
  let Φ : (Fin m → Fin m) → (A → Fin (m ^ 2)) :=
    fun d a => ⟨coeff d a.1, hcoeff_lt d a.1⟩
  have hsum_eval : ∀ d : Fin m → Fin m,
      ∑ a ∈ A, (coeff d a : ℤ) * a =
        (m : ℤ) * ∑ k : Fin m, (d k : ℤ) * (m : ℤ) ^ (k : ℕ) := by
    intro d
    calc
      ∑ a ∈ A, (coeff d a : ℤ) * a
          = ∑ a ∈ A, ∑ k : Fin m, (if a ∈ B k then (d k : ℤ) else 0) * a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_mul]
            congr 1
            dsimp only [coeff]
            push_cast
            refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs <;> simp
      _ = ∑ k : Fin m, ∑ a ∈ A, (if a ∈ B k then (d k : ℤ) else 0) * a :=
            Finset.sum_comm
      _ = ∑ k : Fin m, (d k : ℤ) * ∑ a ∈ B k, a := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            have hite : ∀ a ∈ A, (if a ∈ B k then (d k : ℤ) else 0) * a =
                if a ∈ B k then (d k : ℤ) * a else 0 := by
              intro a _
              split_ifs <;> ring
            rw [Finset.sum_congr rfl hite, ← Finset.sum_filter,
              Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hBA k)]
      _ = ∑ k : Fin m, (d k : ℤ) * (m : ℤ) ^ ((k : ℕ) + 1) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hB k]
      _ = (m : ℤ) * ∑ k : Fin m, (d k : ℤ) * (m : ℤ) ^ (k : ℕ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pow_succ']
            ring
  have hΦ_inj : Function.Injective Φ := by
    intro d₁ d₂ hΦ
    have hcoeff_eq : ∀ a ∈ A, coeff d₁ a = coeff d₂ a := by
      intro a ha
      have hval := congrArg (fun f => (f ⟨a, ha⟩).1) hΦ
      exact hval
    have hZ : (m : ℤ) * ∑ k : Fin m, (d₁ k : ℤ) * (m : ℤ) ^ (k : ℕ) =
        (m : ℤ) * ∑ k : Fin m, (d₂ k : ℤ) * (m : ℤ) ^ (k : ℕ) := by
      rw [← hsum_eval d₁, ← hsum_eval d₂]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hcoeff_eq a ha]
    have hZ' : ∑ k : Fin m, (d₁ k : ℤ) * (m : ℤ) ^ (k : ℕ) =
        ∑ k : Fin m, (d₂ k : ℤ) * (m : ℤ) ^ (k : ℕ) :=
      mul_left_cancel₀ (by positivity : (m : ℤ) ≠ 0) hZ
    have hN : ∑ k : Fin m, (d₁ k : ℕ) * m ^ (k : ℕ) =
        ∑ k : Fin m, (d₂ k : ℕ) * m ^ (k : ℕ) := by
      have hcast : ((∑ k : Fin m, (d₁ k : ℕ) * m ^ (k : ℕ) : ℕ) : ℤ) =
          ((∑ k : Fin m, (d₂ k : ℕ) * m ^ (k : ℕ) : ℕ) : ℤ) := by
        push_cast
        exact hZ'
      exact Int.ofNat.inj hcast
    exact base_m_injective hm d₁ d₂ hN
  have hcard_le : Fintype.card (Fin m → Fin m) ≤ Fintype.card (A → Fin (m ^ 2)) :=
    Fintype.card_le_of_injective Φ hΦ_inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard_le
  rw [← pow_mul] at hcard_le
  have hm_le : m ≤ 2 * #A := (Nat.pow_le_pow_iff_right (by omega : 1 < m)).mp hcard_le
  have hm_leQ : (m : ℚ) ≤ 2 * (#A : ℚ) := by exact_mod_cast hm_le
  linarith
