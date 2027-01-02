import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Finset

def Imo2020p5.answer : Set ℕ := Set.Ici 2
export Imo2020p5 (answer)

theorem imo2020p5 :
    {n : ℕ | 1 < n ∧ ∀ (deck : Fin n → ℕ), (∀ i, 0 < deck i) → (Pairwise fun j k ↦
      ∃ S : Finset (Fin n), S.Nonempty ∧
        (deck j + deck k : ℝ) / 2 = (∏ i ∈ S, (deck i : ℝ)) ^ (1 / (#S : ℝ))) →
      ∀ i j, deck i = deck j} = answer := by
  ext n
  simp only [Set.mem_setOf_eq, answer, Set.mem_Ici]
  constructor
  · intro ⟨hn, _⟩
    omega
  · intro hn2
    refine ⟨by omega, ?_⟩
    intro deck hpos hpair
    by_contra hneq
    have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let g : ℕ := Finset.univ.gcd deck
    have hgdvd : ∀ i : Fin n, g ∣ deck i := fun i =>
      Finset.gcd_dvd (Finset.mem_univ i)
    have hgpos : 0 < g :=
      Nat.pos_of_dvd_of_pos (hgdvd ⟨0, by omega⟩) (hpos ⟨0, by omega⟩)
    let b : Fin n → ℕ := fun i => deck i / g
    have hgb : ∀ i : Fin n, g * b i = deck i := fun i =>
      Nat.mul_div_cancel' (hgdvd i)
    have hbpos : ∀ i : Fin n, 0 < b i := by
      intro i
      have h1 : 0 < g * b i := by rw [hgb i]; exact hpos i
      exact Nat.pos_of_mul_pos_left h1
    have hprime_ndvd : ∀ p : ℕ, p.Prime → ∃ i : Fin n, ¬ p ∣ b i := by
      intro p hp
      by_contra hall
      have hgp_dvd : g * p ∣ g := by
        refine Finset.dvd_gcd fun i _ => ?_
        rw [← hgb i]
        have hpi : p ∣ b i := not_not.mp fun h => hall ⟨i, h⟩
        exact mul_dvd_mul_left g hpi
      have hle : g * p ≤ g := Nat.le_of_dvd hgpos hgp_dvd
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith
    have hbpair : ∀ j k : Fin n, j ≠ k →
        ∃ S : Finset (Fin n), S.Nonempty ∧
          (b j + b k) ^ #S = 2 ^ #S * ∏ i ∈ S, b i := by
      intro j k hjk
      rcases hpair hjk with ⟨S, hS, heq⟩
      refine ⟨S, hS, ?_⟩
      have hScard_pos : 0 < #S := hS.card_pos
      have hScard_ne : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hScard_pos.ne'
      have hprod_nn : 0 ≤ ∏ i ∈ S, (deck i : ℝ) :=
        Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
      have hpow_r : (((deck j : ℝ) + (deck k : ℝ)) / 2) ^ #S = ∏ i ∈ S, (deck i : ℝ) := by
        rw [heq, ← Real.rpow_natCast, ← Real.rpow_mul hprod_nn,
          one_div_mul_cancel hScard_ne, Real.rpow_one]
      have hpow_r2 : ((deck j : ℝ) + (deck k : ℝ)) ^ #S =
          (2 : ℝ) ^ #S * ∏ i ∈ S, (deck i : ℝ) := by
        rw [div_pow] at hpow_r
        have h2 : (2 : ℝ) ^ #S ≠ 0 := pow_ne_zero _ two_ne_zero
        calc ((deck j : ℝ) + (deck k : ℝ)) ^ #S
            = ((deck j : ℝ) + (deck k : ℝ)) ^ #S / (2 : ℝ) ^ #S * (2 : ℝ) ^ #S :=
              (div_mul_cancel₀ _ h2).symm
          _ = (∏ i ∈ S, (deck i : ℝ)) * (2 : ℝ) ^ #S := by rw [hpow_r]
          _ = (2 : ℝ) ^ #S * ∏ i ∈ S, (deck i : ℝ) := mul_comm _ _
      have hpow_n : (deck j + deck k) ^ #S = 2 ^ #S * ∏ i ∈ S, deck i := by
        exact_mod_cast hpow_r2
      have h1 : g ^ #S * (b j + b k) ^ #S = g ^ #S * (2 ^ #S * ∏ i ∈ S, b i) := by
        calc g ^ #S * (b j + b k) ^ #S
            = (g * (b j + b k)) ^ #S := (mul_pow _ _ _).symm
          _ = (g * b j + g * b k) ^ #S := by rw [mul_add]
          _ = (deck j + deck k) ^ #S := by rw [hgb j, hgb k]
          _ = 2 ^ #S * ∏ i ∈ S, deck i := hpow_n
          _ = 2 ^ #S * ∏ i ∈ S, (g * b i) := by
                congr 1
                exact Finset.prod_congr rfl fun i _ => (hgb i).symm
          _ = 2 ^ #S * (g ^ #S * ∏ i ∈ S, b i) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ = g ^ #S * (2 ^ #S * ∏ i ∈ S, b i) := by ring
      exact Nat.mul_left_cancel (pow_pos hgpos #S) h1
    rcases Finset.exists_max_image Finset.univ b huniv with ⟨j₀, _, hj₀max⟩
    have hj₀_ne_one : b j₀ ≠ 1 := by
      intro h1
      apply hneq
      intro i j
      have hbi : b i = 1 := by
        have hle := hj₀max i (Finset.mem_univ i)
        have hlt := hbpos i
        omega
      have hbj : b j = 1 := by
        have hle := hj₀max j (Finset.mem_univ j)
        have hlt := hbpos j
        omega
      rw [← hgb i, ← hgb j, hbi, hbj]
    rcases Nat.exists_prime_and_dvd hj₀_ne_one with ⟨p, hp, hpdvd_j₀⟩
    let T : Finset (Fin n) := Finset.univ.filter (fun i => ¬ p ∣ b i)
    have hT : T.Nonempty := by
      rcases hprime_ndvd p hp with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    rcases Finset.exists_max_image T b hT with ⟨k₀, hk₀T, hk₀max⟩
    have hndvd_k₀ : ¬ p ∣ b k₀ := (Finset.mem_filter.mp hk₀T).2
    have hjk_ne : j₀ ≠ k₀ := by
      intro h
      rw [h] at hpdvd_j₀
      exact hndvd_k₀ hpdvd_j₀
    have hk₀_lt_j₀ : b k₀ < b j₀ := by
      have hle : b k₀ ≤ b j₀ := hj₀max k₀ (Finset.mem_univ k₀)
      have hne : b k₀ ≠ b j₀ := by
        intro h
        rw [← h] at hpdvd_j₀
        exact hndvd_k₀ hpdvd_j₀
      omega
    rcases hbpair j₀ k₀ hjk_ne with ⟨S, hS, hpow⟩
    have hST : ∀ i ∈ S, i ∈ T := by
      intro i hiS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      intro hpi
      have hp_prod : p ∣ ∏ x ∈ S, b x := dvd_trans hpi (Finset.dvd_prod_of_mem b hiS)
      have hp_rhs : p ∣ 2 ^ #S * ∏ x ∈ S, b x := dvd_mul_of_dvd_right hp_prod _
      rw [← hpow] at hp_rhs
      have hp_sum : p ∣ b j₀ + b k₀ := hp.dvd_of_dvd_pow hp_rhs
      have hp_k₀ : p ∣ b k₀ := (Nat.dvd_add_right hpdvd_j₀).mp hp_sum
      exact hndvd_k₀ hp_k₀
    have hprod_le : ∏ i ∈ S, b i ≤ b k₀ ^ #S := by
      calc ∏ i ∈ S, b i
          ≤ ∏ _i ∈ S, b k₀ := Finset.prod_le_prod' fun i hi => hk₀max i (hST i hi)
        _ = b k₀ ^ #S := Finset.prod_const _
    have hle : (b j₀ + b k₀) ^ #S ≤ (2 * b k₀) ^ #S := by
      calc (b j₀ + b k₀) ^ #S
          = 2 ^ #S * ∏ i ∈ S, b i := hpow
        _ ≤ 2 ^ #S * b k₀ ^ #S := Nat.mul_le_mul_left _ hprod_le
        _ = (2 * b k₀) ^ #S := (mul_pow 2 (b k₀) #S).symm
    have hlt : (2 * b k₀) ^ #S < (b j₀ + b k₀) ^ #S :=
      Nat.pow_lt_pow_left (by omega) hS.card_pos.ne'
    omega
