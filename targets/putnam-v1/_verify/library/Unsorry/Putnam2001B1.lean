import Mathlib

open Topology Filter Polynomial Set

theorem putnam_2001_b1 (n : ℕ)
  (_hn : n > 0) (hn' : Even n)
  (nums : Fin n → Fin n → ℤ)
  (colors : Fin n → Fin n → Fin 2)
  (hnums : ∀ k l, nums k l = k * n + l + 1)
  (hcolorsrows : ∀ k, (∑ l, (if (colors k l = 0) then 1 else 0)) = n / 2)
  (hcolorscols : ∀ l, (∑ k, (if (colors k l = 0) then 1 else 0)) = n / 2) :
  (∑ k, ∑ l, (if (colors k l = 0) then (nums k l) else 0)) = (∑ k, ∑ l, (if (colors k l = 1) then (nums k l) else 0)) := by
  obtain ⟨m, rfl⟩ := hn'
  have hhalf : (m + m) / 2 = m := by omega
  have hrows0 : ∀ k : Fin (m + m), (∑ l : Fin (m + m), (if colors k l = 0 then (1 : ℤ) else 0)) = m := by
    intro k
    have h := hcolorsrows k
    rw [hhalf] at h
    exact_mod_cast h
  have hcols0 : ∀ l : Fin (m + m), (∑ k : Fin (m + m), (if colors k l = 0 then (1 : ℤ) else 0)) = m := by
    intro l
    have h := hcolorscols l
    rw [hhalf] at h
    exact_mod_cast h
  have hfin2 : ∀ x : Fin 2, (if x = 0 then (1 : ℤ) else 0) + (if x = 1 then (1 : ℤ) else 0) = 1 := by
    intro x; fin_cases x <;> decide
  have hrows1 : ∀ k : Fin (m + m), (∑ l : Fin (m + m), (if colors k l = 1 then (1 : ℤ) else 0)) = m := by
    intro k
    have hsum : (∑ l : Fin (m + m), (if colors k l = 0 then (1 : ℤ) else 0)) +
        (∑ l : Fin (m + m), (if colors k l = 1 then (1 : ℤ) else 0)) = (m + m : ℕ) := by
      rw [← Finset.sum_add_distrib]
      simp [hfin2]
    rw [hrows0 k] at hsum
    push_cast at hsum
    linarith
  have hcols1 : ∀ l : Fin (m + m), (∑ k : Fin (m + m), (if colors k l = 1 then (1 : ℤ) else 0)) = m := by
    intro l
    have hsum : (∑ k : Fin (m + m), (if colors k l = 0 then (1 : ℤ) else 0)) +
        (∑ k : Fin (m + m), (if colors k l = 1 then (1 : ℤ) else 0)) = (m + m : ℕ) := by
      rw [← Finset.sum_add_distrib]
      simp [hfin2]
    rw [hcols0 l] at hsum
    push_cast at hsum
    linarith
  have heval : ∀ c : Fin 2,
      (∀ k : Fin (m + m), (∑ l : Fin (m + m), (if colors k l = c then (1 : ℤ) else 0)) = m) →
      (∀ l : Fin (m + m), (∑ k : Fin (m + m), (if colors k l = c then (1 : ℤ) else 0)) = m) →
      (∑ k : Fin (m + m), ∑ l : Fin (m + m), (if colors k l = c then nums k l else 0)) =
        ((m : ℤ) * ((m + m : ℕ) : ℤ) * ∑ k : Fin (m + m), (k : ℤ)) +
        ((m : ℤ) * ∑ l : Fin (m + m), ((l : ℤ) + 1)) := by
    intro c hr hc
    have hrewrite : ∀ k l : Fin (m + m),
        (if colors k l = c then nums k l else 0) =
          ((k : ℤ) * ((m + m : ℕ) : ℤ)) * (if colors k l = c then (1 : ℤ) else 0) +
          ((l : ℤ) + 1) * (if colors k l = c then (1 : ℤ) else 0) := by
      intro k l
      rw [hnums k l]
      split_ifs <;> ring
    have hsplit : (∑ k : Fin (m + m), ∑ l : Fin (m + m), (if colors k l = c then nums k l else 0)) =
        (∑ k : Fin (m + m), ∑ l : Fin (m + m),
          ((k : ℤ) * ((m + m : ℕ) : ℤ)) * (if colors k l = c then (1 : ℤ) else 0)) +
        (∑ k : Fin (m + m), ∑ l : Fin (m + m),
          ((l : ℤ) + 1) * (if colors k l = c then (1 : ℤ) else 0)) := by
      simp_rw [hrewrite, Finset.sum_add_distrib]
    rw [hsplit]
    congr 1
    · calc (∑ k : Fin (m + m), ∑ l : Fin (m + m),
              ((k : ℤ) * ((m + m : ℕ) : ℤ)) * (if colors k l = c then (1 : ℤ) else 0))
          = ∑ k : Fin (m + m), ((k : ℤ) * ((m + m : ℕ) : ℤ)) *
              (∑ l : Fin (m + m), (if colors k l = c then (1 : ℤ) else 0)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum]
        _ = ∑ k : Fin (m + m), ((k : ℤ) * ((m + m : ℕ) : ℤ)) * (m : ℤ) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hr k]
        _ = (m : ℤ) * ((m + m : ℕ) : ℤ) * ∑ k : Fin (m + m), (k : ℤ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_comm]
      calc (∑ l : Fin (m + m), ∑ k : Fin (m + m),
              ((l : ℤ) + 1) * (if colors k l = c then (1 : ℤ) else 0))
          = ∑ l : Fin (m + m), ((l : ℤ) + 1) *
              (∑ k : Fin (m + m), (if colors k l = c then (1 : ℤ) else 0)) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← Finset.mul_sum]
        _ = ∑ l : Fin (m + m), ((l : ℤ) + 1) * (m : ℤ) := by
            refine Finset.sum_congr rfl fun l _ => by rw [hc l]
        _ = (m : ℤ) * ∑ l : Fin (m + m), ((l : ℤ) + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
  rw [heval 0 hrows0 hcols0, heval 1 hrows1 hcols1]
