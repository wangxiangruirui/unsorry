import Mathlib

open Topology Filter

private def tripleOdd {N : ℕ} (a b c : Fin N → ℤ) (r s t : ℤ) : Finset (Fin N) :=
  Finset.univ.filter (fun j => Odd (r * a j + s * b j + t * c j))

private lemma odd_count_seven (x y z : ℤ) (h : Odd x ∨ Odd y ∨ Odd z) :
    (if Odd x then (1 : ℕ) else 0) +
    (if Odd y then 1 else 0) +
    (if Odd z then 1 else 0) +
    (if Odd (x + y) then 1 else 0) +
    (if Odd (x + z) then 1 else 0) +
    (if Odd (y + z) then 1 else 0) +
    (if Odd (x + y + z) then 1 else 0) = 4 := by
  have hodd : ∀ u : ℤ, Odd u ↔ u % 2 = 1 := fun _ => Int.odd_iff
  simp only [hodd] at h ⊢
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
  have hxy : (x + y) % 2 = (x % 2 + y % 2) % 2 := Int.add_emod x y 2
  have hxz : (x + z) % 2 = (x % 2 + z % 2) % 2 := Int.add_emod x z 2
  have hyz : (y + z) % 2 = (y % 2 + z % 2) % 2 := Int.add_emod y z 2
  have hxyz : (x + y + z) % 2 = ((x % 2 + y % 2) % 2 + z % 2) % 2 := by
    rw [Int.add_emod (x + y) z 2, hxy]
  rw [hxy, hxz, hyz, hxyz]
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    (rw [hx, hy, hz] at h ⊢; first | (norm_num at h; done) | norm_num)

theorem putnam_2000_b1 (N : ℕ)
(a b c : Fin N → ℤ)
(_Nge1 : N ≥ 1)
(hodd : ∀ j : Fin N, Odd (a j) ∨ Odd (b j) ∨ Odd (c j))
: (∃ r s t : ℤ, {j : Fin N | Odd (r * a j + s * b j + t * c j)}.ncard ≥ (4 * N : ℝ) / 7) := by
  have hcard_eq : ∀ r s t : ℤ,
      ({j : Fin N | Odd (r * a j + s * b j + t * c j)} : Set (Fin N)).ncard =
        (tripleOdd a b c r s t).card := by
    intro r s t
    have heq : ({j : Fin N | Odd (r * a j + s * b j + t * c j)} : Set (Fin N)) =
        ↑(tripleOdd a b c r s t) := by
      ext j
      simp [tripleOdd]
    rw [heq, Set.ncard_coe_finset]
  let c1 := (tripleOdd a b c 1 0 0).card
  let c2 := (tripleOdd a b c 0 1 0).card
  let c3 := (tripleOdd a b c 0 0 1).card
  let c4 := (tripleOdd a b c 1 1 0).card
  let c5 := (tripleOdd a b c 1 0 1).card
  let c6 := (tripleOdd a b c 0 1 1).card
  let c7 := (tripleOdd a b c 1 1 1).card
  have hsum : c1 + c2 + c3 + c4 + c5 + c6 + c7 = 4 * N := by
    have hrew : ∀ r s t : ℤ, (tripleOdd a b c r s t).card =
        ∑ j : Fin N, if Odd (r * a j + s * b j + t * c j) then 1 else 0 := by
      intro r s t
      rw [tripleOdd, Finset.card_filter]
    simp only [c1, c2, c3, c4, c5, c6, c7, hrew, one_mul, zero_mul, add_zero, zero_add]
    simp only [← Finset.sum_add_distrib]
    have hall : ∀ j : Fin N,
        (if Odd (a j) then 1 else 0) +
        (if Odd (b j) then 1 else 0) +
        (if Odd (c j) then 1 else 0) +
        (if Odd (a j + b j) then 1 else 0) +
        (if Odd (a j + c j) then 1 else 0) +
        (if Odd (b j + c j) then 1 else 0) +
        (if Odd (a j + b j + c j) then 1 else 0) = 4 := fun j => odd_count_seven _ _ _ (hodd j)
    rw [Finset.sum_congr rfl (fun j _ => hall j)]
    simp [mul_comm]
  have hmax : 4 * N ≤ 7 * c1 ∨ 4 * N ≤ 7 * c2 ∨ 4 * N ≤ 7 * c3 ∨ 4 * N ≤ 7 * c4 ∨
      4 * N ≤ 7 * c5 ∨ 4 * N ≤ 7 * c6 ∨ 4 * N ≤ 7 * c7 := by omega
  have toGoal : ∀ r s t : ℤ, 4 * N ≤ 7 * (tripleOdd a b c r s t).card →
      ∃ r' s' t' : ℤ, ({j : Fin N | Odd (r' * a j + s' * b j + t' * c j)} : Set (Fin N)).ncard ≥
        (4 * N : ℝ) / 7 := by
    intro r s t hle
    refine ⟨r, s, t, ?_⟩
    rw [hcard_eq]
    have hr : (4 * N : ℝ) ≤ 7 * ((tripleOdd a b c r s t).card : ℝ) := by exact_mod_cast hle
    linarith
  rcases hmax with h | h | h | h | h | h | h
  · exact toGoal 1 0 0 h
  · exact toGoal 0 1 0 h
  · exact toGoal 0 0 1 h
  · exact toGoal 1 1 0 h
  · exact toGoal 1 0 1 h
  · exact toGoal 0 1 1 h
  · exact toGoal 1 1 1 h
