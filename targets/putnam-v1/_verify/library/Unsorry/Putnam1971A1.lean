import Mathlib

open Set

theorem putnam_1971_a1 (S : Set (ℤ × ℤ × ℤ))
(hS : S.ncard = 9)
(L : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) → Set (ℝ × ℝ × ℝ))
(hL : L = fun ((a, b, c), (d, e, f)) =>
{(t*a + (1-t)*d, t*b + (1-t)*e, t*c + (1-t)*f) | t ∈ Ioo (0 : ℝ) 1})
: ∃ x y z : ℤ, ∃ P Q : ℤ × ℤ × ℤ, P ∈ S ∧ Q ∈ S ∧ P ≠ Q ∧ ((x : ℝ), (y : ℝ), (z : ℝ)) ∈ L (P, Q) := by
  subst hL
  have hSfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  let T : Finset (ℤ × ℤ × ℤ) := hSfin.toFinset
  have hTcard : T.card = 9 := by
    rw [← Set.ncard_eq_toFinset_card S hSfin, hS]
  let f : ℤ × ℤ × ℤ → Bool × Bool × Bool :=
    fun p => (decide (p.1 % 2 = 0), decide (p.2.1 % 2 = 0), decide (p.2.2 % 2 = 0))
  have hcard_lt : (Finset.univ : Finset (Bool × Bool × Bool)).card < T.card := by
    rw [hTcard]
    decide
  obtain ⟨P, hPT, Q, hQT, hPQ, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (f := f)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  have hPS : P ∈ S := hSfin.mem_toFinset.mp hPT
  have hQS : Q ∈ S := hSfin.mem_toFinset.mp hQT
  rcases P with ⟨a, b, c⟩
  rcases Q with ⟨d, e, f'⟩
  have h1 : decide (a % 2 = 0) = decide (d % 2 = 0) := congrArg Prod.fst hfeq
  have h2 : decide (b % 2 = 0) = decide (e % 2 = 0) := congrArg (fun p => p.2.1) hfeq
  have h3 : decide (c % 2 = 0) = decide (f' % 2 = 0) := congrArg (fun p => p.2.2) hfeq
  have ha : a % 2 = 0 ↔ d % 2 = 0 := by simpa using h1
  have hb : b % 2 = 0 ↔ e % 2 = 0 := by simpa using h2
  have hc : c % 2 = 0 ↔ f' % 2 = 0 := by simpa using h3
  have hx2 : 2 * ((a + d) / 2) = a + d := by omega
  have hy2 : 2 * ((b + e) / 2) = b + e := by omega
  have hz2 : 2 * ((c + f') / 2) = c + f' := by omega
  refine ⟨(a + d) / 2, (b + e) / 2, (c + f') / 2, (a, b, c), (d, e, f'), hPS, hQS, hPQ, ?_⟩
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hxr : (2 : ℝ) * (((a + d) / 2 : ℤ) : ℝ) = (a : ℝ) + (d : ℝ) := by exact_mod_cast hx2
  have hyr : (2 : ℝ) * (((b + e) / 2 : ℤ) : ℝ) = (b : ℝ) + (e : ℝ) := by exact_mod_cast hy2
  have hzr : (2 : ℝ) * (((c + f') / 2 : ℤ) : ℝ) = (c : ℝ) + (f' : ℝ) := by exact_mod_cast hz2
  ext <;> dsimp <;> linarith
