import Mathlib

open Nat Metric
open scoped InnerProductSpace

private def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.equiv 2 (Fin 3 → ℝ) |>.symm
    ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma inner_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma inner_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 u v⟫_ℝ = 0 := by
  rw [inner_fin3]
  simp [cross3]
  ring

private lemma inner_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, cross3 u v⟫_ℝ = 0 := by
  rw [inner_fin3]
  simp [cross3]
  ring

private lemma norm_sq_fin3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma cross3_eq_zero_iff_eq_or_neg {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h0 : cross3 u v = 0) : u = v ∨ u = -v := by
  have c0 : u 1 * v 2 - u 2 * v 1 = 0 := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h0
    simpa [cross3] using this
  have c1 : u 2 * v 0 - u 0 * v 2 = 0 := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h0
    simpa [cross3] using this
  have c2 : u 0 * v 1 - u 1 * v 0 = 0 := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h0
    simpa [cross3] using this
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := norm_sq_fin3 u; rw [hu] at this; linarith
  have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have := norm_sq_fin3 v; rw [hv] at this; linarith
  have hdot2 : (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 = 1 := by
    have hlag : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) =
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 +
        (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 := by
      ring
    rw [hu2, hv2, c0, c1, c2] at hlag
    linarith [show (0 : ℝ) ^ 2 = 0 by ring]
  have hpm : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 1 ∨ u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = -1 := by
    have : (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - 1) * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + 1) = 0 := by
      linarith [show (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - 1) *
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + 1) =
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 - 1 by ring]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hpm with hp | hm
  · left
    have hdiff : (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 = 0 := by
      linarith [show (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
        2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) by ring]
    have h0' : u 0 = v 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]))
    have h1' : u 1 = v 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]))
    have h2' : u 2 = v 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]))
    ext i
    fin_cases i
    · exact h0'
    · exact h1'
    · exact h2'
  · right
    have hsum : (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 + (u 2 + v 2) ^ 2 = 0 := by
      linarith [show (u 0 + v 0) ^ 2 + (u 1 + v 1) ^ 2 + (u 2 + v 2) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) + (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
        2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) by ring]
    have h0' : u 0 = -v 0 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]))
    have h1' : u 1 = -v 1 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]))
    have h2' : u 2 = -v 2 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]))
    ext i
    fin_cases i
    · exact h0'
    · exact h1'
    · exact h2'

theorem putnam_2002_a2 (unit_sphere : Set (EuclideanSpace ℝ (Fin 3)))
(hsphere : unit_sphere = sphere 0 1)
(hemi : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)))
(hhemi : hemi = fun V ↦ {P : EuclideanSpace ℝ (Fin 3) | ⟪P, V⟫_ℝ ≥ 0})
: (∀ (S : Set (EuclideanSpace ℝ (Fin 3))), S ⊆ unit_sphere ∧ S.encard = 5 → ∃ V : EuclideanSpace ℝ (Fin 3), V ≠ 0 ∧ (S ∩ hemi V).encard ≥ 4) := by
  classical
  subst hsphere hhemi
  intro S ⟨hS_sub, hS_card⟩
  have hS_fin : S.Finite := Set.finite_of_encard_eq_coe hS_card
  let T : Finset (EuclideanSpace ℝ (Fin 3)) := hS_fin.toFinset
  have hT_coe : (T : Set (EuclideanSpace ℝ (Fin 3))) = S := Set.Finite.coe_toFinset hS_fin
  have hT_card : T.card = 5 := by
    have : (T.card : ℕ∞) = 5 := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hT_coe, hS_card]
    exact_mod_cast this
  have hnorm : ∀ x ∈ T, ‖x‖ = 1 := by
    intro x hx
    have hxS : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := hS_sub (hT_coe ▸ hx)
    simpa [Metric.mem_sphere, dist_zero_right] using hxS
  have hpigeon : ∀ V : EuclideanSpace ℝ (Fin 3), V ≠ 0 →
      ∀ A : Finset (EuclideanSpace ℝ (Fin 3)), A ⊆ T → 2 ≤ A.card →
      (∀ x ∈ A, ⟪x, V⟫_ℝ = 0) →
      ∃ W : EuclideanSpace ℝ (Fin 3), W ≠ 0 ∧
        (S ∩ {P : EuclideanSpace ℝ (Fin 3) | ⟪P, W⟫_ℝ ≥ 0}).encard ≥ 4 := by
    intro V hV A hAT hAcard hA0
    let Tpos := T.filter (fun P => 0 ≤ ⟪P, V⟫_ℝ)
    let Tneg := T.filter (fun P => 0 ≤ ⟪P, -V⟫_ℝ)
    have hA_sub_pos : A ⊆ Tpos := fun x hx =>
      Finset.mem_filter.mpr ⟨hAT hx, by rw [hA0 x hx]⟩
    have hA_sub_neg : A ⊆ Tneg := fun x hx =>
      Finset.mem_filter.mpr ⟨hAT hx, by rw [inner_neg_right, hA0 x hx, neg_zero]⟩
    have hunion : Tpos ∪ Tneg = T := by
      ext x
      simp only [Tpos, Tneg, Finset.mem_union, Finset.mem_filter, inner_neg_right]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases le_total 0 ⟪x, V⟫_ℝ with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by linarith⟩
    have hA_sub_inter : A ⊆ Tpos ∩ Tneg := Finset.subset_inter hA_sub_pos hA_sub_neg
    have hsum_card : Tpos.card + Tneg.card = T.card + (Tpos ∩ Tneg).card := by
      rw [← Finset.card_union_add_card_inter, hunion]
    have hinter_ge : 2 ≤ (Tpos ∩ Tneg).card := le_trans hAcard (Finset.card_le_card hA_sub_inter)
    have hfour : 4 ≤ Tpos.card ∨ 4 ≤ Tneg.card := by omega
    rcases hfour with hpos | hneg
    · refine ⟨V, hV, ?_⟩
      have heq : S ∩ {P : EuclideanSpace ℝ (Fin 3) | ⟪P, V⟫_ℝ ≥ 0} = (Tpos : Set _) := by
        ext x; simp [← hT_coe, Tpos]
      rw [heq, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hpos
    · refine ⟨-V, neg_ne_zero.mpr hV, ?_⟩
      have heq : S ∩ {P : EuclideanSpace ℝ (Fin 3) | ⟪P, -V⟫_ℝ ≥ 0} = (Tneg : Set _) := by
        ext x; simp [← hT_coe, Tneg]
      rw [heq, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hneg
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp]; omega : 0 < (T.erase p).card)
  have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
  have hqT : q ∈ T := (Finset.mem_erase.mp hq).2
  by_cases hcross : cross3 p q = 0
  · obtain ⟨r, hr⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem hp]; omega :
        0 < ((T.erase p).erase q).card)
    have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
    have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have hrT : r ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
    have hq_neg : p = -q := by
      rcases cross3_eq_zero_iff_eq_or_neg (hnorm p hp) (hnorm q hqT) hcross with heq | hneg
      · exact absurd heq.symm hqp
      · exact hneg
    have hcross_pr : cross3 p r ≠ 0 := by
      intro h0
      rcases cross3_eq_zero_iff_eq_or_neg (hnorm p hp) (hnorm r hrT) h0 with heq | hneg
      · exact hrp heq.symm
      · apply hrq
        have : -q = -r := by rw [← hq_neg, hneg]
        exact (neg_inj.mp this).symm
    refine hpigeon (cross3 p r) hcross_pr {p, r} ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hrp.symm]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxp | hxr
      · rw [hxp]; exact inner_cross3_left p r
      · rw [hxr]; exact inner_cross3_right p r
  · refine hpigeon (cross3 p q) hcross {p, q} ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hqp.symm]
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxp | hxq
      · rw [hxp]; exact inner_cross3_left p q
      · rw [hxq]; exact inner_cross3_right p q
