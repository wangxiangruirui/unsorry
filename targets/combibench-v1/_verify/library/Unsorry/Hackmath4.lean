import Mathlib

theorem hackmath_4 : IsLeast {n | ∀ f : Fin n → Fin 12, ∃ a b, a ≠ b ∧ f a = f b} ((13) : ℕ ) := by
  refine ⟨?_, ?_⟩
  · intro f
    exact Fintype.exists_ne_map_eq_of_card_lt f (by simp only [Fintype.card_fin]; decide)
  · intro n hn
    by_contra hlt
    push_neg at hlt
    let f : Fin n → Fin 12 := fun i => ⟨i.val, by omega⟩
    obtain ⟨a, b, hab, hfab⟩ := hn f
    have hval : (f a).val = (f b).val := congrArg Fin.val hfab
    exact hab (Fin.ext hval)
