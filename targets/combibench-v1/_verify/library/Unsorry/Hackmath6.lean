import Mathlib

private lemma one_sub_half_ennreal :
    (1 : ENNReal) - ((1 / 2 : NNReal) : ENNReal) = ((1 / 2 : NNReal) : ENNReal) := by
  rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_sub (by norm_num : (1 / 2 : NNReal) ≤ 1)]
  norm_num

private lemma coe_three_fourths : ((3 / 4 : NNReal) : ENNReal) = 3 / 4 := by
  rw [ENNReal.coe_div (by norm_num)]
  simp

private lemma coe_one_half : ((1 / 2 : NNReal) : ENNReal) = 1 / 2 := by
  rw [ENNReal.coe_div (by norm_num)]
  simp

private lemma binomial_half_two_0 :
    PMF.binomial (1 / 2 : NNReal) (by norm_num) 2 0 = ((1 / 4 : NNReal) : ENNReal) := by
  rw [PMF.binomial_apply, one_sub_half_ennreal]
  rw [Fin.val_last, show ((0 : Fin 3) : ℕ) = 0 from rfl, show Nat.choose 2 0 = 1 from rfl]
  rw [← ENNReal.coe_natCast]
  norm_cast
  apply NNReal.eq
  push_cast
  norm_num

private lemma binomial_half_two_1 :
    PMF.binomial (1 / 2 : NNReal) (by norm_num) 2 1 = ((1 / 2 : NNReal) : ENNReal) := by
  rw [PMF.binomial_apply, one_sub_half_ennreal]
  rw [Fin.val_last, show ((1 : Fin 3) : ℕ) = 1 from rfl, show Nat.choose 2 1 = 2 from rfl]
  rw [← ENNReal.coe_natCast]
  norm_cast
  apply NNReal.eq
  push_cast
  norm_num

private lemma binomial_half_two_2 :
    PMF.binomial (1 / 2 : NNReal) (by norm_num) 2 2 = ((1 / 4 : NNReal) : ENNReal) := by
  rw [PMF.binomial_apply, one_sub_half_ennreal]
  rw [Fin.val_last, show ((2 : Fin 3) : ℕ) = 2 from rfl, show Nat.choose 2 2 = 1 from rfl]
  rw [← ENNReal.coe_natCast]
  norm_cast
  apply NNReal.eq
  push_cast
  norm_num

theorem hackmath_6 : PMF.binomial (1/2 : NNReal) (by norm_num) 2 1 +
    PMF.binomial (1/2 : NNReal) (by norm_num) 2 2 = ((3 / 4) : ENNReal ) ∧
    PMF.binomial (1/2 : NNReal) (by norm_num) 2 0 +
    PMF.binomial (1/2 : NNReal) (by norm_num) 2 1 = ((3 / 4) : ENNReal ) ∧
    PMF.binomial (1/2 : NNReal) (by norm_num) 2 1 = ((1 / 2) : ENNReal ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [binomial_half_two_1, binomial_half_two_2, ← ENNReal.coe_add, ← coe_three_fourths]
    congr 1
    apply NNReal.eq
    push_cast
    norm_num
  · rw [binomial_half_two_0, binomial_half_two_1, ← ENNReal.coe_add, ← coe_three_fourths]
    congr 1
    apply NNReal.eq
    push_cast
    norm_num
  · rw [binomial_half_two_1, coe_one_half]
