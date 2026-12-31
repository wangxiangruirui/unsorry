import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_43 : IsGreatest { n : ℕ | 15 ^ n ∣ 942! } 233 := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hfac : 942! ≠ 0 := Nat.factorial_ne_zero 942
  have hlog3 : Nat.log 3 942 < 7 := Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
  have hlog5 : Nat.log 5 942 < 5 := Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
  have hIco3 : Finset.Ico (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6} := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hIco5 : Finset.Ico (1 : ℕ) 5 = {1, 2, 3, 4} := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hv3 : padicValNat 3 942! = 467 := by
    rw [padicValNat_factorial hlog3, hIco3]
    decide
  have hv5 : padicValNat 5 942! = 233 := by
    rw [padicValNat_factorial hlog5, hIco5]
    decide
  constructor
  · have h3 : 3 ^ 233 ∣ 942! := (padicValNat_dvd_iff_le hfac).mpr (by omega)
    have h5 : 5 ^ 233 ∣ 942! := (padicValNat_dvd_iff_le hfac).mpr (by omega)
    have hcop : Nat.Coprime (3 ^ 233) (5 ^ 233) := Nat.Coprime.pow 233 233 (by decide)
    show 15 ^ 233 ∣ 942!
    rw [show (15 : ℕ) = 3 * 5 from rfl, _root_.mul_pow]
    exact hcop.mul_dvd_of_dvd_of_dvd h3 h5
  · intro n hn
    have h5n : 5 ^ n ∣ 942! :=
      _root_.dvd_trans (_root_.pow_dvd_pow_of_dvd (by decide : 5 ∣ 15) n) hn
    have hle : n ≤ padicValNat 5 942! := (padicValNat_dvd_iff_le hfac).mp h5n
    omega
