import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_algebra_151 : Int.ceil (Real.sqrt 27) - Int.floor (Real.sqrt 26) = 1 := by
  have h5 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h6 : Real.sqrt 36 = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hceil : Int.ceil (Real.sqrt 27) = 6 := by
    rw [Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩
    · norm_num
      rw [← h5]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · norm_num
      rw [← h6]
      exact Real.sqrt_le_sqrt (by norm_num)
  have hfloor : Int.floor (Real.sqrt 26) = 5 := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · norm_num
      rw [← h5]
      exact Real.sqrt_le_sqrt (by norm_num)
    · norm_num
      rw [← h6]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [hceil, hfloor]
  norm_num
