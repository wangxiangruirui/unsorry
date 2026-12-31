import Mathlib

open MvPolynomial Real Nat
abbrev putnam_1987_b1_solution : ℝ := 1

theorem putnam_1987_b1 : (∫ x in (2)..4, sqrt (log (9 - x)) / (sqrt (log (9 - x)) + sqrt (log (x + 3))) = putnam_1987_b1_solution) := by
  let f : ℝ → ℝ := fun x => sqrt (log (9 - x)) / (sqrt (log (9 - x)) + sqrt (log (x + 3)))
  change ∫ x in (2 : ℝ)..4, f x = 1
  have hden_pos : ∀ x ∈ Set.Icc (2 : ℝ) 4,
      0 < sqrt (log (9 - x)) + sqrt (log (x + 3)) := by
    intro x hx
    have h1 : 0 < log (9 - x) := Real.log_pos (by linarith [hx.2])
    have h2 : 0 < log (x + 3) := Real.log_pos (by linarith [hx.1])
    exact _root_.add_pos (Real.sqrt_pos.mpr h1) (Real.sqrt_pos.mpr h2)
  have hf_cont : ContinuousOn f (Set.Icc (2 : ℝ) 4) := by
    have hc1 : ContinuousOn (fun x : ℝ => sqrt (log (9 - x))) (Set.Icc (2 : ℝ) 4) :=
      Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).log (fun x hx => by simp only [id_eq]; linarith [hx.2]))
    have hc2 : ContinuousOn (fun x : ℝ => sqrt (log (x + 3))) (Set.Icc (2 : ℝ) 4) :=
      Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_id.add continuousOn_const).log (fun x hx => by simp only [id_eq]; linarith [hx.1]))
    exact hc1.div (hc1.add hc2) (fun x hx => (hden_pos x hx).ne')
  have hmap : Set.MapsTo (fun x : ℝ => 6 - x) (Set.Icc (2 : ℝ) 4) (Set.Icc (2 : ℝ) 4) := by
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hg_cont : ContinuousOn (fun x => f (6 - x)) (Set.Icc (2 : ℝ) 4) :=
    hf_cont.comp (continuousOn_const.sub continuousOn_id) hmap
  have hf_int : IntervalIntegrable f MeasureTheory.volume 2 4 :=
    hf_cont.intervalIntegrable_of_Icc (by norm_num)
  have hg_int : IntervalIntegrable (fun x => f (6 - x)) MeasureTheory.volume 2 4 :=
    hg_cont.intervalIntegrable_of_Icc (by norm_num)
  have hsym : ∫ x in (2 : ℝ)..4, f (6 - x) = ∫ x in (2 : ℝ)..4, f x := by
    rw [intervalIntegral.integral_comp_sub_left f 6,
      show (6 : ℝ) - 4 = 2 by norm_num, show (6 : ℝ) - 2 = 4 by norm_num]
  have hsum : ∀ x ∈ Set.uIcc (2 : ℝ) 4, f x + f (6 - x) = 1 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] at hx
    have hpos : 0 < sqrt (log (9 - x)) + sqrt (log (x + 3)) := hden_pos x hx
    dsimp only [f]
    rw [show (9 : ℝ) - (6 - x) = x + 3 by ring, show (6 - x : ℝ) + 3 = 9 - x by ring]
    rw [_root_.add_comm (sqrt (log (x + 3))) (sqrt (log (9 - x))), ← _root_.add_div,
      _root_.div_self hpos.ne']
  have htotal : (∫ x in (2 : ℝ)..4, f x) + (∫ x in (2 : ℝ)..4, f (6 - x)) = 2 := by
    rw [← intervalIntegral.integral_add hf_int hg_int]
    rw [intervalIntegral.integral_congr hsum]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  linarith
