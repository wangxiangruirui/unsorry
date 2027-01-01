import Mathlib

open Metric Set EuclideanGeometry Filter Topology

theorem putnam_1970_b5 (ramp : ℤ → (ℝ → ℝ))
(ramp_def : ramp = fun (n : ℤ) => (fun (x : ℝ) => if x ≤ -n then (-n : ℝ) else (if -n < x ∧ x ≤ n then x else (n : ℝ))))
(F : ℝ → ℝ)
: Continuous F ↔ (∀ n : ℕ, Continuous ((ramp n) ∘ F)) := by
  subst ramp_def
  have hramp_eq : ∀ (n : ℕ) (x : ℝ),
      (if x ≤ -(n : ℤ) then (-(n : ℤ) : ℝ) else
        if -(n : ℤ) < x ∧ x ≤ (n : ℤ) then x else ((n : ℤ) : ℝ)) =
      max (-(n : ℝ)) (min (n : ℝ) x) := by
    intro n x
    have hnn : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [Int.cast_natCast]
    by_cases h1 : x ≤ -(n : ℝ)
    · rw [if_pos h1, min_eq_right (h1.trans hnn), max_eq_left h1]
    · rw [if_neg h1]
      push_neg at h1
      by_cases h2 : x ≤ (n : ℝ)
      · rw [if_pos ⟨h1, h2⟩, min_eq_right h2, max_eq_right h1.le]
      · rw [if_neg (fun h => h2 h.2)]
        push_neg at h2
        rw [min_eq_left h2.le, max_eq_right hnn]
  have hramp_cont : ∀ n : ℕ, Continuous (fun x : ℝ =>
      if x ≤ -(n : ℤ) then (-(n : ℤ) : ℝ) else
        if -(n : ℤ) < x ∧ x ≤ (n : ℤ) then x else ((n : ℤ) : ℝ)) := by
    intro n
    have hfun : (fun x : ℝ =>
        if x ≤ -(n : ℤ) then (-(n : ℤ) : ℝ) else
          if -(n : ℤ) < x ∧ x ≤ (n : ℤ) then x else ((n : ℤ) : ℝ)) =
        fun x : ℝ => max (-(n : ℝ)) (min (n : ℝ) x) := funext (hramp_eq n)
    rw [hfun]
    exact continuous_const.max (continuous_const.min continuous_id)
  constructor
  · intro hF n
    exact (hramp_cont n).comp hF
  · intro hcomp
    rw [continuous_iff_continuousAt]
    intro x0
    obtain ⟨n, hn⟩ := exists_nat_gt (|F x0| + 1)
    have hFx0_lt : |F x0| < (n : ℝ) := by linarith
    have hFx0_mem : F x0 ∈ Ioo (-(n : ℝ)) (n : ℝ) := abs_lt.mp hFx0_lt
    have hcont_at : ContinuousAt ((fun x : ℝ =>
        if x ≤ -(n : ℤ) then (-(n : ℤ) : ℝ) else
          if -(n : ℤ) < x ∧ x ≤ (n : ℤ) then x else ((n : ℤ) : ℝ)) ∘ F) x0 :=
      (hcomp n).continuousAt
    have hval0 : ((fun x : ℝ =>
        if x ≤ -(n : ℤ) then (-(n : ℤ) : ℝ) else
          if -(n : ℤ) < x ∧ x ≤ (n : ℤ) then x else ((n : ℤ) : ℝ)) ∘ F) x0 = F x0 := by
      dsimp only [Function.comp_apply]
      rw [hramp_eq n (F x0), min_eq_right hFx0_mem.2.le, max_eq_right hFx0_mem.1.le]
    have hnhds : ∀ᶠ x in 𝓝 x0,
        ((fun y : ℝ =>
          if y ≤ -(n : ℤ) then (-(n : ℤ) : ℝ) else
            if -(n : ℤ) < y ∧ y ≤ (n : ℤ) then y else ((n : ℤ) : ℝ)) ∘ F) x ∈
          Ioo (-(n : ℝ)) (n : ℝ) := by
      have hopen : Ioo (-(n : ℝ)) (n : ℝ) ∈ 𝓝 (((fun y : ℝ =>
          if y ≤ -(n : ℤ) then (-(n : ℤ) : ℝ) else
            if -(n : ℤ) < y ∧ y ≤ (n : ℤ) then y else ((n : ℤ) : ℝ)) ∘ F) x0) := by
        rw [hval0]
        exact isOpen_Ioo.mem_nhds hFx0_mem
      exact hcont_at.preimage_mem_nhds hopen
    have heq_ev : F =ᶠ[𝓝 x0] ((fun y : ℝ =>
        if y ≤ -(n : ℤ) then (-(n : ℤ) : ℝ) else
          if -(n : ℤ) < y ∧ y ≤ (n : ℤ) then y else ((n : ℤ) : ℝ)) ∘ F) := by
      filter_upwards [hnhds] with x hx
      dsimp only [Function.comp_apply] at hx ⊢
      rw [hramp_eq n (F x)] at hx ⊢
      have h1 : -(n : ℝ) < F x := by
        by_contra hle
        push_neg at hle
        have hnn : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [min_eq_right (hle.trans hnn), max_eq_left hle] at hx
        exact lt_irrefl _ hx.1
      have h2 : F x < (n : ℝ) := by
        by_contra hge
        push_neg at hge
        have hnn : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [min_eq_left hge, max_eq_right hnn] at hx
        exact lt_irrefl _ hx.2
      rw [min_eq_right h2.le, max_eq_right h1.le]
    exact hcont_at.congr heq_ev.symm
