import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_303 (S : Finset ℕ)
  (h₀ : ∀ n : ℕ, n ∈ S ↔ 2 ≤ n ∧ 171 ≡ 80 [MOD n] ∧ 468 ≡ 13 [MOD n]) : (∑ k ∈ S, k) = 111 := by
  have hS : S = {7, 13, 91} := by
    ext n
    rw [h₀ n]
    constructor
    · rintro ⟨hn2, h1, _⟩
      have h1' : 171 % n = 80 % n := h1
      have hdvd : n ∣ 91 := by
        refine ⟨171 / n - 80 / n, ?_⟩
        have hdiv1 := Nat.div_add_mod 171 n
        have hdiv2 := Nat.div_add_mod 80 n
        have hle : 80 / n ≤ 171 / n := Nat.div_le_div_right (by decide)
        have hsub : n * (171 / n - 80 / n) + n * (80 / n) = n * (171 / n) := by
          rw [← _root_.mul_add, Nat.sub_add_cancel hle]
        omega
      have hle91 : n ≤ 91 := Nat.le_of_dvd (by decide) hdvd
      have hmem : n ∈ (Finset.range 92).filter (fun d => 2 ≤ d ∧ d ∣ 91) := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hn2, hdvd⟩
      have hfilt : (Finset.range 92).filter (fun d => 2 ≤ d ∧ d ∣ 91) = {7, 13, 91} := by
        decide
      rwa [hfilt] at hmem
    · intro hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl <;> exact ⟨by decide, rfl, rfl⟩
  rw [hS]
  decide
