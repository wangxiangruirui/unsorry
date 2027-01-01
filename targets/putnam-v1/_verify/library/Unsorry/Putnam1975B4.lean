import Mathlib

open Polynomial Real Complex Matrix Filter Topology Multiset
abbrev putnam_1975_b4_solution : Prop := False

theorem putnam_1975_b4 (P : ℝ × ℝ → Prop)
(hP : P = fun (x, y) => x^2 + y^2 = 1)
: (∃ B ⊆ setOf P, IsClosed B ∧ ∀ x y : ℝ, P (x, y) → Xor' ((x, y) ∈ B) ((-x, -y) ∈ B)) ↔ putnam_1975_b4_solution := by
  subst hP
  simp only [putnam_1975_b4_solution, iff_false]
  rintro ⟨B, _, hBclosed, hxor⟩
  let γ : ℝ → ℝ × ℝ := fun t => (Real.cos t, Real.sin t)
  have hγ_cont : Continuous γ := Real.continuous_cos.prodMk Real.continuous_sin
  have hneg_cont : Continuous (fun p : ℝ × ℝ => (-p.1, -p.2)) :=
    continuous_fst.neg.prodMk continuous_snd.neg
  let U : Set ℝ := γ ⁻¹' B
  let V : Set ℝ := (fun t => (-Real.cos t, -Real.sin t)) ⁻¹' B
  have hU_closed : IsClosed U := hBclosed.preimage hγ_cont
  have hV_closed : IsClosed V := hBclosed.preimage (hneg_cont.comp hγ_cont)
  have hUV_union : U ∪ V = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true, U, V, γ]
    have hPt : (Real.cos t) ^ 2 + (Real.sin t) ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    rcases hxor (Real.cos t) (Real.sin t) hPt with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hUV_disj : U ∩ V = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and,
      U, V, γ]
    have hPt : (Real.cos t) ^ 2 + (Real.sin t) ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    intro h1 h2
    rcases hxor (Real.cos t) (Real.sin t) hPt with ⟨_, hn2⟩ | ⟨_, hn1⟩
    · exact hn2 h2
    · exact hn1 h1
  have hU_open : IsOpen U := by
    have hcompl : U = Vᶜ := by
      ext t
      constructor
      · intro ht htV
        have : t ∈ U ∩ V := ⟨ht, htV⟩
        rw [hUV_disj] at this
        exact this
      · intro htV
        have : t ∈ U ∪ V := by rw [hUV_union]; trivial
        exact this.resolve_right htV
    rw [hcompl]
    exact hV_closed.isOpen_compl
  have hclopen : IsClopen U := ⟨hU_closed, hU_open⟩
  have hU_ne : U.Nonempty := by
    have hP0 : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
    rcases hxor 1 0 hP0 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact ⟨0, by simpa [U, γ] using h1⟩
    · exact ⟨Real.pi, by simpa [U, γ] using h2⟩
  have hU_univ : U = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hU_ne.ne_empty
  have h0U : (0 : ℝ) ∈ U := by rw [hU_univ]; trivial
  have hpiU : Real.pi ∈ U := by rw [hU_univ]; trivial
  have h0B : ((1 : ℝ), (0 : ℝ)) ∈ B := by simpa [U, γ] using h0U
  have hpiB : ((-1 : ℝ), (0 : ℝ)) ∈ B := by simpa [U, γ] using hpiU
  have hP0 : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
  rcases hxor 1 0 hP0 with ⟨_, hn⟩ | ⟨_, hn⟩
  · exact hn (by simpa using hpiB)
  · exact hn h0B
