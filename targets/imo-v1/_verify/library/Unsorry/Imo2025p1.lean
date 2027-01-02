import Mathlib

open scoped Affine Finset
open Module
noncomputable def xAxis : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 1 = 0}
  smul_vsub_vadd_mem c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by simp_all
noncomputable def yAxis : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 0 = 0}
  smul_vsub_vadd_mem c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by simp_all
noncomputable def linexy0 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 0 + p 1 = 0}
  smul_vsub_vadd_mem c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Fin.isValue, vsub_eq_sub, vadd_eq_add, Set.mem_setOf_eq, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    suffices c * (p₁ 0 + p₁ 1 - (p₂ 0 + p₂ 1)) + (p₃ 0 + p₃ 1) = 0 by
      rw [← this]
      ring
    simp_all
def Sunny (s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
   ¬ s ∥ xAxis ∧ ¬ s ∥ yAxis ∧ ¬ s ∥ linexy0
def Imo2025p1.answer : (Set.Ici 3) → Set ℕ := fun _ => {0, 1, 3}
export Imo2025p1 (answer)

namespace Imo2025p1

private abbrev E := EuclideanSpace ℝ (Fin 2)

private lemma vec2_ext {u v : E} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private noncomputable def mkLine (α β γ : ℝ) : AffineSubspace ℝ E where
  carrier := {p | α * p 0 + β * p 1 = γ}
  smul_vsub_vadd_mem c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Fin.isValue, vsub_eq_sub, vadd_eq_add, Set.mem_setOf_eq, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hp₁ hp₂ hp₃ ⊢
    linear_combination c * hp₁ - c * hp₂ + hp₃

private lemma mem_mkLine {α β γ : ℝ} {p : E} :
    p ∈ mkLine α β γ ↔ α * p 0 + β * p 1 = γ := Iff.rfl

private lemma mkLine_nonempty {α β γ : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    ((mkLine α β γ : AffineSubspace ℝ E) : Set E).Nonempty := by
  rcases h with hα | hβ
  · refine ⟨!₂[γ / α, 0], ?_⟩
    rw [SetLike.mem_coe, mem_mkLine]
    simp [mul_div_cancel₀ γ hα]
  · refine ⟨!₂[0, γ / β], ?_⟩
    rw [SetLike.mem_coe, mem_mkLine]
    simp [mul_div_cancel₀ γ hβ]

private lemma mem_mkLine_direction {α β γ : ℝ} (h : α ≠ 0 ∨ β ≠ 0) {v : E} :
    v ∈ (mkLine α β γ).direction ↔ α * v 0 + β * v 1 = 0 := by
  rcases mkLine_nonempty (γ := γ) h with ⟨p₀, hp₀⟩
  rw [SetLike.mem_coe] at hp₀
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hp₀]
  simp only [mem_mkLine, vadd_eq_add, PiLp.add_apply] at hp₀ ⊢
  constructor <;> intro hv <;> linarith

private lemma mkLine_direction_eq_span {α β γ : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    (mkLine α β γ).direction = ℝ ∙ !₂[-β, α] := by
  ext v
  rw [mem_mkLine_direction h, Submodule.mem_span_singleton]
  constructor
  · intro hv
    rcases h with hα | hβ
    · refine ⟨v 1 / α, vec2_ext ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        field_simp [hα]
        linarith
      · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact div_mul_cancel₀ (v 1) hα
    · refine ⟨-v 0 / β, vec2_ext ?_ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        field_simp [hβ]
      · simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hβ]
        linarith
  · rintro ⟨t, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring

private lemma mkLine_finrank {α β γ : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    finrank ℝ (mkLine α β γ).direction = 1 := by
  rw [mkLine_direction_eq_span h]
  apply finrank_span_singleton
  intro h0
  have h00 : (!₂[-β, α] : E) 0 = 0 := by rw [h0]; simp
  have h01 : (!₂[-β, α] : E) 1 = 0 := by rw [h0]; simp
  simp at h00 h01
  rcases h with hα | hβ
  · exact hα h01
  · exact hβ h00

private lemma xAxis_eq_mkLine : xAxis = mkLine 0 1 0 := by
  ext p
  change p 1 = 0 ↔ 0 * p 0 + 1 * p 1 = 0
  simp

private lemma yAxis_eq_mkLine : yAxis = mkLine 1 0 0 := by
  ext p
  change p 0 = 0 ↔ 1 * p 0 + 0 * p 1 = 0
  simp

private lemma linexy0_eq_mkLine : linexy0 = mkLine 1 1 0 := by
  ext p
  change p 0 + p 1 = 0 ↔ 1 * p 0 + 1 * p 1 = 0
  simp

private lemma nonempty_of_finrank_one {l : AffineSubspace ℝ E}
    (hl : finrank ℝ l.direction = 1) : (l : Set E).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  have hbot : l = ⊥ := by
    ext p
    simp [← SetLike.mem_coe, hemp]
  rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hl
  omega

private lemma parallel_iff_direction_eq_of_finrank_one {l m : AffineSubspace ℝ E}
    (hl : finrank ℝ l.direction = 1) (hm : finrank ℝ m.direction = 1) :
    l ∥ m ↔ l.direction = m.direction := by
  have hln : l ≠ ⊥ := by
    intro h; rw [h, AffineSubspace.direction_bot, finrank_bot] at hl; omega
  have hmn : m ≠ ⊥ := by
    intro h; rw [h, AffineSubspace.direction_bot, finrank_bot] at hm; omega
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  simp [hln, hmn]

private lemma eq_of_le_of_finrank_one {l m : AffineSubspace ℝ E}
    (hl : finrank ℝ l.direction = 1) (hm : finrank ℝ m.direction = 1)
    (hle : l ≤ m) : l = m := by
  have hdir_le : l.direction ≤ m.direction := AffineSubspace.direction_le hle
  have hdir_eq : l.direction = m.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (hl.trans hm.symm)
  rcases nonempty_of_finrank_one hl with ⟨p, hp⟩
  rw [SetLike.mem_coe] at hp
  have hpm : p ∈ m := hle hp
  ext q
  constructor
  · exact fun hq => hle hq
  · intro hq
    have hv : q -ᵥ p ∈ m.direction := AffineSubspace.vsub_mem_direction hq hpm
    rw [← hdir_eq] at hv
    have := AffineSubspace.vadd_mem_of_mem_direction hv hp
    simpa [vsub_vadd] using this

private lemma mkLine_sunny_iff {α β γ : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    Sunny (mkLine α β γ) ↔ α ≠ 0 ∧ β ≠ 0 ∧ α ≠ β := by
  have hfr := mkLine_finrank (γ := γ) h
  have hfrx : finrank ℝ xAxis.direction = 1 := by
    rw [xAxis_eq_mkLine]; exact mkLine_finrank (Or.inr one_ne_zero)
  have hfry : finrank ℝ yAxis.direction = 1 := by
    rw [yAxis_eq_mkLine]; exact mkLine_finrank (Or.inl one_ne_zero)
  have hfrxy : finrank ℝ linexy0.direction = 1 := by
    rw [linexy0_eq_mkLine]; exact mkLine_finrank (Or.inl one_ne_zero)
  simp only [Sunny, parallel_iff_direction_eq_of_finrank_one hfr hfrx,
    parallel_iff_direction_eq_of_finrank_one hfr hfry,
    parallel_iff_direction_eq_of_finrank_one hfr hfrxy]
  have hx : (mkLine α β γ).direction = xAxis.direction ↔ α = 0 := by
    constructor
    · intro heq
      have hmem : (!₂[-β, α] : E) ∈ (mkLine α β γ).direction := by
        rw [mkLine_direction_eq_span h]; exact Submodule.mem_span_singleton_self _
      rw [heq, xAxis_eq_mkLine, mem_mkLine_direction (Or.inr one_ne_zero)] at hmem
      simpa using hmem
    · intro hα
      apply Submodule.eq_of_le_of_finrank_eq _ (hfr.trans hfrx.symm)
      rw [mkLine_direction_eq_span h, Submodule.span_singleton_le_iff_mem,
        xAxis_eq_mkLine, mem_mkLine_direction (Or.inr one_ne_zero)]
      simp [hα]
  have hy : (mkLine α β γ).direction = yAxis.direction ↔ β = 0 := by
    constructor
    · intro heq
      have hmem : (!₂[-β, α] : E) ∈ (mkLine α β γ).direction := by
        rw [mkLine_direction_eq_span h]; exact Submodule.mem_span_singleton_self _
      rw [heq, yAxis_eq_mkLine, mem_mkLine_direction (Or.inl one_ne_zero)] at hmem
      simpa using hmem
    · intro hβ
      apply Submodule.eq_of_le_of_finrank_eq _ (hfr.trans hfry.symm)
      rw [mkLine_direction_eq_span h, Submodule.span_singleton_le_iff_mem,
        yAxis_eq_mkLine, mem_mkLine_direction (Or.inl one_ne_zero)]
      simp [hβ]
  have hxy : (mkLine α β γ).direction = linexy0.direction ↔ α = β := by
    constructor
    · intro heq
      have hmem : (!₂[-β, α] : E) ∈ (mkLine α β γ).direction := by
        rw [mkLine_direction_eq_span h]; exact Submodule.mem_span_singleton_self _
      rw [heq, linexy0_eq_mkLine, mem_mkLine_direction (Or.inl one_ne_zero)] at hmem
      simp at hmem
      linarith
    · intro hαβ
      apply Submodule.eq_of_le_of_finrank_eq _ (hfr.trans hfrxy.symm)
      rw [mkLine_direction_eq_span h, Submodule.span_singleton_le_iff_mem,
        linexy0_eq_mkLine, mem_mkLine_direction (Or.inl one_ne_zero)]
      simp [hαβ]
  rw [hx, hy, hxy]

private lemma mkLine_ne_of_det {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℝ}
    (h1 : α₁ ≠ 0 ∨ β₁ ≠ 0) (h2 : α₂ ≠ 0 ∨ β₂ ≠ 0)
    (hdet : α₁ * β₂ ≠ α₂ * β₁) : mkLine α₁ β₁ γ₁ ≠ mkLine α₂ β₂ γ₂ := by
  intro heq
  have hmem : (!₂[-β₁, α₁] : E) ∈ (mkLine α₁ β₁ γ₁).direction := by
    rw [mkLine_direction_eq_span h1]; exact Submodule.mem_span_singleton_self _
  rw [heq, mem_mkLine_direction h2] at hmem
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hmem
  apply hdet
  linarith

private lemma line_param {l : AffineSubspace ℝ E} (hl : finrank ℝ l.direction = 1) :
    ∃ p₀ v : E, v ≠ 0 ∧ ∀ q : E, q ∈ l ↔ ∃ t : ℝ, q = t • v + p₀ := by
  rcases nonempty_of_finrank_one hl with ⟨p₀, hp₀⟩
  rw [SetLike.mem_coe] at hp₀
  have hne : l.direction ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hl; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨v, hv, hv0⟩
  have hspan : ℝ ∙ v = l.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hv0, hl]
  refine ⟨p₀, v, hv0, fun q => ?_⟩
  constructor
  · intro hq
    have hsub : q -ᵥ p₀ ∈ l.direction := AffineSubspace.vsub_mem_direction hq hp₀
    rw [← hspan, Submodule.mem_span_singleton] at hsub
    rcases hsub with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [vsub_eq_sub] at ht
    rw [ht, sub_add_cancel]
  · rintro ⟨t, rfl⟩
    have htv : t • v ∈ l.direction := by
      rw [← hspan]; exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self v)
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction htv hp₀

private lemma eq_mkLine_of_parallel_xAxis {l : AffineSubspace ℝ E}
    (hl : finrank ℝ l.direction = 1) (hpar : l ∥ xAxis) :
    ∃ c : ℝ, l = mkLine 0 1 c := by
  have hfrx : finrank ℝ xAxis.direction = 1 := by
    rw [xAxis_eq_mkLine]; exact mkLine_finrank (Or.inr one_ne_zero)
  have hdir : l.direction = xAxis.direction :=
    (parallel_iff_direction_eq_of_finrank_one hl hfrx).mp hpar
  rcases nonempty_of_finrank_one hl with ⟨p₀, hp₀⟩
  rw [SetLike.mem_coe] at hp₀
  refine ⟨p₀ 1, eq_of_le_of_finrank_one hl (mkLine_finrank (Or.inr one_ne_zero)) ?_⟩
  intro q hq
  have hv : q -ᵥ p₀ ∈ xAxis.direction := by
    rw [← hdir]; exact AffineSubspace.vsub_mem_direction hq hp₀
  rw [xAxis_eq_mkLine, mem_mkLine_direction (Or.inr one_ne_zero)] at hv
  simp only [vsub_eq_sub, PiLp.sub_apply, zero_mul, one_mul, zero_add] at hv
  rw [mem_mkLine]
  simp only [zero_mul, one_mul, zero_add]
  linarith

private lemma eq_mkLine_of_parallel_yAxis {l : AffineSubspace ℝ E}
    (hl : finrank ℝ l.direction = 1) (hpar : l ∥ yAxis) :
    ∃ c : ℝ, l = mkLine 1 0 c := by
  have hfry : finrank ℝ yAxis.direction = 1 := by
    rw [yAxis_eq_mkLine]; exact mkLine_finrank (Or.inl one_ne_zero)
  have hdir : l.direction = yAxis.direction :=
    (parallel_iff_direction_eq_of_finrank_one hl hfry).mp hpar
  rcases nonempty_of_finrank_one hl with ⟨p₀, hp₀⟩
  rw [SetLike.mem_coe] at hp₀
  refine ⟨p₀ 0, eq_of_le_of_finrank_one hl (mkLine_finrank (Or.inl one_ne_zero)) ?_⟩
  intro q hq
  have hv : q -ᵥ p₀ ∈ yAxis.direction := by
    rw [← hdir]; exact AffineSubspace.vsub_mem_direction hq hp₀
  rw [yAxis_eq_mkLine, mem_mkLine_direction (Or.inl one_ne_zero)] at hv
  simp only [vsub_eq_sub, PiLp.sub_apply, one_mul, zero_mul, add_zero] at hv
  rw [mem_mkLine]
  simp only [one_mul, zero_mul, add_zero]
  linarith

private lemma eq_mkLine_of_parallel_linexy0 {l : AffineSubspace ℝ E}
    (hl : finrank ℝ l.direction = 1) (hpar : l ∥ linexy0) :
    ∃ c : ℝ, l = mkLine 1 1 c := by
  have hfrxy : finrank ℝ linexy0.direction = 1 := by
    rw [linexy0_eq_mkLine]; exact mkLine_finrank (Or.inl one_ne_zero)
  have hdir : l.direction = linexy0.direction :=
    (parallel_iff_direction_eq_of_finrank_one hl hfrxy).mp hpar
  rcases nonempty_of_finrank_one hl with ⟨p₀, hp₀⟩
  rw [SetLike.mem_coe] at hp₀
  refine ⟨p₀ 0 + p₀ 1, eq_of_le_of_finrank_one hl (mkLine_finrank (Or.inl one_ne_zero)) ?_⟩
  intro q hq
  have hv : q -ᵥ p₀ ∈ linexy0.direction := by
    rw [← hdir]; exact AffineSubspace.vsub_mem_direction hq hp₀
  rw [linexy0_eq_mkLine, mem_mkLine_direction (Or.inl one_ne_zero)] at hv
  simp only [vsub_eq_sub, PiLp.sub_apply, one_mul] at hv
  rw [mem_mkLine]
  simp only [one_mul]
  linarith

private lemma sunny_ne_of_same_coord {l : AffineSubspace ℝ E}
    (hl : finrank ℝ l.direction = 1) (hs : Sunny l) {p q : E}
    (hp : p ∈ l) (hq : q ∈ l) (hne : p ≠ q)
    (hcoord : p 0 = q 0 ∨ p 1 = q 1 ∨ p 0 + p 1 = q 0 + q 1) : False := by
  have hv_mem : p -ᵥ q ∈ l.direction := AffineSubspace.vsub_mem_direction hp hq
  have hv_ne : p -ᵥ q ≠ 0 := vsub_ne_zero.mpr hne
  have hspan : ℝ ∙ (p -ᵥ q) = l.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hv_ne, hl]
  rcases hcoord with h0 | h1 | h01
  · apply hs.2.1
    have hfry : finrank ℝ yAxis.direction = 1 := by
      rw [yAxis_eq_mkLine]; exact mkLine_finrank (Or.inl one_ne_zero)
    rw [parallel_iff_direction_eq_of_finrank_one hl hfry]
    apply Submodule.eq_of_le_of_finrank_eq _ (hl.trans hfry.symm)
    rw [← hspan, Submodule.span_singleton_le_iff_mem, yAxis_eq_mkLine,
      mem_mkLine_direction (Or.inl one_ne_zero)]
    simp [vsub_eq_sub, h0]
  · apply hs.1
    have hfrx : finrank ℝ xAxis.direction = 1 := by
      rw [xAxis_eq_mkLine]; exact mkLine_finrank (Or.inr one_ne_zero)
    rw [parallel_iff_direction_eq_of_finrank_one hl hfrx]
    apply Submodule.eq_of_le_of_finrank_eq _ (hl.trans hfrx.symm)
    rw [← hspan, Submodule.span_singleton_le_iff_mem, xAxis_eq_mkLine,
      mem_mkLine_direction (Or.inr one_ne_zero)]
    simp [vsub_eq_sub, h1]
  · apply hs.2.2
    have hfrxy : finrank ℝ linexy0.direction = 1 := by
      rw [linexy0_eq_mkLine]; exact mkLine_finrank (Or.inl one_ne_zero)
    rw [parallel_iff_direction_eq_of_finrank_one hl hfrxy]
    apply Submodule.eq_of_le_of_finrank_eq _ (hl.trans hfrxy.symm)
    rw [← hspan, Submodule.span_singleton_le_iff_mem, linexy0_eq_mkLine,
      mem_mkLine_direction (Or.inl one_ne_zero)]
    simp only [vsub_eq_sub, PiLp.sub_apply, one_mul]
    linarith

private lemma not_two_sunny_cover {s₁ s₂ : AffineSubspace ℝ E}
    (hfr1 : finrank ℝ s₁.direction = 1) (hfr2 : finrank ℝ s₂.direction = 1)
    (hs1 : Sunny s₁) (hs2 : Sunny s₂)
    {P Q R : E}
    (hP : P ∈ s₁ ∨ P ∈ s₂) (hQ : Q ∈ s₁ ∨ Q ∈ s₂) (hR : R ∈ s₁ ∨ R ∈ s₂)
    (hPQ : P ≠ Q ∧ (P 0 = Q 0 ∨ P 1 = Q 1 ∨ P 0 + P 1 = Q 0 + Q 1))
    (hPR : P ≠ R ∧ (P 0 = R 0 ∨ P 1 = R 1 ∨ P 0 + P 1 = R 0 + R 1))
    (hQR : Q ≠ R ∧ (Q 0 = R 0 ∨ Q 1 = R 1 ∨ Q 0 + Q 1 = R 0 + R 1)) : False := by
  rcases hP with hP | hP <;> rcases hQ with hQ | hQ <;> rcases hR with hR | hR
  · exact sunny_ne_of_same_coord hfr1 hs1 hP hQ hPQ.1 hPQ.2
  · exact sunny_ne_of_same_coord hfr1 hs1 hP hQ hPQ.1 hPQ.2
  · exact sunny_ne_of_same_coord hfr1 hs1 hP hR hPR.1 hPR.2
  · exact sunny_ne_of_same_coord hfr2 hs2 hQ hR hQR.1 hQR.2
  · exact sunny_ne_of_same_coord hfr1 hs1 hQ hR hQR.1 hQR.2
  · exact sunny_ne_of_same_coord hfr2 hs2 hP hR hPR.1 hPR.2
  · exact sunny_ne_of_same_coord hfr2 hs2 hP hQ hPQ.1 hPQ.2
  · exact sunny_ne_of_same_coord hfr2 hs2 hP hQ hPQ.1 hPQ.2

private def ValidCover (n k : ℕ) : Prop :=
  ∃ lines : Finset (AffineSubspace ℝ E),
    have : DecidablePred Sunny := Classical.decPred _;
    #lines = n ∧ (∀ l ∈ lines, finrank ℝ l.direction = 1) ∧
    (∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ n + 1 → ∃ l ∈ lines, !₂[(a : ℝ), b] ∈ l) ∧
    #{l ∈ lines | Sunny l} = k

private lemma validCover_three {k : ℕ} (h : ValidCover 3 k) : k ∈ ({0, 1, 3} : Set ℕ) := by
  classical
  rcases h with ⟨lines, hcard, hfr, hcov, hsun⟩
  have hle3 : k ≤ 3 := by
    rw [← hsun, ← hcard]
    exact Finset.card_filter_le _ _
  have hne2 : k ≠ 2 := by
    intro hk2
    have hsun2 : #{l ∈ lines | Sunny l} = 2 := by
      convert hsun.trans hk2
    have hnsun1 : #{l ∈ lines | ¬ Sunny l} = 1 := by
      have hadd := Finset.card_filter_add_card_filter_not (s := lines) (p := Sunny)
      have hsun2' : #{l ∈ lines | Sunny l} = 2 := by convert hsun2
      rw [hsun2', hcard] at hadd
      have h1 := Nat.add_left_cancel (hadd.trans (show 3 = 2 + 1 by rfl))
      convert h1
    rcases Finset.card_eq_one.mp hnsun1 with ⟨l₀, hl₀⟩
    rcases Finset.card_eq_two.mp hsun2 with ⟨s₁, s₂, _, hs12⟩
    have hl₀_mem : l₀ ∈ lines := by
      have : l₀ ∈ lines.filter (fun l => ¬ Sunny l) := by rw [hl₀]; simp
      exact (Finset.mem_filter.mp this).1
    have hl₀_nsun : ¬ Sunny l₀ := by
      have : l₀ ∈ lines.filter (fun l => ¬ Sunny l) := by rw [hl₀]; simp
      exact (Finset.mem_filter.mp this).2
    have hs₁_mem : s₁ ∈ lines := by
      have : s₁ ∈ lines.filter Sunny := by rw [hs12]; simp
      exact (Finset.mem_filter.mp this).1
    have hs₁_sun : Sunny s₁ := by
      have : s₁ ∈ lines.filter Sunny := by rw [hs12]; simp
      exact (Finset.mem_filter.mp this).2
    have hs₂_mem : s₂ ∈ lines := by
      have : s₂ ∈ lines.filter Sunny := by rw [hs12]; simp
      exact (Finset.mem_filter.mp this).1
    have hs₂_sun : Sunny s₂ := by
      have : s₂ ∈ lines.filter Sunny := by rw [hs12]; simp
      exact (Finset.mem_filter.mp this).2
    have hcov3 : ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 4 →
        !₂[(a : ℝ), b] ∈ l₀ ∨ !₂[(a : ℝ), b] ∈ s₁ ∨ !₂[(a : ℝ), b] ∈ s₂ := by
      intro a b ha hb hab
      rcases hcov a b ha hb hab with ⟨l, hl, hmem⟩
      by_cases hsl : Sunny l
      · have : l ∈ lines.filter Sunny := Finset.mem_filter.mpr ⟨hl, hsl⟩
        rw [hs12, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact Or.inr (Or.inl hmem)
        · exact Or.inr (Or.inr hmem)
      · have : l ∈ lines.filter (fun l => ¬ Sunny l) := Finset.mem_filter.mpr ⟨hl, hsl⟩
        rw [hl₀, Finset.mem_singleton] at this
        subst this
        exact Or.inl hmem
    have hpt : ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 4 →
        !₂[(a : ℝ), b] ∉ l₀ → !₂[(a : ℝ), b] ∈ s₁ ∨ !₂[(a : ℝ), b] ∈ s₂ := by
      intro a b ha hb hab hnot
      rcases hcov3 a b ha hb hab with h | h
      · exact absurd h hnot
      · exact h
    have hpar : l₀ ∥ xAxis ∨ l₀ ∥ yAxis ∨ l₀ ∥ linexy0 := by
      simp only [Sunny, not_and_or, not_not] at hl₀_nsun
      exact hl₀_nsun
    have hfr0 := hfr l₀ hl₀_mem
    have hfr1 := hfr s₁ hs₁_mem
    have hfr2 := hfr s₂ hs₂_mem
    rcases hpar with hx | hy | hxy
    · rcases eq_mkLine_of_parallel_xAxis hfr0 hx with ⟨c, rfl⟩
      by_cases hc : c = 1
      · subst hc
        have hP := hpt 1 2 (by omega) (by omega) (by omega) (by simp [mem_mkLine])
        have hQ := hpt 2 2 (by omega) (by omega) (by omega) (by simp [mem_mkLine])
        have hR := hpt 1 3 (by omega) (by omega) (by omega) (by simp [mem_mkLine])
        exact not_two_sunny_cover hfr1 hfr2 hs₁_sun hs₂_sun hP hQ hR
          ⟨by intro h; have := congr_arg (fun p : E => p 0) h; simp at this, by simp⟩
          ⟨by intro h; have := congr_arg (fun p : E => p 1) h; simp at this, by simp⟩
          ⟨by intro h; have := congr_arg (fun p : E => p 0) h; simp at this, by norm_num⟩
      · have hP := hpt 1 1 (by omega) (by omega) (by omega) (by simp [mem_mkLine, Ne.symm hc])
        have hQ := hpt 2 1 (by omega) (by omega) (by omega) (by simp [mem_mkLine, Ne.symm hc])
        have hR := hpt 3 1 (by omega) (by omega) (by omega) (by simp [mem_mkLine, Ne.symm hc])
        exact not_two_sunny_cover hfr1 hfr2 hs₁_sun hs₂_sun hP hQ hR
          ⟨by intro h; have := congr_arg (fun p : E => p 0) h; simp at this, by simp⟩
          ⟨by intro h; have := congr_arg (fun p : E => p 0) h; simp at this, by simp⟩
          ⟨by intro h; have := congr_arg (fun p : E => p 0) h; simp at this, by simp⟩
    · rcases eq_mkLine_of_parallel_yAxis hfr0 hy with ⟨c, rfl⟩
      by_cases hc : c = 1
      · subst hc
        have hP := hpt 2 1 (by omega) (by omega) (by omega) (by simp [mem_mkLine])
        have hQ := hpt 3 1 (by omega) (by omega) (by omega) (by simp [mem_mkLine])
        have hR := hpt 2 2 (by omega) (by omega) (by omega) (by simp [mem_mkLine])
        exact not_two_sunny_cover hfr1 hfr2 hs₁_sun hs₂_sun hP hQ hR
          ⟨by intro h; have := congr_arg (fun p : E => p 0) h; simp at this, by simp⟩
          ⟨by intro h; have := congr_arg (fun p : E => p 1) h; simp at this, by simp⟩
          ⟨by intro h; have := congr_arg (fun p : E => p 0) h; simp at this, by norm_num⟩
      · have hP := hpt 1 1 (by omega) (by omega) (by omega) (by simp [mem_mkLine, Ne.symm hc])
        have hQ := hpt 1 2 (by omega) (by omega) (by omega) (by simp [mem_mkLine, Ne.symm hc])
        have hR := hpt 1 3 (by omega) (by omega) (by omega) (by simp [mem_mkLine, Ne.symm hc])
        exact not_two_sunny_cover hfr1 hfr2 hs₁_sun hs₂_sun hP hQ hR
          ⟨by intro h; have := congr_arg (fun p : E => p 1) h; simp at this, by simp⟩
          ⟨by intro h; have := congr_arg (fun p : E => p 1) h; simp at this, by simp⟩
          ⟨by intro h; have := congr_arg (fun p : E => p 1) h; simp at this, by simp⟩
    · rcases eq_mkLine_of_parallel_linexy0 hfr0 hxy with ⟨c, rfl⟩
      by_cases hc : c = 4
      · subst hc
        have hP := hpt 1 1 (by omega) (by omega) (by omega) (by simp [mem_mkLine]; norm_num)
        have hQ := hpt 2 1 (by omega) (by omega) (by omega) (by simp [mem_mkLine]; norm_num)
        have hR := hpt 1 2 (by omega) (by omega) (by omega) (by simp [mem_mkLine]; norm_num)
        exact not_two_sunny_cover hfr1 hfr2 hs₁_sun hs₂_sun hP hQ hR
          ⟨by intro h; have := congr_arg (fun p : E => p 0) h; simp at this, by simp⟩
          ⟨by intro h; have := congr_arg (fun p : E => p 1) h; simp at this, by simp⟩
          ⟨by intro h; have := congr_arg (fun p : E => p 0) h; simp at this, by norm_num⟩
      · have hP := hpt 1 3 (by omega) (by omega) (by omega) (by simp [mem_mkLine]; intro h; apply hc; linarith)
        have hQ := hpt 2 2 (by omega) (by omega) (by omega) (by simp [mem_mkLine]; intro h; apply hc; linarith)
        have hR := hpt 3 1 (by omega) (by omega) (by omega) (by simp [mem_mkLine]; intro h; apply hc; linarith)
        exact not_two_sunny_cover hfr1 hfr2 hs₁_sun hs₂_sun hP hQ hR
          ⟨by intro h; have := congr_arg (fun p : E => p 0) h; simp at this, by norm_num⟩
          ⟨by intro h; have := congr_arg (fun p : E => p 0) h; simp at this, by norm_num⟩
          ⟨by intro h; have := congr_arg (fun p : E => p 0) h; simp at this, by norm_num⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

private lemma line_eq_boundary_of_ordered {n : ℕ} {l : AffineSubspace ℝ E}
    (hl : finrank ℝ l.direction = 1)
    {p₀ v : E} (hparam : ∀ q : E, q ∈ l ↔ ∃ t : ℝ, q = t • v + p₀)
    {t₁ t₂ t₃ : ℝ} (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (hin1 : 1 ≤ (t₁ • v + p₀) 0 ∧ 1 ≤ (t₁ • v + p₀) 1 ∧
      (t₁ • v + p₀) 0 + (t₁ • v + p₀) 1 ≤ (n : ℝ) + 2)
    (hin3 : 1 ≤ (t₃ • v + p₀) 0 ∧ 1 ≤ (t₃ • v + p₀) 1 ∧
      (t₃ • v + p₀) 0 + (t₃ • v + p₀) 1 ≤ (n : ℝ) + 2)
    (hb2 : (t₂ • v + p₀) 0 = 1 ∨ (t₂ • v + p₀) 1 = 1 ∨
      (t₂ • v + p₀) 0 + (t₂ • v + p₀) 1 = (n : ℝ) + 2) :
    l = mkLine 0 1 1 ∨ l = mkLine 1 0 1 ∨ l = mkLine 1 1 ((n : ℝ) + 2) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hin1 hin3 hb2
  rcases hb2 with h0 | h1 | h01
  · right; left
    apply eq_of_le_of_finrank_one hl (mkLine_finrank (Or.inl one_ne_zero))
    intro q hq
    rcases (hparam q).mp hq with ⟨t, rfl⟩
    rw [mem_mkLine]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul, zero_mul, add_zero]
    have hv0 : v 0 = 0 := by nlinarith
    rw [hv0] at h0 ⊢
    linarith
  · left
    apply eq_of_le_of_finrank_one hl (mkLine_finrank (Or.inr one_ne_zero))
    intro q hq
    rcases (hparam q).mp hq with ⟨t, rfl⟩
    rw [mem_mkLine]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul, one_mul, zero_add]
    have hv1 : v 1 = 0 := by nlinarith
    rw [hv1] at h1 ⊢
    linarith
  · right; right
    apply eq_of_le_of_finrank_one hl (mkLine_finrank (Or.inl one_ne_zero))
    intro q hq
    rcases (hparam q).mp hq with ⟨t, rfl⟩
    rw [mem_mkLine]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
    have hv01 : v 0 + v 1 = 0 := by nlinarith
    linear_combination h01 + (t - t₂) * hv01

private lemma line_eq_boundary_of_three {n : ℕ} {l : AffineSubspace ℝ E}
    (hl : finrank ℝ l.direction = 1)
    {q₁ q₂ q₃ : E}
    (h1 : q₁ ∈ l) (h2 : q₂ ∈ l) (h3 : q₃ ∈ l)
    (hne12 : q₁ ≠ q₂) (hne13 : q₁ ≠ q₃) (hne23 : q₂ ≠ q₃)
    (hin1 : 1 ≤ q₁ 0 ∧ 1 ≤ q₁ 1 ∧ q₁ 0 + q₁ 1 ≤ (n : ℝ) + 2)
    (hin2 : 1 ≤ q₂ 0 ∧ 1 ≤ q₂ 1 ∧ q₂ 0 + q₂ 1 ≤ (n : ℝ) + 2)
    (hin3 : 1 ≤ q₃ 0 ∧ 1 ≤ q₃ 1 ∧ q₃ 0 + q₃ 1 ≤ (n : ℝ) + 2)
    (hb1 : q₁ 0 = 1 ∨ q₁ 1 = 1 ∨ q₁ 0 + q₁ 1 = (n : ℝ) + 2)
    (hb2 : q₂ 0 = 1 ∨ q₂ 1 = 1 ∨ q₂ 0 + q₂ 1 = (n : ℝ) + 2)
    (hb3 : q₃ 0 = 1 ∨ q₃ 1 = 1 ∨ q₃ 0 + q₃ 1 = (n : ℝ) + 2) :
    l = mkLine 0 1 1 ∨ l = mkLine 1 0 1 ∨ l = mkLine 1 1 ((n : ℝ) + 2) := by
  rcases line_param hl with ⟨p₀, v, _, hparam⟩
  rcases (hparam q₁).mp h1 with ⟨t₁, rfl⟩
  rcases (hparam q₂).mp h2 with ⟨t₂, rfl⟩
  rcases (hparam q₃).mp h3 with ⟨t₃, rfl⟩
  have ht12 : t₁ ≠ t₂ := fun h => hne12 (by rw [h])
  have ht13 : t₁ ≠ t₃ := fun h => hne13 (by rw [h])
  have ht23 : t₂ ≠ t₃ := fun h => hne23 (by rw [h])
  rcases lt_or_gt_of_ne ht12 with h12 | h21
  · rcases lt_or_gt_of_ne ht23 with h23 | h32
    · exact line_eq_boundary_of_ordered hl hparam h12 h23 hin1 hin3 hb2
    · rcases lt_or_gt_of_ne ht13 with h13 | h31
      · exact line_eq_boundary_of_ordered hl hparam h13 h32 hin1 hin2 hb3
      · exact line_eq_boundary_of_ordered hl hparam h31 h12 hin3 hin2 hb1
  · rcases lt_or_gt_of_ne ht13 with h13 | h31
    · exact line_eq_boundary_of_ordered hl hparam h21 h13 hin2 hin3 hb1
    · rcases lt_or_gt_of_ne ht23 with h23 | h32
      · exact line_eq_boundary_of_ordered hl hparam h23 h31 hin2 hin1 hb3
      · exact line_eq_boundary_of_ordered hl hparam h32 h21 hin3 hin1 hb2

private lemma exists_boundary_line {n : ℕ} (hn : 3 ≤ n)
    {lines : Finset (AffineSubspace ℝ E)}
    (hcard : #lines = n + 1)
    (hfr : ∀ l ∈ lines, finrank ℝ l.direction = 1)
    (hcov : ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ n + 2 → ∃ l ∈ lines, !₂[(a : ℝ), b] ∈ l) :
    mkLine 0 1 1 ∈ lines ∨ mkLine 1 0 1 ∈ lines ∨ mkLine 1 1 ((n : ℝ) + 2) ∈ lines := by
  classical
  by_contra hnone
  rcases not_or.mp hnone with ⟨hB, hLH⟩
  rcases not_or.mp hLH with ⟨hL, hH⟩
  let S1 : Finset (ℕ × ℕ) := (Finset.Icc 1 n).image (fun a => (a, 1))
  let S2 : Finset (ℕ × ℕ) := (Finset.Icc 2 (n + 1)).image (fun a => (a, n + 2 - a))
  let S3 : Finset (ℕ × ℕ) := (Finset.Icc 2 (n + 1)).image (fun b => (1, b))
  let bnd : Finset (ℕ × ℕ) := S1 ∪ S2 ∪ S3
  have hcard1 : #S1 = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Nat.card_Icc]
    omega
  have hcard2 : #S2 = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Nat.card_Icc]
    omega
  have hcard3 : #S3 = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Icc]
    omega
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, S2, Finset.mem_image, Finset.mem_Icc] at hp1 hp2
    rcases hp1 with ⟨a, ⟨_, ha2⟩, rfl⟩
    rcases hp2 with ⟨c, ⟨_, hc2⟩, heq⟩
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    omega
  have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    simp only [Finset.mem_union, S1, S2, S3, Finset.mem_image, Finset.mem_Icc] at hp12 hp3
    rcases hp3 with ⟨b, ⟨hb1, _⟩, rfl⟩
    rcases hp12 with ⟨a, _, heq⟩ | ⟨a, ⟨ha1, _⟩, heq⟩
    · have := (Prod.mk.inj heq).2; omega
    · have := (Prod.mk.inj heq).1; omega
  have hbnd_card : #bnd = 3 * n := by
    simp only [bnd]
    rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12,
      hcard1, hcard2, hcard3]
    omega
  have hbnd_prop : ∀ p ∈ bnd, 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ n + 2 ∧
      (p.1 = 1 ∨ p.2 = 1 ∨ p.1 + p.2 = n + 2) := by
    intro p hp
    simp only [bnd, Finset.mem_union, S1, S2, S3, Finset.mem_image, Finset.mem_Icc] at hp
    rcases hp with (⟨a, ⟨ha1, ha2⟩, rfl⟩ | ⟨a, ⟨ha1, ha2⟩, rfl⟩) | ⟨b, ⟨hb1, hb2⟩, rfl⟩ <;>
      refine ⟨by omega, by omega, by omega, by omega⟩
  have hsub : bnd ⊆ lines.biUnion (fun l => bnd.filter (fun p => !₂[(p.1 : ℝ), p.2] ∈ l)) := by
    intro p hp
    rcases hbnd_prop p hp with ⟨ha, hb, hab, _⟩
    rcases hcov p.1 p.2 ha hb hab with ⟨l, hl, hmem⟩
    exact Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_filter.mpr ⟨hp, hmem⟩⟩
  have hle2 : ∀ l ∈ lines, #(bnd.filter (fun p => !₂[(p.1 : ℝ), p.2] ∈ l)) ≤ 2 := by
    intro l hl
    by_contra hgt
    have h2lt : 2 < #(bnd.filter (fun p => !₂[(p.1 : ℝ), p.2] ∈ l)) := by omega
    rcases Finset.two_lt_card.mp h2lt with ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, hne12, hne13, hne23⟩
    rw [Finset.mem_filter] at hp₁ hp₂ hp₃
    have hmk_ne : ∀ u v : ℕ × ℕ, u ≠ v →
        (!₂[(u.1 : ℝ), (u.2 : ℝ)] : E) ≠ !₂[(v.1 : ℝ), (v.2 : ℝ)] := by
      intro u v huv heq
      apply huv
      have h0 : (u.1 : ℝ) = (v.1 : ℝ) := by
        simpa using congr_arg (fun q : E => q 0) heq
      have h1 : (u.2 : ℝ) = (v.2 : ℝ) := by
        simpa using congr_arg (fun q : E => q 1) heq
      exact Prod.ext (Nat.cast_injective h0) (Nat.cast_injective h1)
    have hreal_in : ∀ p ∈ bnd,
        (1 : ℝ) ≤ (!₂[(p.1 : ℝ), (p.2 : ℝ)] : E) 0 ∧
        (1 : ℝ) ≤ (!₂[(p.1 : ℝ), (p.2 : ℝ)] : E) 1 ∧
        (!₂[(p.1 : ℝ), (p.2 : ℝ)] : E) 0 + (!₂[(p.1 : ℝ), (p.2 : ℝ)] : E) 1 ≤ (n : ℝ) + 2 := by
      intro p hp
      rcases hbnd_prop p hp with ⟨ha, hb, hab, _⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine ⟨by exact_mod_cast ha, by exact_mod_cast hb, ?_⟩
      exact_mod_cast hab
    have hreal_b : ∀ p ∈ bnd,
        (!₂[(p.1 : ℝ), (p.2 : ℝ)] : E) 0 = 1 ∨
        (!₂[(p.1 : ℝ), (p.2 : ℝ)] : E) 1 = 1 ∨
        (!₂[(p.1 : ℝ), (p.2 : ℝ)] : E) 0 + (!₂[(p.1 : ℝ), (p.2 : ℝ)] : E) 1 = (n : ℝ) + 2 := by
      intro p hp
      rcases hbnd_prop p hp with ⟨_, _, _, hb⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases hb with h | h | h
      · left; exact_mod_cast h
      · right; left; exact_mod_cast h
      · right; right; exact_mod_cast h
    have heq := line_eq_boundary_of_three (hfr l hl) hp₁.2 hp₂.2 hp₃.2
      (hmk_ne _ _ hne12) (hmk_ne _ _ hne13) (hmk_ne _ _ hne23)
      (hreal_in _ hp₁.1) (hreal_in _ hp₂.1) (hreal_in _ hp₃.1)
      (hreal_b _ hp₁.1) (hreal_b _ hp₂.1) (hreal_b _ hp₃.1)
    rcases heq with rfl | rfl | rfl
    · exact hB hl
    · exact hL hl
    · exact hH hl
  have hcount : 3 * n ≤ 2 * (n + 1) := by
    calc 3 * n = #bnd := hbnd_card.symm
      _ ≤ #(lines.biUnion (fun l => bnd.filter (fun p => !₂[(p.1 : ℝ), p.2] ∈ l))) :=
        Finset.card_le_card hsub
      _ ≤ ∑ l ∈ lines, #(bnd.filter (fun p => !₂[(p.1 : ℝ), p.2] ∈ l)) :=
        Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ lines, 2 := Finset.sum_le_sum hle2
      _ = #lines * 2 := by simp
      _ = 2 * (n + 1) := by rw [hcard]; omega
  omega

private lemma map_constVAdd_direction (v : E) (l : AffineSubspace ℝ E) :
    (l.map (AffineEquiv.constVAdd ℝ E v).toAffineMap).direction = l.direction := by
  rw [AffineSubspace.map_direction]
  have hlin : (AffineEquiv.constVAdd ℝ E v).toAffineMap.linear = LinearMap.id := rfl
  rw [hlin, Submodule.map_id]

private lemma map_constVAdd_sunny (v : E) {l : AffineSubspace ℝ E}
    (hl : finrank ℝ l.direction = 1) :
    Sunny (l.map (AffineEquiv.constVAdd ℝ E v).toAffineMap) ↔ Sunny l := by
  have hfr : finrank ℝ (l.map (AffineEquiv.constVAdd ℝ E v).toAffineMap).direction = 1 := by
    rw [map_constVAdd_direction]; exact hl
  have hfrx : finrank ℝ xAxis.direction = 1 := by
    rw [xAxis_eq_mkLine]; exact mkLine_finrank (Or.inr one_ne_zero)
  have hfry : finrank ℝ yAxis.direction = 1 := by
    rw [yAxis_eq_mkLine]; exact mkLine_finrank (Or.inl one_ne_zero)
  have hfrxy : finrank ℝ linexy0.direction = 1 := by
    rw [linexy0_eq_mkLine]; exact mkLine_finrank (Or.inl one_ne_zero)
  simp only [Sunny, parallel_iff_direction_eq_of_finrank_one hfr hfrx,
    parallel_iff_direction_eq_of_finrank_one hfr hfry,
    parallel_iff_direction_eq_of_finrank_one hfr hfrxy,
    parallel_iff_direction_eq_of_finrank_one hl hfrx,
    parallel_iff_direction_eq_of_finrank_one hl hfry,
    parallel_iff_direction_eq_of_finrank_one hl hfrxy,
    map_constVAdd_direction]

private lemma map_constVAdd_injective (v : E) :
    Function.Injective (fun l : AffineSubspace ℝ E =>
      l.map (AffineEquiv.constVAdd ℝ E v).toAffineMap) := by
  intro l₁ l₂ heq
  have h := congr_arg (fun l : AffineSubspace ℝ E =>
    l.map (AffineEquiv.constVAdd ℝ E (-v)).toAffineMap) heq
  ext p
  have hm : ∀ l : AffineSubspace ℝ E,
      p ∈ l.map ((AffineEquiv.constVAdd ℝ E (-v)).toAffineMap.comp
        (AffineEquiv.constVAdd ℝ E v).toAffineMap) ↔ p ∈ l := by
    intro l
    rw [AffineSubspace.mem_map]
    constructor
    · rintro ⟨q, hq, hqp⟩
      have : q = p := by
        simpa [vadd_eq_add, add_assoc] using hqp
      rwa [← this]
    · intro hp
      exact ⟨p, hp, by simp [vadd_eq_add]⟩
  simp only [AffineSubspace.map_map] at h
  rw [← hm l₁, ← hm l₂, h]

private lemma validCover_step {n k : ℕ} (hn : 3 ≤ n) (h : ValidCover (n + 1) k) :
    ValidCover n k := by
  classical
  rcases h with ⟨lines, hcard, hfr, hcov, hsun⟩
  have hbd := exists_boundary_line hn hcard hfr hcov
  have h_erase : ∀ l₀ ∈ lines, ¬ Sunny l₀ →
      #(lines.erase l₀) = n ∧
      (∀ l ∈ lines.erase l₀, finrank ℝ l.direction = 1) ∧
      #((lines.erase l₀).filter Sunny) = k := by
    intro l₀ hl₀ hns
    refine ⟨?_, fun l hl => hfr l (Finset.mem_of_mem_erase hl), ?_⟩
    · rw [Finset.card_erase_of_mem hl₀, hcard]; omega
    · convert hsun using 1
      congr 1
      ext l
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · exact fun ⟨⟨_, hl⟩, hs⟩ => ⟨hl, hs⟩
      · intro ⟨hl, hs⟩
        exact ⟨⟨fun heq => hns (heq ▸ hs), hl⟩, hs⟩
  rcases hbd with hB | hL | hH
  · have hnsB : ¬ Sunny (mkLine 0 1 1) := by
      rw [mkLine_sunny_iff (Or.inr one_ne_zero)]; simp
    rcases h_erase _ hB hnsB with ⟨hcard', hfr', hsun'⟩
    let v : E := !₂[0, -1]
    let f : AffineSubspace ℝ E → AffineSubspace ℝ E :=
      fun l => l.map (AffineEquiv.constVAdd ℝ E v).toAffineMap
    refine ⟨(lines.erase (mkLine 0 1 1)).image f, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (map_constVAdd_injective v), hcard']
    · intro l hl
      rcases Finset.mem_image.mp hl with ⟨l', hl', rfl⟩
      rw [map_constVAdd_direction]
      exact hfr' l' hl'
    · intro a b ha hb hab
      rcases hcov a (b + 1) ha (by omega) (by omega) with ⟨l, hl, hmem⟩
      have hneB : l ≠ mkLine 0 1 1 := by
        intro heq; subst heq
        rw [mem_mkLine] at hmem
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          zero_mul, one_mul, zero_add, Nat.cast_add, Nat.cast_one] at hmem
        have : (b : ℝ) = 0 := by linarith
        have : b = 0 := Nat.cast_eq_zero.mp this
        omega
      refine ⟨f l, Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hneB, hl⟩), ?_⟩
      rw [AffineSubspace.mem_map]
      refine ⟨!₂[(a : ℝ), ((b + 1 : ℕ) : ℝ)], hmem, vec2_ext ?_ ?_⟩
      · simp [v, vadd_eq_add]
      · simp [v, vadd_eq_add]
    · have hfilt : ((lines.erase (mkLine 0 1 1)).image f).filter Sunny =
          ((lines.erase (mkLine 0 1 1)).filter Sunny).image f := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨l', hl', rfl⟩, hs⟩
          exact ⟨l', ⟨hl', (map_constVAdd_sunny v (hfr' l' hl')).mp hs⟩, rfl⟩
        · rintro ⟨l', ⟨hl', hs⟩, rfl⟩
          exact ⟨⟨l', hl', rfl⟩, (map_constVAdd_sunny v (hfr' l' hl')).mpr hs⟩
      convert (Finset.card_image_of_injective _ (map_constVAdd_injective v)).trans hsun' using 1
      rw [← hfilt]
  · have hnsL : ¬ Sunny (mkLine 1 0 1) := by
      rw [mkLine_sunny_iff (Or.inl one_ne_zero)]; simp
    rcases h_erase _ hL hnsL with ⟨hcard', hfr', hsun'⟩
    let v : E := !₂[-1, 0]
    let f : AffineSubspace ℝ E → AffineSubspace ℝ E :=
      fun l => l.map (AffineEquiv.constVAdd ℝ E v).toAffineMap
    refine ⟨(lines.erase (mkLine 1 0 1)).image f, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (map_constVAdd_injective v), hcard']
    · intro l hl
      rcases Finset.mem_image.mp hl with ⟨l', hl', rfl⟩
      rw [map_constVAdd_direction]
      exact hfr' l' hl'
    · intro a b ha hb hab
      rcases hcov (a + 1) b (by omega) hb (by omega) with ⟨l, hl, hmem⟩
      have hneL : l ≠ mkLine 1 0 1 := by
        intro heq; subst heq
        rw [mem_mkLine] at hmem
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_mul, zero_mul, add_zero, Nat.cast_add, Nat.cast_one] at hmem
        have : (a : ℝ) = 0 := by linarith
        have : a = 0 := Nat.cast_eq_zero.mp this
        omega
      refine ⟨f l, Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hneL, hl⟩), ?_⟩
      rw [AffineSubspace.mem_map]
      refine ⟨!₂[((a + 1 : ℕ) : ℝ), (b : ℝ)], hmem, vec2_ext ?_ ?_⟩
      · simp [v, vadd_eq_add]
      · simp [v, vadd_eq_add]
    · have hfilt : ((lines.erase (mkLine 1 0 1)).image f).filter Sunny =
          ((lines.erase (mkLine 1 0 1)).filter Sunny).image f := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨l', hl', rfl⟩, hs⟩
          exact ⟨l', ⟨hl', (map_constVAdd_sunny v (hfr' l' hl')).mp hs⟩, rfl⟩
        · rintro ⟨l', ⟨hl', hs⟩, rfl⟩
          exact ⟨⟨l', hl', rfl⟩, (map_constVAdd_sunny v (hfr' l' hl')).mpr hs⟩
      convert (Finset.card_image_of_injective _ (map_constVAdd_injective v)).trans hsun' using 1
      rw [← hfilt]
  · have hnsH : ¬ Sunny (mkLine 1 1 ((n : ℝ) + 2)) := by
      rw [mkLine_sunny_iff (Or.inl one_ne_zero)]; simp
    rcases h_erase _ hH hnsH with ⟨hcard', hfr', hsun'⟩
    refine ⟨lines.erase (mkLine 1 1 ((n : ℝ) + 2)), hcard', hfr', ?_, ?_⟩
    · intro a b ha hb hab
      rcases hcov a b ha hb (by omega) with ⟨l, hl, hmem⟩
      have hneH : l ≠ mkLine 1 1 ((n : ℝ) + 2) := by
        intro heq; subst heq
        rw [mem_mkLine] at hmem
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_mul] at hmem
        have : (a : ℝ) + (b : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hab
        linarith
      exact ⟨l, Finset.mem_erase.mpr ⟨hneH, hl⟩, hmem⟩
    · convert hsun' using 1

private lemma validCover_mem_answer {n k : ℕ} (hn : 3 ≤ n) (h : ValidCover n k) :
    k ∈ ({0, 1, 3} : Set ℕ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 2
    · subst hm
      exact validCover_three h
    · have hm3 : 3 ≤ m := by omega
      exact ih hm3 (validCover_step hm3 h)

private lemma mkLine_0_1_inj :
    Function.Injective (fun c : ℕ => mkLine 0 1 (c : ℝ)) := by
  intro c₁ c₂ heq
  dsimp only at heq
  have hmem : (!₂[0, (c₁ : ℝ)] : E) ∈ mkLine 0 1 (c₁ : ℝ) := by simp [mem_mkLine]
  rw [heq, mem_mkLine] at hmem
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, one_mul, zero_add] at hmem
  exact Nat.cast_injective hmem

private lemma mkLine_1_1_inj :
    Function.Injective (fun c : ℕ => mkLine 1 1 (c : ℝ)) := by
  intro c₁ c₂ heq
  dsimp only at heq
  have hmem : (!₂[(c₁ : ℝ), 0] : E) ∈ mkLine 1 1 (c₁ : ℝ) := by simp [mem_mkLine]
  rw [heq, mem_mkLine] at hmem
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_mul, add_zero] at hmem
  exact Nat.cast_injective hmem

private lemma validCover_zero {n : ℕ} (hn : 3 ≤ n) : ValidCover n 0 := by
  classical
  let lines := (Finset.Icc 1 n).image (fun c : ℕ => mkLine 0 1 (c : ℝ))
  refine ⟨lines, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ mkLine_0_1_inj, Nat.card_Icc]; omega
  · intro l hl
    rcases Finset.mem_image.mp hl with ⟨c, _, rfl⟩
    exact mkLine_finrank (Or.inr one_ne_zero)
  · intro a b ha hb hab
    refine ⟨mkLine 0 1 (b : ℝ), Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hb, by omega⟩), ?_⟩
    simp [mem_mkLine]
  · convert Finset.card_empty using 1
    congr 1
    rw [Finset.filter_eq_empty_iff]
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨c, _, rfl⟩
    rw [mkLine_sunny_iff (Or.inr one_ne_zero)]
    simp

private lemma validCover_one {n : ℕ} (hn : 3 ≤ n) : ValidCover n 1 := by
  classical
  let H := (Finset.Icc 5 (n + 1)).image (fun c : ℕ => mkLine 1 1 (c : ℝ))
  let L₁ := mkLine 1 (-1) 0
  let L₂ := mkLine 0 1 1
  let L₃ := mkLine 1 0 1
  let lines := insert L₁ (insert L₂ (insert L₃ H))
  have h1H : L₁ ∉ H := by
    intro h; rcases Finset.mem_image.mp h with ⟨c, _, hc⟩
    exact mkLine_ne_of_det (Or.inl one_ne_zero) (Or.inl one_ne_zero) (by norm_num) hc.symm
  have h2H : L₂ ∉ H := by
    intro h; rcases Finset.mem_image.mp h with ⟨c, _, hc⟩
    exact mkLine_ne_of_det (Or.inr one_ne_zero) (Or.inl one_ne_zero) (by norm_num) hc.symm
  have h3H : L₃ ∉ H := by
    intro h; rcases Finset.mem_image.mp h with ⟨c, _, hc⟩
    exact mkLine_ne_of_det (Or.inl one_ne_zero) (Or.inl one_ne_zero) (by norm_num) hc.symm
  have h12 : L₁ ≠ L₂ := mkLine_ne_of_det (Or.inl one_ne_zero) (Or.inr one_ne_zero) (by norm_num)
  have h13 : L₁ ≠ L₃ := mkLine_ne_of_det (Or.inl one_ne_zero) (Or.inl one_ne_zero) (by norm_num)
  have h23 : L₂ ≠ L₃ := mkLine_ne_of_det (Or.inr one_ne_zero) (Or.inl one_ne_zero) (by norm_num)
  have hcardH : #H = n - 3 := by
    rw [Finset.card_image_of_injective _ mkLine_1_1_inj, Nat.card_Icc]; omega
  refine ⟨lines, ?_, ?_, ?_, ?_⟩
  · simp only [lines]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h1H]),
      Finset.card_insert_of_notMem (by simp [h23, h2H]),
      Finset.card_insert_of_notMem h3H, hcardH]
    omega
  · intro l hl
    simp only [lines, Finset.mem_insert] at hl
    rcases hl with rfl | rfl | rfl | h
    · exact mkLine_finrank (Or.inl one_ne_zero)
    · exact mkLine_finrank (Or.inr one_ne_zero)
    · exact mkLine_finrank (Or.inl one_ne_zero)
    · rcases Finset.mem_image.mp h with ⟨c, _, rfl⟩
      exact mkLine_finrank (Or.inl one_ne_zero)
  · intro a b ha hb hab
    by_cases h5 : 5 ≤ a + b
    · refine ⟨mkLine 1 1 ((a + b : ℕ) : ℝ), ?_, ?_⟩
      · simp only [lines, Finset.mem_insert]
        right; right; right
        exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨h5, hab⟩)
      · simp [mem_mkLine]
    · by_cases hb1 : b = 1
      · refine ⟨L₂, by simp [lines], ?_⟩
        simp [L₂, mem_mkLine, hb1]
      · by_cases ha1 : a = 1
        · refine ⟨L₃, by simp [lines], ?_⟩
          simp [L₃, mem_mkLine, ha1]
        · have hab2 : a = 2 ∧ b = 2 := by omega
          refine ⟨L₁, by simp [lines], ?_⟩
          simp [L₁, mem_mkLine, hab2.1, hab2.2]
  · have hs1 : Sunny L₁ := (mkLine_sunny_iff (Or.inl one_ne_zero)).mpr (by norm_num)
    have hns2 : ¬ Sunny L₂ := by rw [mkLine_sunny_iff (Or.inr one_ne_zero)]; simp
    have hns3 : ¬ Sunny L₃ := by rw [mkLine_sunny_iff (Or.inl one_ne_zero)]; simp
    have hnsH : ∀ l ∈ H, ¬ Sunny l := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨c, _, rfl⟩
      rw [mkLine_sunny_iff (Or.inl one_ne_zero)]; simp
    have hfilt : lines.filter Sunny = {L₁} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_singleton, lines, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | rfl | rfl | h, hs⟩
        · rfl
        · exact absurd hs hns2
        · exact absurd hs hns3
        · exact absurd hs (hnsH l h)
      · rintro rfl
        exact ⟨Or.inl rfl, hs1⟩
    convert (show #{L₁} = 1 from Finset.card_singleton L₁) using 1
    rw [← hfilt]

private lemma validCover_three_sunny {n : ℕ} (hn : 3 ≤ n) : ValidCover n 3 := by
  classical
  let H := (Finset.Icc 5 (n + 1)).image (fun c : ℕ => mkLine 1 1 (c : ℝ))
  let L₁ := mkLine 1 (-1) 0
  let L₂ := mkLine 2 1 5
  let L₃ := mkLine 1 2 5
  let lines := insert L₁ (insert L₂ (insert L₃ H))
  have h1H : L₁ ∉ H := by
    intro h; rcases Finset.mem_image.mp h with ⟨c, _, hc⟩
    exact mkLine_ne_of_det (Or.inl one_ne_zero) (Or.inl one_ne_zero) (by norm_num) hc.symm
  have h2H : L₂ ∉ H := by
    intro h; rcases Finset.mem_image.mp h with ⟨c, _, hc⟩
    exact mkLine_ne_of_det (Or.inr one_ne_zero) (Or.inl one_ne_zero) (by norm_num) hc.symm
  have h3H : L₃ ∉ H := by
    intro h; rcases Finset.mem_image.mp h with ⟨c, _, hc⟩
    exact mkLine_ne_of_det (Or.inl one_ne_zero) (Or.inl one_ne_zero) (by norm_num) hc.symm
  have h12 : L₁ ≠ L₂ := mkLine_ne_of_det (Or.inl one_ne_zero) (Or.inr one_ne_zero) (by norm_num)
  have h13 : L₁ ≠ L₃ := mkLine_ne_of_det (Or.inl one_ne_zero) (Or.inl one_ne_zero) (by norm_num)
  have h23 : L₂ ≠ L₃ := mkLine_ne_of_det (Or.inr one_ne_zero) (Or.inl one_ne_zero) (by norm_num)
  have hcardH : #H = n - 3 := by
    rw [Finset.card_image_of_injective _ mkLine_1_1_inj, Nat.card_Icc]; omega
  refine ⟨lines, ?_, ?_, ?_, ?_⟩
  · simp only [lines]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h1H]),
      Finset.card_insert_of_notMem (by simp [h23, h2H]),
      Finset.card_insert_of_notMem h3H, hcardH]
    omega
  · intro l hl
    simp only [lines, Finset.mem_insert] at hl
    rcases hl with rfl | rfl | rfl | h
    · exact mkLine_finrank (Or.inl one_ne_zero)
    · exact mkLine_finrank (Or.inr one_ne_zero)
    · exact mkLine_finrank (Or.inl one_ne_zero)
    · rcases Finset.mem_image.mp h with ⟨c, _, rfl⟩
      exact mkLine_finrank (Or.inl one_ne_zero)
  · intro a b ha hb hab
    by_cases h5 : 5 ≤ a + b
    · refine ⟨mkLine 1 1 ((a + b : ℕ) : ℝ), ?_, ?_⟩
      · simp only [lines, Finset.mem_insert]
        right; right; right
        exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨h5, hab⟩)
      · simp [mem_mkLine]
    · have hcases : (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
          (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨L₁, by simp [lines], by simp [L₁, mem_mkLine]⟩
      · exact ⟨L₁, by simp [lines], by simp [L₁, mem_mkLine]⟩
      · exact ⟨L₂, by simp [lines], by simp [L₂, mem_mkLine]; norm_num⟩
      · exact ⟨L₂, by simp [lines], by simp [L₂, mem_mkLine]; norm_num⟩
      · exact ⟨L₃, by simp [lines], by simp [L₃, mem_mkLine]; norm_num⟩
      · exact ⟨L₃, by simp [lines], by simp [L₃, mem_mkLine]; norm_num⟩
  · have hs1 : Sunny L₁ := (mkLine_sunny_iff (Or.inl one_ne_zero)).mpr (by norm_num)
    have hs2 : Sunny L₂ := (mkLine_sunny_iff (Or.inr one_ne_zero)).mpr (by norm_num)
    have hs3 : Sunny L₃ := (mkLine_sunny_iff (Or.inl one_ne_zero)).mpr (by norm_num)
    have hnsH : ∀ l ∈ H, ¬ Sunny l := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨c, _, rfl⟩
      rw [mkLine_sunny_iff (Or.inl one_ne_zero)]; simp
    have hfilt : lines.filter Sunny = {L₁, L₂, L₃} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, lines]
      constructor
      · rintro ⟨rfl | rfl | rfl | h, hs⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hs (hnsH l h)
      · rintro (rfl | rfl | rfl)
        · exact ⟨Or.inl rfl, hs1⟩
        · exact ⟨Or.inr (Or.inl rfl), hs2⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hs3⟩
    have hcard3 : #({L₁, L₂, L₃} : Finset (AffineSubspace ℝ E)) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    convert hcard3 using 1
    rw [← hfilt]

end Imo2025p1

theorem imo2025p1 (n : Set.Ici 3) :
    {k | ∃ lines : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      have : DecidablePred Sunny := Classical.decPred _;
      #lines = n ∧ (∀ l ∈ lines, finrank ℝ l.direction = 1) ∧
      (∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ (n : ℕ) + 1 → ∃ l ∈ lines, !₂[(a : ℝ), b] ∈ l) ∧
      #{l ∈ lines | Sunny l} = k} = answer n := by
  ext k
  have hn : 3 ≤ (n : ℕ) := n.2
  constructor
  · intro hk
    exact Imo2025p1.validCover_mem_answer hn hk
  · intro hk
    simp only [Imo2025p1.answer, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl
    · exact Imo2025p1.validCover_zero hn
    · exact Imo2025p1.validCover_one hn
    · exact Imo2025p1.validCover_three_sunny hn
