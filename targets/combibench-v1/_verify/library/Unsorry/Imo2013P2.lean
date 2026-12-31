import Mathlib

structure Colombian_config : Type where
  (R B : Finset (ℝ × ℝ))
  (hR : R.card = 2013)
  (hB : B.card = 2014)
  (hC : R ∩ B = ∅)
  (h_no_collinear : ∀ p ∈ R ∪ B, ∀ q ∈ R ∪ B, ∀ r ∈ R ∪ B, p ≠ q → p ≠ r → q ≠ r →
    ¬ ∃ t : ℝ, t ≠ 0 ∧ t * (q.1 - p.1) = (r.1 - p.1) ∧ t * (q.2 - p.2) = (r.2 - p.2))
def Good_arrange (C : Colombian_config) (L : Finset (ℝ × ℝ × ℝ)) : Prop :=
  (∀ l ∈ L, l.1 ≠ 0 ∨ l.2.1 ≠ 0) ∧
  (∀ p ∈ C.R ∪ C.B, ∀ l ∈ L, l.1 * p.1 + l.2.1 * p.2 + l.2.2 ≠ 0) ∧
    ¬ (∃ q ∈ C.R, ∃ p ∈ C.B, ∀ l ∈ L,
      Real.sign (l.1 * p.1 + l.2.1 * p.2 + l.2.2) = Real.sign (l.1 * q.1 + l.2.1 * q.2 + l.2.2))

namespace Imo2013P2Proof

private def evalLine (l : ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  l.1 * p.1 + l.2.1 * p.2 + l.2.2

private lemma sign_ne_of_mul_neg {x y : ℝ} (h : x * y < 0) : Real.sign x ≠ Real.sign y := by
  intro heq
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hy : 0 < y := by nlinarith
    rw [Real.sign_of_neg hx, Real.sign_of_pos hy] at heq
    norm_num at heq
  · simp at h
  · have hy : y < 0 := by nlinarith
    rw [Real.sign_of_pos hx, Real.sign_of_neg hy] at heq
    norm_num at heq

private lemma mul_neg_of_sign_ne {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : Real.sign x ≠ Real.sign y) : x * y < 0 := by
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · exfalso; apply hne; rw [Real.sign_of_neg hx', Real.sign_of_neg hy']
  · exact mul_neg_of_neg_of_pos hx' hy'
  · exact mul_neg_of_pos_of_neg hx' hy'
  · exfalso; apply hne; rw [Real.sign_of_pos hx', Real.sign_of_pos hy']

-- Part 1: Lower bound (k ≥ 2013) via points on the parabola (t, t^2).
private def parab (i : ℕ) : ℝ × ℝ := ((i : ℝ), (i : ℝ) ^ 2)

private lemma parab_injective : Function.Injective parab := by
  intro i j h
  have h1 : (i : ℝ) = (j : ℝ) := congrArg Prod.fst h
  exact Nat.cast_injective h1

private noncomputable def parabConfig : Colombian_config where
  R := (Finset.range 2013).image (fun i => parab (2 * i + 1))
  B := (Finset.range 2014).image (fun i => parab (2 * i))
  hR := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range 2013
    · intro i j h
      have hij := parab_injective h
      omega
  hB := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range 2014
    · intro i j h
      have hij := parab_injective h
      omega
  hC := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with ⟨⟨i, _, rfl⟩, ⟨j, _, hj⟩⟩
    have hij := parab_injective hj
    omega
  h_no_collinear := by
    have hparab : ∀ p ∈ (Finset.range 2013).image (fun i => parab (2 * i + 1)) ∪
        (Finset.range 2014).image (fun i => parab (2 * i)), p.2 = p.1 ^ 2 := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_image] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    intro p hp q hq r hr hpq hpr hqr ⟨t, _, ht1, ht2⟩
    have hp2 : p.2 = p.1 ^ 2 := hparab p hp
    have hq2 : q.2 = q.1 ^ 2 := hparab q hq
    have hr2 : r.2 = r.1 ^ 2 := hparab r hr
    have hne_pr : r.1 ≠ p.1 := by
      intro h
      apply hpr
      ext
      · exact h.symm
      · rw [hp2, hr2, h]
    have hne_qr : r.1 ≠ q.1 := by
      intro h
      apply hqr
      ext
      · exact h.symm
      · rw [hq2, hr2, h]
    have hmul : (r.1 - p.1) * (q.1 + p.1) = (r.1 - p.1) * (r.1 + p.1) := by
      calc (r.1 - p.1) * (q.1 + p.1)
          = t * (q.1 - p.1) * (q.1 + p.1) := by rw [ht1]
        _ = t * (q.1 ^ 2 - p.1 ^ 2) := by ring
        _ = t * (q.2 - p.2) := by rw [hp2, hq2]
        _ = r.2 - p.2 := ht2
        _ = r.1 ^ 2 - p.1 ^ 2 := by rw [hp2, hr2]
        _ = (r.1 - p.1) * (r.1 + p.1) := by ring
    have hcancel := mul_left_cancel₀ (sub_ne_zero.2 hne_pr) hmul
    apply hne_qr
    linarith

private lemma parab_mem_union (i : ℕ) (hi : i ≤ 4026) :
    parab i ∈ parabConfig.R ∪ parabConfig.B := by
  simp only [parabConfig, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  by_cases hev : i % 2 = 0
  · right
    refine ⟨i / 2, by omega, ?_⟩
    congr 1; omega
  · left
    refine ⟨i / 2, by omega, ?_⟩
    congr 1; omega

private lemma quad_convex_neg {a b c u v w : ℝ} (hb : 0 < b) (huv : u < v) (hvw : v < w)
    (hu : a * u + b * u ^ 2 + c < 0) (hw : a * w + b * w ^ 2 + c < 0) :
    a * v + b * v ^ 2 + c < 0 := by
  have hid :
      (w - v) * (a * u + b * u ^ 2 + c) + (v - u) * (a * w + b * w ^ 2 + c) -
      (w - u) * (a * v + b * v ^ 2 + c) = b * (w - u) * (v - u) * (w - v) := by
    ring
  have hpos : 0 < b * (w - u) * (v - u) * (w - v) := by
    have h1 : 0 < w - u := by linarith
    have h2 : 0 < v - u := by linarith
    have h3 : 0 < w - v := by linarith
    positivity
  have hneg1 : (w - v) * (a * u + b * u ^ 2 + c) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hu
  have hneg2 : (v - u) * (a * w + b * w ^ 2 + c) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hw
  have hneg3 : (w - u) * (a * v + b * v ^ 2 + c) < 0 := by linarith
  nlinarith

private lemma no_three_quad_sign_changes {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    {i₁ i₂ i₃ : ℕ} (h12 : i₁ < i₂) (h23 : i₂ < i₃)
    (h1 : (a * (i₁ : ℝ) + b * (i₁ : ℝ) ^ 2 + c) *
          (a * ((i₁ + 1 : ℕ) : ℝ) + b * ((i₁ + 1 : ℕ) : ℝ) ^ 2 + c) < 0)
    (h2 : (a * (i₂ : ℝ) + b * (i₂ : ℝ) ^ 2 + c) *
          (a * ((i₂ + 1 : ℕ) : ℝ) + b * ((i₂ + 1 : ℕ) : ℝ) ^ 2 + c) < 0)
    (h3 : (a * (i₃ : ℝ) + b * (i₃ : ℝ) ^ 2 + c) *
          (a * ((i₃ + 1 : ℕ) : ℝ) + b * ((i₃ + 1 : ℕ) : ℝ) ^ 2 + c) < 0) : False := by
  let f : ℝ → ℝ := fun x => a * x + b * x ^ 2 + c
  have haux : ∀ (a' b' c' : ℝ), 0 < b' →
      ∀ (x₁ y₁ x₂ y₂ : ℝ), x₁ < y₁ → y₁ ≤ x₂ → x₂ < y₂ →
      (a' * x₁ + b' * x₁ ^ 2 + c') < 0 →
      0 < (a' * y₁ + b' * y₁ ^ 2 + c') →
      (a' * x₂ + b' * x₂ ^ 2 + c') * (a' * y₂ + b' * y₂ ^ 2 + c') < 0 → False := by
    intro a' b' c' hb' x₁ y₁ x₂ y₂ hxy1 hyx2 hxy2 hx1 hy1 hmul
    rcases lt_trichotomy (a' * x₂ + b' * x₂ ^ 2 + c') 0 with hx2 | hx2 | hx2
    · have hlt : y₁ < x₂ := by
        rcases lt_or_eq_of_le hyx2 with hlt | rfl
        · exact hlt
        · linarith
      have := quad_convex_neg hb' hxy1 hlt hx1 hx2
      linarith
    · rw [hx2, zero_mul] at hmul; linarith
    · have hy2 : a' * y₂ + b' * y₂ ^ 2 + c' < 0 := by nlinarith
      have hlt : x₁ < x₂ := by linarith
      have := quad_convex_neg hb' hlt hxy2 hx1 hy2
      linarith
  have hmain_pos : ∀ (a' b' c' : ℝ), 0 < b' →
      (a' * (i₁ : ℝ) + b' * (i₁ : ℝ) ^ 2 + c') *
        (a' * ((i₁ + 1 : ℕ) : ℝ) + b' * ((i₁ + 1 : ℕ) : ℝ) ^ 2 + c') < 0 →
      (a' * (i₂ : ℝ) + b' * (i₂ : ℝ) ^ 2 + c') *
        (a' * ((i₂ + 1 : ℕ) : ℝ) + b' * ((i₂ + 1 : ℕ) : ℝ) ^ 2 + c') < 0 →
      (a' * (i₃ : ℝ) + b' * (i₃ : ℝ) ^ 2 + c') *
        (a' * ((i₃ + 1 : ℕ) : ℝ) + b' * ((i₃ + 1 : ℕ) : ℝ) ^ 2 + c') < 0 → False := by
    intro a' b' c' hb' g1 g2 g3
    have hlt1 : (i₁ : ℝ) < ((i₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self i₁
    have hle12 : ((i₁ + 1 : ℕ) : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast h12
    have hlt2 : (i₂ : ℝ) < ((i₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self i₂
    have hle23 : ((i₂ + 1 : ℕ) : ℝ) ≤ (i₃ : ℝ) := by exact_mod_cast h23
    have hlt3 : (i₃ : ℝ) < ((i₃ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self i₃
    rcases lt_trichotomy (a' * (i₁ : ℝ) + b' * (i₁ : ℝ) ^ 2 + c') 0 with h1n | h1z | h1p
    · have h1'p : 0 < a' * ((i₁ + 1 : ℕ) : ℝ) + b' * ((i₁ + 1 : ℕ) : ℝ) ^ 2 + c' := by nlinarith
      exact haux a' b' c' hb' _ _ _ _ hlt1 hle12 hlt2 h1n h1'p g2
    · rw [h1z, zero_mul] at g1; linarith
    · have h1'n : a' * ((i₁ + 1 : ℕ) : ℝ) + b' * ((i₁ + 1 : ℕ) : ℝ) ^ 2 + c' < 0 := by nlinarith
      rcases lt_trichotomy (a' * (i₂ : ℝ) + b' * (i₂ : ℝ) ^ 2 + c') 0 with h2n | h2z | h2p
      · have h2'p : 0 < a' * ((i₂ + 1 : ℕ) : ℝ) + b' * ((i₂ + 1 : ℕ) : ℝ) ^ 2 + c' := by nlinarith
        exact haux a' b' c' hb' _ _ _ _ hlt2 hle23 hlt3 h2n h2'p g3
      · rw [h2z, zero_mul] at g2; linarith
      · have h2'n : a' * ((i₂ + 1 : ℕ) : ℝ) + b' * ((i₂ + 1 : ℕ) : ℝ) ^ 2 + c' < 0 := by nlinarith
        have hlt12 : ((i₁ + 1 : ℕ) : ℝ) < (i₂ : ℝ) := by
          rcases lt_or_eq_of_le hle12 with hlt | heq
          · exact hlt
          · rw [← heq] at h2p; linarith
        have := quad_convex_neg hb' hlt12 hlt2 h1'n h2'n
        linarith
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · refine hmain_pos (-a) (-b) (-c) (by linarith) ?_ ?_ ?_
    · convert h1 using 1; ring
    · convert h2 using 1; ring
    · convert h3 using 1; ring
  · have ha : a ≠ 0 := by simpa using hab
    simp only [zero_mul, add_zero] at h1 h2
    have hlt1 : (i₁ : ℝ) < ((i₁ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self i₁
    have hle12 : ((i₁ + 1 : ℕ) : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast h12
    have hlt2 : (i₂ : ℝ) < ((i₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self i₂
    rcases lt_or_gt_of_ne ha with ha' | ha'
    · have hs1 : a * ((i₁ + 1 : ℕ) : ℝ) + c < a * (i₁ : ℝ) + c := by
        linarith [mul_lt_mul_of_neg_left hlt1 ha']
      have hneg : a * ((i₁ + 1 : ℕ) : ℝ) + c < 0 := by
        by_contra hge
        push_neg at hge
        have hpos : 0 < a * (i₁ : ℝ) + c := by linarith
        exact not_lt.2 (mul_nonneg (le_of_lt hpos) hge) h1
      have h2a : a * (i₂ : ℝ) + c < 0 := by
        have := mul_le_mul_of_nonpos_left hle12 (le_of_lt ha'); linarith
      have h2b : a * ((i₂ + 1 : ℕ) : ℝ) + c < 0 := by
        have := mul_lt_mul_of_neg_left hlt2 ha'; linarith
      exact not_lt.2 (le_of_lt (mul_pos_of_neg_of_neg h2a h2b)) h2
    · have hs1 : a * (i₁ : ℝ) + c < a * ((i₁ + 1 : ℕ) : ℝ) + c := by
        linarith [mul_lt_mul_of_pos_left hlt1 ha']
      have hpos : 0 < a * ((i₁ + 1 : ℕ) : ℝ) + c := by
        by_contra hle
        push_neg at hle
        have hneg : a * (i₁ : ℝ) + c < 0 := by linarith
        exact not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (le_of_lt hneg) hle) h1
      have h2a : 0 < a * (i₂ : ℝ) + c := by
        have := mul_le_mul_of_nonneg_left hle12 (le_of_lt ha'); linarith
      have h2b : 0 < a * ((i₂ + 1 : ℕ) : ℝ) + c := by
        have := mul_lt_mul_of_pos_left hlt2 ha'; linarith
      exact not_lt.2 (le_of_lt (mul_pos h2a h2b)) h2
  · exact hmain_pos a b c hb h1 h2 h3

private lemma card_sign_changes_le_two {l : ℝ × ℝ × ℝ} (hnd : l.1 ≠ 0 ∨ l.2.1 ≠ 0)
    (havoid : ∀ i : ℕ, i ≤ 4026 → evalLine l (parab i) ≠ 0) :
    ((Finset.univ : Finset (Fin 4026)).filter (fun j =>
      Real.sign (evalLine l (parab j.1)) ≠ Real.sign (evalLine l (parab (j.1 + 1))))).card ≤ 2 := by
  by_contra hgt
  push_neg at hgt
  let S := (Finset.univ : Finset (Fin 4026)).filter (fun j =>
    Real.sign (evalLine l (parab j.1)) ≠ Real.sign (evalLine l (parab (j.1 + 1))))
  have hcard : 3 ≤ S.card := hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (S.erase a).card)
    have hba : b ≠ a := (Finset.mem_erase.1 hb).1
    have hbS : b ∈ S := (Finset.mem_erase.1 hb).2
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
      0 < ((S.erase a).erase b).card)
    have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
    have hca : c ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
    have hcS : c ∈ S := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).2
    exact ⟨a, ha, b, hbS, c, hcS, hba.symm, hca.symm, hcb.symm⟩
  have hmul : ∀ j ∈ S,
      (l.1 * (j.1 : ℝ) + l.2.1 * (j.1 : ℝ) ^ 2 + l.2.2) *
      (l.1 * ((j.1 + 1 : ℕ) : ℝ) + l.2.1 * ((j.1 + 1 : ℕ) : ℝ) ^ 2 + l.2.2) < 0 := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have h1 := havoid j.1 (by omega)
    have h2 := havoid (j.1 + 1) (by omega)
    exact mul_neg_of_sign_ne h1 h2 hj
  have htrip : ∀ x y z : Fin 4026, x ∈ S → y ∈ S → z ∈ S → x.1 < y.1 → y.1 < z.1 → False :=
    fun x y z hx hy hz hxy hyz =>
      no_three_quad_sign_changes hnd hxy hyz (hmul x hx) (hmul y hy) (hmul z hz)
  have hab' : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  have hac' : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
  have hbc' : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
  rcases lt_or_gt_of_ne hab' with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac' with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc' with h3 | h3
  · exact htrip a b c ha hb hc h1 h3
  · exact htrip a c b ha hc hb h2 h3
  · omega
  · exact htrip c a b hc ha hb h2 h1
  · exact htrip b a c hb ha hc h1 h2
  · omega
  · exact htrip b c a hb hc ha h3 h2
  · exact htrip c b a hc hb ha h3 h1

private lemma lower_bound {k : ℕ}
    (hk : ∀ C : Colombian_config, ∃ L : Finset (ℝ × ℝ × ℝ), L.card = k ∧ Good_arrange C L) :
    2013 ≤ k := by
  by_contra hlt
  push_neg at hlt
  rcases hk parabConfig with ⟨L, hLcard, hnd, havoid, hsep⟩
  let bad : (ℝ × ℝ × ℝ) → Finset (Fin 4026) := fun l =>
    (Finset.univ : Finset (Fin 4026)).filter (fun j =>
      Real.sign (evalLine l (parab j.1)) ≠ Real.sign (evalLine l (parab (j.1 + 1))))
  have hcard_union : (L.biUnion bad).card < (Finset.univ : Finset (Fin 4026)).card := by
    calc (L.biUnion bad).card
        ≤ ∑ l ∈ L, (bad l).card := Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ L, 2 := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        exact card_sign_changes_le_two (hnd l hl) (fun i hi => havoid (parab i) (parab_mem_union i hi) l hl)
      _ = 2 * L.card := by simp [mul_comm]
      _ < 4026 := by omega
      _ = (Finset.univ : Finset (Fin 4026)).card := by simp
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_union
  have hsame : ∀ l ∈ L,
      Real.sign (evalLine l (parab j.1)) = Real.sign (evalLine l (parab (j.1 + 1))) := by
    intro l hl
    by_contra hne
    apply hj
    exact Finset.mem_biUnion.2 ⟨l, hl, by simp [bad, hne]⟩
  apply hsep
  by_cases hev : j.1 % 2 = 0
  · refine ⟨parab (j.1 + 1), ?_, parab j.1, ?_, fun l hl => (hsame l hl)⟩
    · simp only [parabConfig, Finset.mem_image, Finset.mem_range]
      exact ⟨j.1 / 2, by omega, by congr 1; omega⟩
    · simp only [parabConfig, Finset.mem_image, Finset.mem_range]
      exact ⟨j.1 / 2, by omega, by congr 1; omega⟩
  · refine ⟨parab j.1, ?_, parab (j.1 + 1), ?_, fun l hl => (hsame l hl).symm⟩
    · simp only [parabConfig, Finset.mem_image, Finset.mem_range]
      exact ⟨j.1 / 2, by omega, by congr 1; omega⟩
    · simp only [parabConfig, Finset.mem_image, Finset.mem_range]
      exact ⟨(j.1 + 1) / 2, by omega, by congr 1; omega⟩

-- Part 2: Upper bound (2013 lines suffice for every Colombian_config).
private lemma pad_good_arrange (C : Colombian_config) {k : ℕ} :
    ∀ (L : Finset (ℝ × ℝ × ℝ)), L.card ≤ k → Good_arrange C L →
      ∃ L' : Finset (ℝ × ℝ × ℝ), L'.card = k ∧ Good_arrange C L' := by
  intro L hle hgood
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing L with
  | zero =>
    exact ⟨L, by omega, hgood⟩
  | succ d ih =>
    let M₁ : ℝ := if hP : (C.R ∪ C.B).Nonempty then
      ((C.R ∪ C.B).image (fun p : ℝ × ℝ => -p.1)).max' (hP.image _) else 0
    let M₂ : ℝ := if hL : L.Nonempty then
      (L.image (fun l : ℝ × ℝ × ℝ => l.2.2)).max' (hL.image _) else 0
    let c : ℝ := max M₁ M₂ + 1
    let lnew : ℝ × ℝ × ℝ := (1, 0, c)
    have hnotmem : lnew ∉ L := by
      intro hmem
      have hL : L.Nonempty := ⟨lnew, hmem⟩
      have hle2 : c ≤ M₂ := by
        simp only [M₂, hL, ↓reduceDIte]
        exact Finset.le_max' (L.image (fun l : ℝ × ℝ × ℝ => l.2.2)) lnew.2.2
          (Finset.mem_image.2 ⟨lnew, hmem, rfl⟩)
      have : M₂ < c := by dsimp [c]; linarith [le_max_right M₁ M₂]
      linarith
    have hgood' : Good_arrange C (insert lnew L) := by
      rcases hgood with ⟨hnd, hav, hsep⟩
      refine ⟨?_, ?_, ?_⟩
      · intro l hl
        rcases Finset.mem_insert.1 hl with rfl | hl'
        · left; norm_num [lnew]
        · exact hnd l hl'
      · intro p hp l hl
        rcases Finset.mem_insert.1 hl with rfl | hl'
        · have hP : (C.R ∪ C.B).Nonempty := ⟨p, hp⟩
          have hle1 : -p.1 ≤ M₁ := by
            simp only [M₁, hP, ↓reduceDIte]
            exact Finset.le_max' ((C.R ∪ C.B).image (fun q : ℝ × ℝ => -q.1)) (-p.1)
              (Finset.mem_image.2 ⟨p, hp, rfl⟩)
          have hpos : 0 < 1 * p.1 + 0 * p.2 + c := by
            dsimp [c]; linarith [le_max_left M₁ M₂]
          exact ne_of_gt hpos
        · exact hav p hp l hl'
      · rintro ⟨q, hq, p, hp, hsame⟩
        exact hsep ⟨q, hq, p, hp, fun l hl => hsame l (Finset.mem_insert_of_mem hl)⟩
    have hcard' : k = (insert lnew L).card + d := by
      rw [Finset.card_insert_of_notMem hnotmem]; omega
    exact ih (insert lnew L) (by omega) hgood' hcard'

private lemma exists_pos_lt_all {α : Type*} (S : Finset α) (f : α → ℝ)
    (hpos : ∀ x ∈ S, 0 < f x) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ε < f x := by
  by_cases hS : S.Nonempty
  · let m := (S.image f).min' (hS.image f)
    have hm : 0 < m := by
      obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 (Finset.min'_mem (S.image f) (hS.image f))
      dsimp [m]; rw [← hfx]; exact hpos x hx
    refine ⟨m / 2, by linarith, fun x hx => ?_⟩
    have hle : m ≤ f x := Finset.min'_le _ _ (Finset.mem_image.2 ⟨x, hx, rfl⟩)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    exact ⟨1, by norm_num, by simp⟩

private lemma isolate_pair (C : Colombian_config) {p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ C.R ∪ C.B) (hp₂ : p₂ ∈ C.R ∪ C.B) (hne : p₁ ≠ p₂) :
    ∃ l₁ l₂ : ℝ × ℝ × ℝ,
      (l₁.1 ≠ 0 ∨ l₁.2.1 ≠ 0) ∧ (l₂.1 ≠ 0 ∨ l₂.2.1 ≠ 0) ∧
      (∀ p ∈ C.R ∪ C.B, evalLine l₁ p ≠ 0 ∧ evalLine l₂ p ≠ 0) ∧
      (∀ q ∈ ({p₁, p₂} : Finset (ℝ × ℝ)), ∀ r ∈ C.R ∪ C.B, r ∉ ({p₁, p₂} : Finset (ℝ × ℝ)) →
        Real.sign (evalLine l₁ q) ≠ Real.sign (evalLine l₁ r) ∨
        Real.sign (evalLine l₂ q) ≠ Real.sign (evalLine l₂ r)) := by
  let a : ℝ := -(p₂.2 - p₁.2)
  let b : ℝ := p₂.1 - p₁.1
  let c₀ : ℝ := -(a * p₁.1 + b * p₁.2)
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    apply hne
    ext <;> dsimp [a, b] at h <;> linarith
  let g : ℝ × ℝ → ℝ := fun p => a * p.1 + b * p.2 + c₀
  have hgp1 : g p₁ = 0 := by dsimp [g, c₀]; ring
  have hgp2 : g p₂ = 0 := by dsimp [g, a, b, c₀]; ring
  have hgne : ∀ r ∈ (C.R ∪ C.B) \ {p₁, p₂}, g r ≠ 0 := by
    intro r hr hzero
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rcases hr with ⟨hrP, hr1, hr2⟩
    have hdet : -(p₂.2 - p₁.2) * (r.1 - p₁.1) + (p₂.1 - p₁.1) * (r.2 - p₁.2) = 0 := by
      have : g r = -(p₂.2 - p₁.2) * (r.1 - p₁.1) + (p₂.1 - p₁.1) * (r.2 - p₁.2) := by
        dsimp [g, a, b, c₀]; ring
      linarith
    apply C.h_no_collinear p₁ hp₁ p₂ hp₂ r hrP hne (Ne.symm hr1) (Ne.symm hr2)
    by_cases hx : p₂.1 - p₁.1 ≠ 0
    · refine ⟨(r.1 - p₁.1) / (p₂.1 - p₁.1), ?_, ?_, ?_⟩
      · intro ht0
        have hr1x : r.1 - p₁.1 = 0 := (div_eq_zero_iff.1 ht0).resolve_right hx
        have hr1y : r.2 - p₁.2 = 0 := by
          have : (p₂.1 - p₁.1) * (r.2 - p₁.2) = 0 := by
            rw [hr1x, mul_zero, zero_add] at hdet; exact hdet
          exact (mul_eq_zero.1 this).resolve_left hx
        apply hr1; ext <;> linarith
      · exact div_mul_cancel₀ _ hx
      · field_simp [hx]; linarith
    · push_neg at hx
      have hy : p₂.2 - p₁.2 ≠ 0 := by
        intro hy0; apply hne; ext <;> linarith
      have hr1x : r.1 - p₁.1 = 0 := by
        have : -(p₂.2 - p₁.2) * (r.1 - p₁.1) = 0 := by
          rw [hx, zero_mul, add_zero] at hdet; exact hdet
        exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 hy)
      refine ⟨(r.2 - p₁.2) / (p₂.2 - p₁.2), ?_, ?_, ?_⟩
      · intro ht0
        have hr1y : r.2 - p₁.2 = 0 := (div_eq_zero_iff.1 ht0).resolve_right hy
        apply hr1; ext <;> linarith
      · rw [hx, mul_zero, hr1x]
      · exact div_mul_cancel₀ _ hy
  obtain ⟨ε, hεpos, hεlt⟩ := exists_pos_lt_all ((C.R ∪ C.B) \ {p₁, p₂}) (fun r => |g r|)
    (fun r hr => abs_pos.2 (hgne r hr))
  refine ⟨(a, b, c₀ + ε), (a, b, c₀ - ε), hab, hab, ?_, ?_⟩
  · intro p hp
    have he1 : evalLine (a, b, c₀ + ε) p = g p + ε := by dsimp [evalLine, g]; ring
    have he2 : evalLine (a, b, c₀ - ε) p = g p - ε := by dsimp [evalLine, g]; ring
    rw [he1, he2]
    by_cases hmem : p ∈ ({p₁, p₂} : Finset (ℝ × ℝ))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> simp [hgp1, hgp2, ne_of_gt hεpos, ne_of_lt (neg_lt_zero.2 hεpos)]
    · have hlt := hεlt p (Finset.mem_sdiff.2 ⟨hp, hmem⟩)
      rcases lt_or_gt_of_ne (hgne p (Finset.mem_sdiff.2 ⟨hp, hmem⟩)) with hgn | hgp
      · rw [abs_of_neg hgn] at hlt
        exact ⟨by linarith, by linarith⟩
      · rw [abs_of_pos hgp] at hlt
        exact ⟨by linarith, by linarith⟩
  · intro q hq r hr hrnot
    have hgq : g q = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hgp1
      · exact hgp2
    have hlt := hεlt r (Finset.mem_sdiff.2 ⟨hr, hrnot⟩)
    have hq1 : evalLine (a, b, c₀ + ε) q = ε := by dsimp [evalLine]; dsimp [g] at hgq; linarith
    have hq2 : evalLine (a, b, c₀ - ε) q = -ε := by dsimp [evalLine]; dsimp [g] at hgq; linarith
    have hr1 : evalLine (a, b, c₀ + ε) r = g r + ε := by dsimp [evalLine, g]; ring
    have hr2 : evalLine (a, b, c₀ - ε) r = g r - ε := by dsimp [evalLine, g]; ring
    rcases lt_or_gt_of_ne (hgne r (Finset.mem_sdiff.2 ⟨hr, hrnot⟩)) with hgn | hgp
    · rw [abs_of_neg hgn] at hlt
      left
      rw [hq1, hr1]
      exact sign_ne_of_mul_neg (mul_neg_of_pos_of_neg hεpos (by linarith))
    · rw [abs_of_pos hgp] at hlt
      right
      rw [hq2, hr2]
      exact sign_ne_of_mul_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith))

private lemma isolate_even_set (C : Colombian_config) :
    ∀ (m : ℕ) (S : Finset (ℝ × ℝ)), S ⊆ C.R ∪ C.B → S.card = 2 * m →
      ∃ L : Finset (ℝ × ℝ × ℝ), L.card ≤ 2 * m ∧
        (∀ l ∈ L, l.1 ≠ 0 ∨ l.2.1 ≠ 0) ∧
        (∀ p ∈ C.R ∪ C.B, ∀ l ∈ L, evalLine l p ≠ 0) ∧
        (∀ q ∈ S, ∀ r ∈ C.R ∪ C.B, r ∉ S →
          ∃ l ∈ L, Real.sign (evalLine l q) ≠ Real.sign (evalLine l r)) := by
  intro m
  induction m with
  | zero =>
    intro S _ hcard
    rw [mul_zero, Finset.card_eq_zero] at hcard
    subst hcard
    exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | succ m ih =>
    intro S hS hcard
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hp₁]; omega : 0 < (S.erase p₁).card)
    have hne : p₂ ≠ p₁ := (Finset.mem_erase.1 hp₂).1
    have hp₂S : p₂ ∈ S := (Finset.mem_erase.1 hp₂).2
    let S' := (S.erase p₁).erase p₂
    have hS'sub : S' ⊆ C.R ∪ C.B := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hS)
    have hS'card : S'.card = 2 * m := by
      dsimp [S']
      rw [Finset.card_erase_of_mem hp₂, Finset.card_erase_of_mem hp₁]
      omega
    rcases ih S' hS'sub hS'card with ⟨L', hL'card, hL'nd, hL'av, hL'sep⟩
    rcases isolate_pair C (hS hp₁) (hS hp₂S) hne.symm with ⟨l₁, l₂, hnd1, hnd2, hav12, hsep12⟩
    refine ⟨insert l₁ (insert l₂ L'), ?_, ?_, ?_, ?_⟩
    · calc (insert l₁ (insert l₂ L')).card
          ≤ (insert l₂ L').card + 1 := Finset.card_insert_le _ _
        _ ≤ L'.card + 1 + 1 := by linarith [Finset.card_insert_le l₂ L']
        _ ≤ 2 * (m + 1) := by omega
    · intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl'
      · exact hnd1
      · rcases Finset.mem_insert.1 hl' with rfl | hl''
        · exact hnd2
        · exact hL'nd l hl''
    · intro p hp l hl
      rcases Finset.mem_insert.1 hl with rfl | hl'
      · exact (hav12 p hp).1
      · rcases Finset.mem_insert.1 hl' with rfl | hl''
        · exact (hav12 p hp).2
        · exact hL'av p hp l hl''
    · intro q hq r hr hrnot
      by_cases hqpair : q ∈ ({p₁, p₂} : Finset (ℝ × ℝ))
      · have hrnotpair : r ∉ ({p₁, p₂} : Finset (ℝ × ℝ)) := by
          intro hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hrnot hp₁
          · exact hrnot hp₂S
        rcases hsep12 q hqpair r hr hrnotpair with h1 | h2
        · exact ⟨l₁, Finset.mem_insert_self _ _, h1⟩
        · exact ⟨l₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h2⟩
      · have hqS' : q ∈ S' := by
          simp only [S', Finset.mem_erase]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqpair
          exact ⟨hqpair.2, hqpair.1, hq⟩
        have hrnotS' : r ∉ S' := fun h => hrnot (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).2
        rcases hL'sep q hqS' r hr hrnotS' with ⟨l, hl, hdiff⟩
        exact ⟨l, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl), hdiff⟩

private lemma exists_good_direction (P : Finset (ℝ × ℝ)) :
    ∃ m : ℝ, ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 + m * p.2 ≠ q.1 + m * q.2 := by
  let bad : Finset ℝ := (P ×ˢ P).image (fun pq => (pq.1.1 - pq.2.1) / (pq.2.2 - pq.1.2))
  let m : ℝ := if h : bad.Nonempty then bad.max' h + 1 else 0
  have hm_not : m ∉ bad := by
    intro hmem
    have hne : bad.Nonempty := ⟨m, hmem⟩
    have hle : m ≤ bad.max' hne := Finset.le_max' bad m hmem
    dsimp [m] at hle
    simp only [hne, ↓reduceDIte] at hle
    linarith
  refine ⟨m, fun p hp q hq hne heq => ?_⟩
  by_cases hy : q.2 - p.2 = 0
  · have h2 : p.2 = q.2 := by linarith
    have hx : p.1 = q.1 := by rw [h2] at heq; linarith
    apply hne; ext <;> linarith
  · apply hm_not
    refine Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, ?_⟩
    field_simp [hy]
    linarith

private lemma extreme_line (C : Colombian_config) :
    (∃ r₀ ∈ C.R, ∃ l₀ : ℝ × ℝ × ℝ, (l₀.1 ≠ 0 ∨ l₀.2.1 ≠ 0) ∧
      (∀ p ∈ C.R ∪ C.B, evalLine l₀ p ≠ 0) ∧
      (∀ p ∈ C.R ∪ C.B, p ≠ r₀ → Real.sign (evalLine l₀ r₀) ≠ Real.sign (evalLine l₀ p))) ∨
    (∃ b₁ ∈ C.B, ∃ b₂ ∈ C.B, b₁ ≠ b₂ ∧ ∃ l₀ : ℝ × ℝ × ℝ, (l₀.1 ≠ 0 ∨ l₀.2.1 ≠ 0) ∧
      (∀ p ∈ C.R ∪ C.B, evalLine l₀ p ≠ 0) ∧
      (∀ b ∈ ({b₁, b₂} : Finset (ℝ × ℝ)), ∀ p ∈ C.R ∪ C.B, p ∉ ({b₁, b₂} : Finset (ℝ × ℝ)) →
        Real.sign (evalLine l₀ b) ≠ Real.sign (evalLine l₀ p))) := by
  let P := C.R ∪ C.B
  have hPne : P.Nonempty := by
    have hpos : 0 < C.R.card := by rw [C.hR]; omega
    obtain ⟨r, hr⟩ := Finset.card_pos.1 hpos
    exact ⟨r, Finset.mem_union_left _ hr⟩
  obtain ⟨m, hm⟩ := exists_good_direction P
  let φ : ℝ × ℝ → ℝ := fun p => p.1 + m * p.2
  let ψ : ℝ × ℝ → ℝ := fun p => -m * p.1 + p.2
  obtain ⟨p₁, hp₁P, hp₁min⟩ := Finset.exists_min_image P φ hPne
  have hφ_strict : ∀ p ∈ P, p ≠ p₁ → φ p₁ < φ p := by
    intro p hp hne
    have hle := hp₁min p hp
    have hneq := hm p hp p₁ hp₁P hne
    exact lt_of_le_of_ne hle hneq.symm
  by_cases hp₁R : p₁ ∈ C.R
  · left
    obtain ⟨δ, hδpos, hδlt⟩ := exists_pos_lt_all (P.erase p₁) (fun p => φ p - φ p₁)
      (fun p hp => by have := Finset.mem_erase.1 hp; linarith [hφ_strict p this.2 this.1])
    let l₀ : ℝ × ℝ × ℝ := (-1, -m, φ p₁ + δ)
    refine ⟨p₁, hp₁R, l₀, Or.inl (by norm_num [l₀]), ?_, ?_⟩
    · intro p hp
      have hev : evalLine l₀ p = φ p₁ - φ p + δ := by dsimp [evalLine, l₀, φ]; ring
      rw [hev]
      by_cases heq : p = p₁
      · subst heq; linarith
      · have := hδlt p (Finset.mem_erase.2 ⟨heq, hp⟩); linarith
    · intro p hp hne
      have he1 : evalLine l₀ p₁ = δ := by dsimp [evalLine, l₀, φ]; ring
      have he2 : evalLine l₀ p = φ p₁ - φ p + δ := by dsimp [evalLine, l₀, φ]; ring
      have hlt := hδlt p (Finset.mem_erase.2 ⟨hne, hp⟩)
      rw [he1, he2]
      exact sign_ne_of_mul_neg (mul_neg_of_pos_of_neg hδpos (by linarith))
  · have hp₁B : p₁ ∈ C.B := (Finset.mem_union.1 hp₁P).resolve_left hp₁R
    have hP1ne : (P.erase p₁).Nonempty := by
      have hpos : 0 < C.R.card := by rw [C.hR]; omega
      obtain ⟨r, hr⟩ := Finset.card_pos.1 hpos
      have hne : r ≠ p₁ := fun h => hp₁R (h ▸ hr)
      exact ⟨r, Finset.mem_erase.2 ⟨hne, Finset.mem_union_left _ hr⟩⟩
    let slope : ℝ × ℝ → ℝ := fun p => (ψ p - ψ p₁) / (φ p - φ p₁)
    obtain ⟨p₂, hp₂e, hp₂max⟩ := Finset.exists_max_image (P.erase p₁) slope hP1ne
    have hp₂ne : p₂ ≠ p₁ := (Finset.mem_erase.1 hp₂e).1
    have hp₂P : p₂ ∈ P := (Finset.mem_erase.1 hp₂e).2
    have hslope_strict : ∀ p ∈ P, p ≠ p₁ → p ≠ p₂ → slope p < slope p₂ := by
      intro p hp hp1 hp2
      have hle := hp₂max p (Finset.mem_erase.2 ⟨hp1, hp⟩)
      refine lt_of_le_of_ne hle (fun heq => ?_)
      have hden1 : 0 < φ p - φ p₁ := by linarith [hφ_strict p hp hp1]
      have hden2 : 0 < φ p₂ - φ p₁ := by linarith [hφ_strict p₂ hp₂P hp₂ne]
      let t : ℝ := (φ p - φ p₁) / (φ p₂ - φ p₁)
      have htpos : 0 < t := div_pos hden1 hden2
      have hφeq : t * (φ p₂ - φ p₁) = φ p - φ p₁ := div_mul_cancel₀ _ (ne_of_gt hden2)
      have hψeq : t * (ψ p₂ - ψ p₁) = ψ p - ψ p₁ := by
        have h1 : (ψ p - ψ p₁) * (φ p₂ - φ p₁) = (ψ p₂ - ψ p₁) * (φ p - φ p₁) := by
          dsimp [slope] at heq
          rwa [div_eq_div_iff (ne_of_gt hden1) (ne_of_gt hden2)] at heq
        dsimp [t]
        field_simp [ne_of_gt hden2]
        linarith
      have hdet : 1 + m ^ 2 ≠ 0 := by positivity
      have hdx : (1 + m ^ 2) * (t * (p₂.1 - p₁.1) - (p.1 - p₁.1)) = 0 := by
        have h1 : t * (φ p₂ - φ p₁) - (φ p - φ p₁) = 0 := by linarith
        have h2 : t * (ψ p₂ - ψ p₁) - (ψ p - ψ p₁) = 0 := by linarith
        dsimp [φ, ψ] at h1 h2
        linear_combination h1 - m * h2
      have hdy : (1 + m ^ 2) * (t * (p₂.2 - p₁.2) - (p.2 - p₁.2)) = 0 := by
        have h1 : t * (φ p₂ - φ p₁) - (φ p - φ p₁) = 0 := by linarith
        have h2 : t * (ψ p₂ - ψ p₁) - (ψ p - ψ p₁) = 0 := by linarith
        dsimp [φ, ψ] at h1 h2
        linear_combination m * h1 + h2
      have hx : t * (p₂.1 - p₁.1) = p.1 - p₁.1 := by
        have := (mul_eq_zero.1 hdx).resolve_left hdet; linarith
      have hy : t * (p₂.2 - p₁.2) = p.2 - p₁.2 := by
        have := (mul_eq_zero.1 hdy).resolve_left hdet; linarith
      exact C.h_no_collinear p₁ hp₁P p₂ hp₂P p hp hp₂ne.symm hp1.symm hp2.symm ⟨t, ne_of_gt htpos, hx, hy⟩
    let s : ℝ := slope p₂
    have hnd_s : ∀ s' : ℝ, (-m - s' ≠ 0) ∨ (1 - s' * m ≠ 0) := by
      intro s'
      by_contra h
      push_neg at h
      have : 1 + m ^ 2 = 0 := by linear_combination h.2 - m * h.1
      nlinarith [sq_nonneg m]
    by_cases hp₂R : p₂ ∈ C.R
    · left
      let rest := P \ {p₁, p₂}
      obtain ⟨η, hηpos, hηlt⟩ := exists_pos_lt_all rest (fun p => s - slope p) (fun p hp => by
        simp only [rest, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        linarith [hslope_strict p hp.1 hp.2.1 hp.2.2])
      let s' : ℝ := s - η
      let a : ℝ := -m - s'
      let b : ℝ := 1 - s' * m
      let hfn : ℝ × ℝ → ℝ := fun p => (ψ p - ψ p₁) - s' * (φ p - φ p₁)
      have hh_eq : ∀ p : ℝ × ℝ, hfn p = a * p.1 + b * p.2 + (s' * φ p₁ - ψ p₁) := by
        intro p; dsimp [hfn, a, b, φ, ψ]; ring
      have hhp2 : 0 < hfn p₂ := by
        have hden : 0 < φ p₂ - φ p₁ := by linarith [hφ_strict p₂ hp₂P hp₂ne]
        have hs2 : ψ p₂ - ψ p₁ = s * (φ p₂ - φ p₁) := by
          dsimp [s, slope]; exact (div_mul_cancel₀ _ (ne_of_gt hden)).symm
        dsimp [hfn, s']
        rw [hs2]
        nlinarith
      let ε : ℝ := hfn p₂ / 2
      have hεpos : 0 < ε := by dsimp [ε]; linarith
      let l₀ : ℝ × ℝ × ℝ := (a, b, s' * φ p₁ - ψ p₁ - ε)
      have heval_l₀ : ∀ p : ℝ × ℝ, evalLine l₀ p = hfn p - ε := by
        intro p; dsimp [evalLine, l₀]; rw [hh_eq p]; ring
      have hneg_other : ∀ p ∈ P, p ≠ p₂ → evalLine l₀ p < 0 := by
        intro p hp hne2
        rw [heval_l₀]
        by_cases hne1 : p = p₁
        · subst hne1; dsimp [hfn]; linarith
        · have hden : 0 < φ p - φ p₁ := by linarith [hφ_strict p hp hne1]
          have hlt := hηlt p (Finset.mem_sdiff.2 ⟨hp, by simp [hne1, hne2]⟩)
          have hsp : ψ p - ψ p₁ = slope p * (φ p - φ p₁) := by
            dsimp [slope]; exact (div_mul_cancel₀ _ (ne_of_gt hden)).symm
          have hfn_neg : hfn p < 0 := by
            dsimp [hfn, s']
            rw [hsp]
            nlinarith
          linarith
      refine ⟨p₂, hp₂R, l₀, hnd_s s', ?_, ?_⟩
      · intro p hp
        by_cases hne2 : p = p₂
        · subst hne2; rw [heval_l₀]; dsimp [ε]; linarith
        · exact ne_of_lt (hneg_other p hp hne2)
      · intro p hp hne2
        have hpos2 : 0 < evalLine l₀ p₂ := by rw [heval_l₀]; dsimp [ε]; linarith
        exact sign_ne_of_mul_neg (mul_neg_of_pos_of_neg hpos2 (hneg_other p hp hne2))
    · right
      have hp₂B : p₂ ∈ C.B := (Finset.mem_union.1 hp₂P).resolve_left hp₂R
      let a : ℝ := -m - s
      let b : ℝ := 1 - s * m
      let hfn : ℝ × ℝ → ℝ := fun p => (ψ p - ψ p₁) - s * (φ p - φ p₁)
      have hh_eq : ∀ p : ℝ × ℝ, hfn p = a * p.1 + b * p.2 + (s * φ p₁ - ψ p₁) := by
        intro p; dsimp [hfn, a, b, φ, ψ]; ring
      have hhp1 : hfn p₁ = 0 := by dsimp [hfn]; ring
      have hhp2 : hfn p₂ = 0 := by
        have hden : 0 < φ p₂ - φ p₁ := by linarith [hφ_strict p₂ hp₂P hp₂ne]
        dsimp [hfn, s, slope]
        rw [div_mul_cancel₀ _ (ne_of_gt hden), sub_self]
      have hh_neg : ∀ p ∈ P \ {p₁, p₂}, hfn p < 0 := by
        intro p hp
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        have hden : 0 < φ p - φ p₁ := by linarith [hφ_strict p hp.1 hp.2.1]
        have hlt := hslope_strict p hp.1 hp.2.1 hp.2.2
        have hsp : ψ p - ψ p₁ = slope p * (φ p - φ p₁) := by
          dsimp [slope]; exact (div_mul_cancel₀ _ (ne_of_gt hden)).symm
        dsimp [hfn, s]
        rw [hsp]
        nlinarith
      obtain ⟨ε, hεpos, hεlt⟩ := exists_pos_lt_all (P \ {p₁, p₂}) (fun p => -hfn p)
        (fun p hp => by linarith [hh_neg p hp])
      let l₀ : ℝ × ℝ × ℝ := (a, b, s * φ p₁ - ψ p₁ + ε)
      have heval_l₀ : ∀ p : ℝ × ℝ, evalLine l₀ p = hfn p + ε := by
        intro p; dsimp [evalLine, l₀]; rw [hh_eq p]; ring
      refine ⟨p₁, hp₁B, p₂, hp₂B, hp₂ne.symm, l₀, hnd_s s, ?_, ?_⟩
      · intro p hp
        rw [heval_l₀]
        by_cases hmem : p ∈ ({p₁, p₂} : Finset (ℝ × ℝ))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl <;> simp [hhp1, hhp2, ne_of_gt hεpos]
        · have := hεlt p (Finset.mem_sdiff.2 ⟨hp, hmem⟩); linarith
      · intro b' hb' p hp hpnot
        have hhb' : hfn b' = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
          rcases hb' with rfl | rfl
          · exact hhp1
          · exact hhp2
        have hlt := hεlt p (Finset.mem_sdiff.2 ⟨hp, hpnot⟩)
        rw [heval_l₀ b', heval_l₀ p, hhb', zero_add]
        exact sign_ne_of_mul_neg (mul_neg_of_pos_of_neg hεpos (by linarith))

private lemma upper_bound (C : Colombian_config) :
    ∃ L : Finset (ℝ × ℝ × ℝ), L.card = 2013 ∧ Good_arrange C L := by
  have hdisj : ∀ x, x ∈ C.R → x ∉ C.B := by
    intro x hxR hxB
    have hmem : x ∈ C.R ∩ C.B := Finset.mem_inter.2 ⟨hxR, hxB⟩
    rw [C.hC] at hmem
    exact Finset.notMem_empty x hmem
  rcases extreme_line C with ⟨r₀, hr₀, l₀, hnd0, hav0, hsep0⟩ |
      ⟨b₁, hb₁, b₂, hb₂, hne12, l₀, hnd0, hav0, hsep0⟩
  · let S := C.R.erase r₀
    have hScard : S.card = 2 * 1006 := by
      dsimp [S]; rw [Finset.card_erase_of_mem hr₀, C.hR]
    rcases isolate_even_set C 1006 S ((Finset.erase_subset _ _).trans Finset.subset_union_left) hScard
      with ⟨L', hL'card, hL'nd, hL'av, hL'sep⟩
    refine pad_good_arrange C (insert l₀ L') (by
      calc (insert l₀ L').card ≤ L'.card + 1 := Finset.card_insert_le _ _
        _ ≤ 2013 := by omega) ?_
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl'
      · exact hnd0
      · exact hL'nd l hl'
    · intro p hp l hl
      rcases Finset.mem_insert.1 hl with rfl | hl'
      · exact hav0 p hp
      · exact hL'av p hp l hl'
    · rintro ⟨q, hqR, p, hpB, hsame⟩
      by_cases hqr : q = r₀
      · subst hqr
        have hpne : p ≠ q := fun h => hdisj q hqR (h ▸ hpB)
        exact hsep0 p (Finset.mem_union_right _ hpB) hpne (hsame l₀ (Finset.mem_insert_self _ _)).symm
      · have hqS : q ∈ S := Finset.mem_erase.2 ⟨hqr, hqR⟩
        have hpnotS : p ∉ S := fun hpS => hdisj p (Finset.mem_erase.1 hpS).2 hpB
        rcases hL'sep q hqS p (Finset.mem_union_right _ hpB) hpnotS with ⟨l, hl, hdiff⟩
        exact hdiff (hsame l (Finset.mem_insert_of_mem hl)).symm
  · let S := (C.B.erase b₁).erase b₂
    have hb₂e : b₂ ∈ C.B.erase b₁ := Finset.mem_erase.2 ⟨hne12.symm, hb₂⟩
    have hScard : S.card = 2 * 1006 := by
      dsimp [S]
      rw [Finset.card_erase_of_mem hb₂e, Finset.card_erase_of_mem hb₁, C.hB]
    rcases isolate_even_set C 1006 S
      ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans Finset.subset_union_right))
      hScard with ⟨L', hL'card, hL'nd, hL'av, hL'sep⟩
    refine pad_good_arrange C (insert l₀ L') (by
      calc (insert l₀ L').card ≤ L'.card + 1 := Finset.card_insert_le _ _
        _ ≤ 2013 := by omega) ?_
    refine ⟨?_, ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hl'
      · exact hnd0
      · exact hL'nd l hl'
    · intro p hp l hl
      rcases Finset.mem_insert.1 hl with rfl | hl'
      · exact hav0 p hp
      · exact hL'av p hp l hl'
    · rintro ⟨q, hqR, p, hpB, hsame⟩
      by_cases hppair : p ∈ ({b₁, b₂} : Finset (ℝ × ℝ))
      · have hqnotpair : q ∉ ({b₁, b₂} : Finset (ℝ × ℝ)) := by
          intro hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact hdisj q hqR hb₁
          · exact hdisj q hqR hb₂
        exact hsep0 p hppair q (Finset.mem_union_left _ hqR) hqnotpair
          (hsame l₀ (Finset.mem_insert_self _ _))
      · have hpS : p ∈ S := by
          simp only [S, Finset.mem_erase]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hppair
          exact ⟨hppair.2, hppair.1, hpB⟩
        have hqnotS : q ∉ S := fun hqS =>
          hdisj q hqR (Finset.mem_erase.1 (Finset.mem_erase.1 hqS).2).2
        rcases hL'sep p hpS q (Finset.mem_union_left _ hqR) hqnotS with ⟨l, hl, hdiff⟩
        exact hdiff (hsame l (Finset.mem_insert_of_mem hl))

end Imo2013P2Proof

theorem imo_2013_p2 : IsLeast
    {k | ∀ C : Colombian_config, ∃ L : Finset (ℝ × ℝ × ℝ), L.card = k ∧ Good_arrange C L}
    ((2013) : ℕ ) := by
  exact ⟨Imo2013P2Proof.upper_bound, fun _ hk => Imo2013P2Proof.lower_bound hk⟩
