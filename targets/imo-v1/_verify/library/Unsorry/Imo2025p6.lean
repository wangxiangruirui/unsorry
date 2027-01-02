import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Finset Function

namespace Imo2025p6

abbrev Cell : Type := Fin 2025 × Fin 2025

structure Tile where
  lowerLeft : Cell
  upperRight : Cell
  below_left : lowerLeft ≤ upperRight

def Tile.cells (t : Tile) : Set Cell := Set.Icc t.lowerLeft t.upperRight

def answer : ℕ := 2112

private lemma sum_Icc_succ_top' {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.Icc a (b + 1), f x = (∑ x ∈ Finset.Icc a b, f x) + f (b + 1) := by
  have hset : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : b + 1 ∉ Finset.Icc a b := by
    simp only [Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert hnotmem, add_comm]

private lemma sum_diff_Icc (G : ℕ → ℤ) {p q : ℕ} (hpq : p ≤ q) :
    ∑ c ∈ Finset.Icc (p + 1) q, (G c - G (c - 1)) = G q - G p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  clear hpq
  induction d with
  | zero =>
    have hempty : Finset.Icc (p + 1) (p + 0) = ∅ := by
      ext x
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.sum_empty]
    simp
  | succ d ih =>
    have hle : p + 1 ≤ p + d + 1 := by omega
    have hidx : p + (d + 1) = (p + d) + 1 := by omega
    rw [hidx, sum_Icc_succ_top' hle, ih]
    have hsub : p + d + 1 - 1 = p + d := by omega
    rw [hsub]
    ring

private lemma sum_diff_mul (F B : ℕ → ℤ) {p q : ℕ} (hpq : p < q) :
    ∑ r ∈ Finset.Icc (p + 1) q, (F r - F (r - 1)) * B r =
    F q * B q - F p * B (p + 1) +
    ∑ r ∈ Finset.Icc (p + 1) (q - 1), F r * (B r - B (r + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  clear hpq
  induction d with
  | zero =>
    have h1 : Finset.Icc (p + 1) (p + 1 + 0) = {p + 1} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_singleton]
      omega
    have h2 : Finset.Icc (p + 1) (p + 1 + 0 - 1) = ∅ := by
      ext x
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [h1, h2, Finset.sum_singleton, Finset.sum_empty]
    have hsub : p + 1 - 1 = p := by omega
    have hadd : p + 1 + 0 = p + 1 := by omega
    rw [hsub, hadd]
    ring
  | succ d ih =>
    have h1 : p + 1 + (d + 1) = (p + 1 + d) + 1 := by omega
    have h3 : p + 1 + d - 1 + 1 = p + 1 + d := by omega
    rw [h1, sum_Icc_succ_top' (by omega), ih]
    rw [show p + 1 + d + 1 - 1 = p + 1 + d by omega]
    conv_rhs =>
      rw [show p + 1 + d = (p + 1 + d - 1) + 1 by omega]
      rw [sum_Icc_succ_top' (by omega)]
    rw [h3]
    ring

private lemma exists_crossing_lt {N : ℕ} (e : Fin N ≃ Fin N) {r₁ r₂ : Fin N}
    (hr : r₁.1 < r₂.1) (hc : (e r₁).1 < (e r₂).1) :
    ∃ r c : ℕ, r₁.1 < r ∧ r ≤ r₂.1 ∧ (e r₁).1 < c ∧ c ≤ (e r₂).1 ∧
      (∃ hr1 : r - 1 < N, ∃ hr2 : r < N,
        min (e ⟨r - 1, hr1⟩).1 (e ⟨r, hr2⟩).1 < c ∧
        c ≤ max (e ⟨r - 1, hr1⟩).1 (e ⟨r, hr2⟩).1) ∧
      (∃ hc1 : c - 1 < N, ∃ hc2 : c < N,
        min (e.symm ⟨c - 1, hc1⟩).1 (e.symm ⟨c, hc2⟩).1 < r ∧
        r ≤ max (e.symm ⟨c - 1, hc1⟩).1 (e.symm ⟨c, hc2⟩).1) := by
  let c₁ : ℕ := (e r₁).1
  let c₂ : ℕ := (e r₂).1
  let ev (r : ℕ) : ℕ := if h : r < N then (e ⟨r, h⟩).1 else 0
  let einv (c : ℕ) : ℕ := if h : c < N then (e.symm ⟨c, h⟩).1 else 0
  have hev_iff : ∀ {r c : ℕ}, r < N → c < N → (ev r = c ↔ einv c = r) := by
    intro r c hrN hcN
    simp only [ev, einv, hrN, hcN, ↓reduceDIte]
    constructor
    · intro h
      have h1 : e ⟨r, hrN⟩ = ⟨c, hcN⟩ := Fin.ext h
      have h2 : ⟨r, hrN⟩ = e.symm ⟨c, hcN⟩ := (Equiv.eq_symm_apply e).mpr h1
      exact congrArg Fin.val h2.symm
    · intro h
      have h1 : e.symm ⟨c, hcN⟩ = ⟨r, hrN⟩ := Fin.ext h
      have h2 : ⟨c, hcN⟩ = e ⟨r, hrN⟩ := (Equiv.symm_apply_eq e).mp h1
      exact congrArg Fin.val h2.symm
  let f (r c : ℕ) : ℤ := if c ≤ ev r then 1 else 0
  let g (r c : ℕ) : ℤ := if r ≤ einv c then 1 else 0
  let a (r c : ℕ) : ℤ := f r c - f (r - 1) c
  let b (r c : ℕ) : ℤ := g r c - g r (c - 1)
  have hsum_ge :
      (1 : ℤ) ≤ ∑ c ∈ Finset.Icc (c₁ + 1) c₂, ∑ r ∈ Finset.Icc (r₁.1 + 1) r₂.1, a r c * b r c := by
    have hinner : ∀ c ∈ Finset.Icc (c₁ + 1) c₂,
        b r₂.1 c ≤ ∑ r ∈ Finset.Icc (r₁.1 + 1) r₂.1, a r c * b r c := by
      intro c hc_mem
      have hc_b := Finset.mem_Icc.mp hc_mem
      have hcN : c < N := lt_of_le_of_lt hc_b.2 (e r₂).isLt
      have hc1N : c - 1 < N := by omega
      have habel := sum_diff_mul (fun r => f r c) (fun r => b r c) hr
      dsimp only at habel
      have hfr2 : f r₂.1 c = 1 := by
        simp only [f, ev, r₂.isLt, ↓reduceDIte, Fin.eta]
        exact if_pos hc_b.2
      have hfr1 : f r₁.1 c = 0 := by
        simp only [f, ev, r₁.isLt, ↓reduceDIte, Fin.eta]
        exact if_neg (by omega)
      have hnonneg :
          0 ≤ ∑ r ∈ Finset.Icc (r₁.1 + 1) (r₂.1 - 1), f r c * (b r c - b (r + 1) c) := by
        refine Finset.sum_nonneg fun r hr_mem => ?_
        have hr_b := Finset.mem_Icc.mp hr_mem
        have hrN : r < N := lt_of_le_of_lt (by omega) r₂.isLt
        have hg_step : ∀ x : ℕ, g r x - g (r + 1) x = if einv x = r then 1 else 0 := by
          intro x
          simp only [g]
          split_ifs <;> omega
        have hb_step : b r c - b (r + 1) c =
            (if ev r = c then (1 : ℤ) else 0) - (if ev r = c - 1 then 1 else 0) := by
          have hrearr : b r c - b (r + 1) c =
              (g r c - g (r + 1) c) - (g r (c - 1) - g (r + 1) (c - 1)) := by
            simp only [b]; ring
          rw [hrearr, hg_step c, hg_step (c - 1)]
          have h1 : einv c = r ↔ ev r = c := (hev_iff hrN hcN).symm
          have h2 : einv (c - 1) = r ↔ ev r = c - 1 := (hev_iff hrN hc1N).symm
          simp only [h1, h2]
        rw [hb_step]
        simp only [f]
        split_ifs <;> omega
      have hrew : ∑ r ∈ Finset.Icc (r₁.1 + 1) r₂.1, a r c * b r c =
          b r₂.1 c + ∑ r ∈ Finset.Icc (r₁.1 + 1) (r₂.1 - 1), f r c * (b r c - b (r + 1) c) := by
        dsimp only [a]
        rw [habel, hfr2, hfr1]
        ring
      omega
    have htele : ∑ c ∈ Finset.Icc (c₁ + 1) c₂, b r₂.1 c = 1 := by
      have h := sum_diff_Icc (fun c => g r₂.1 c) (le_of_lt hc)
      dsimp only at h
      dsimp only [b]
      rw [h]
      have h1 : g r₂.1 c₂ = 1 := by
        simp only [g, einv, (e r₂).isLt, ↓reduceDIte, c₂, Fin.eta, Equiv.symm_apply_apply]
        exact if_pos le_rfl
      have h2 : g r₂.1 c₁ = 0 := by
        simp only [g, einv, (e r₁).isLt, ↓reduceDIte, c₁, Fin.eta, Equiv.symm_apply_apply]
        exact if_neg (by omega)
      rw [h1, h2]
      ring
    calc (1 : ℤ)
        = ∑ c ∈ Finset.Icc (c₁ + 1) c₂, b r₂.1 c := htele.symm
      _ ≤ ∑ c ∈ Finset.Icc (c₁ + 1) c₂, ∑ r ∈ Finset.Icc (r₁.1 + 1) r₂.1, a r c * b r c :=
          Finset.sum_le_sum hinner
  have hex : ∃ c ∈ Finset.Icc (c₁ + 1) c₂, ∃ r ∈ Finset.Icc (r₁.1 + 1) r₂.1, a r c * b r c ≠ 0 := by
    by_contra hall
    have hzero : ∑ c ∈ Finset.Icc (c₁ + 1) c₂, ∑ r ∈ Finset.Icc (r₁.1 + 1) r₂.1, a r c * b r c = 0 := by
      refine Finset.sum_eq_zero fun c hc_mem => Finset.sum_eq_zero fun r hr_mem => ?_
      by_contra hne
      exact hall ⟨c, hc_mem, r, hr_mem, hne⟩
    omega
  rcases hex with ⟨c, hc_mem, r, hr_mem, hne⟩
  have hc_b := Finset.mem_Icc.mp hc_mem
  have hr_b := Finset.mem_Icc.mp hr_mem
  have ha_ne : a r c ≠ 0 := left_ne_zero_of_mul hne
  have hb_ne : b r c ≠ 0 := right_ne_zero_of_mul hne
  have hr2N : r < N := lt_of_le_of_lt hr_b.2 r₂.isLt
  have hr1N : r - 1 < N := by omega
  have hc2N : c < N := lt_of_le_of_lt hc_b.2 (e r₂).isLt
  have hc1N : c - 1 < N := by omega
  refine ⟨r, c, by omega, hr_b.2, by omega, hc_b.2, ⟨hr1N, hr2N, ?_⟩, ⟨hc1N, hc2N, ?_⟩⟩
  · simp only [a, f, ev, hr1N, hr2N, ↓reduceDIte] at ha_ne
    split_ifs at ha_ne with h1 h2
    · exact absurd (sub_self 1) ha_ne
    · omega
    · omega
    · exact absurd (sub_self 0) ha_ne
  · simp only [b, g, einv, hc1N, hc2N, ↓reduceDIte] at hb_ne
    split_ifs at hb_ne with h1 h2
    · exact absurd (sub_self 1) hb_ne
    · omega
    · omega
    · exact absurd (sub_self 0) hb_ne

private lemma exists_crossing {N : ℕ} (e : Fin N ≃ Fin N) {r₁ r₂ : Fin N} (hr : r₁.1 < r₂.1) :
    ∃ r c : ℕ, r₁.1 < r ∧ r ≤ r₂.1 ∧
      min (e r₁).1 (e r₂).1 < c ∧ c ≤ max (e r₁).1 (e r₂).1 ∧
      (∃ hr1 : r - 1 < N, ∃ hr2 : r < N,
        min (e ⟨r - 1, hr1⟩).1 (e ⟨r, hr2⟩).1 < c ∧
        c ≤ max (e ⟨r - 1, hr1⟩).1 (e ⟨r, hr2⟩).1) ∧
      (∃ hc1 : c - 1 < N, ∃ hc2 : c < N,
        min (e.symm ⟨c - 1, hc1⟩).1 (e.symm ⟨c, hc2⟩).1 < r ∧
        r ≤ max (e.symm ⟨c - 1, hc1⟩).1 (e.symm ⟨c, hc2⟩).1) := by
  have hne : (e r₁).1 ≠ (e r₂).1 := by
    intro h
    have : r₁ = r₂ := e.injective (Fin.ext h)
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases exists_crossing_lt e hr hlt with ⟨r, c, h1, h2, h3, h4, h5, h6⟩
    exact ⟨r, c, h1, h2, by omega, by omega, h5, h6⟩
  · let e' : Fin N ≃ Fin N := e.trans Fin.revPerm
    have he'_val : ∀ x : Fin N, (e' x).1 = N - 1 - (e x).1 := by
      intro x
      simp only [e', Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
      omega
    have he'_symm : ∀ y : Fin N, e'.symm y = e.symm (Fin.rev y) := by
      intro y
      simp only [e', Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    have hlt' : (e' r₁).1 < (e' r₂).1 := by
      rw [he'_val, he'_val]
      have := (e r₁).isLt
      have := (e r₂).isLt
      omega
    rcases exists_crossing_lt e' hr hlt' with
      ⟨r, c', h1, h2, h3, h4, ⟨hr1, hr2, h5a, h5b⟩, ⟨hc1', hc2', h6a, h6b⟩⟩
    rw [he'_val] at h3 h4 h5a h5b
    rw [he'_val] at h5a h5b
    have hr1lt := (e r₁).isLt
    have hr2lt := (e r₂).isLt
    have hlt_a := (e ⟨r - 1, hr1⟩).isLt
    have hlt_b := (e ⟨r, hr2⟩).isLt
    let c : ℕ := N - c'
    have hc1 : c - 1 < N := by omega
    have hc2 : c < N := by omega
    have hrev1 : Fin.rev (⟨c', hc2'⟩ : Fin N) = ⟨c - 1, hc1⟩ := by
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    have hrev2 : Fin.rev (⟨c' - 1, hc1'⟩ : Fin N) = ⟨c, hc2⟩ := by
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    rw [he'_symm, he'_symm, hrev1, hrev2] at h6a h6b
    refine ⟨r, c, h1, h2, by omega, by omega, ⟨hr1, hr2, by omega, by omega⟩,
      ⟨hc1, hc2, by omega, by omega⟩⟩

private lemma exists_start_le (P : ℕ → Prop) :
    ∀ j : ℕ, P j → P 0 ∨ ∃ c ∈ Finset.Icc 1 j, P c ∧ ¬ P (c - 1) := by
  intro j
  induction j with
  | zero =>
    intro h0
    exact Or.inl h0
  | succ j ih =>
    intro hj1
    by_cases hj : P j
    · rcases ih hj with h0 | ⟨c, hc, hPc, hPprev⟩
      · exact Or.inl h0
      · have hcb := Finset.mem_Icc.mp hc
        exact Or.inr ⟨c, Finset.mem_Icc.mpr ⟨hcb.1, by omega⟩, hPc, hPprev⟩
    · exact Or.inr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hj1, by simpa using hj⟩

private lemma exists_start_between (P : ℕ → Prop) {a b : ℕ} (hab : a < b)
    (ha : ¬ P a) (hb : P b) :
    ∃ c ∈ Finset.Icc (a + 1) b, P c ∧ ¬ P (c - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero =>
    exact ⟨a + 1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, hb, by simpa using ha⟩
  | succ d ih =>
    by_cases hprev : P (a + 1 + d)
    · rcases ih hprev with ⟨c, hc, hPc, hPprev⟩
      have hcb := Finset.mem_Icc.mp hc
      exact ⟨c, Finset.mem_Icc.mpr ⟨hcb.1, by omega⟩, hPc, hPprev⟩
    · refine ⟨a + 1 + (d + 1), Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hb, ?_⟩
      simpa [show a + 1 + (d + 1) - 1 = a + 1 + d by omega] using hprev

private lemma sum_indicator_ge_two {s : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) (hPx : P x) (hPy : P y) :
    2 ≤ ∑ z ∈ s, if P z then 1 else 0 := by
  have hsub : ({x, y} : Finset ℕ) ⊆ s := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset (f := fun z => if P z then 1 else 0) hsub
  rw [Finset.sum_pair hxy, if_pos hPx, if_pos hPy] at hle
  exact hle

private lemma sum_indicator_ge_one {s : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    {x : ℕ} (hx : x ∈ s) (hPx : P x) :
    1 ≤ ∑ z ∈ s, if P z then 1 else 0 := by
  have hle := Finset.single_le_sum (f := fun z => if P z then 1 else 0)
    (fun _ _ => Nat.zero_le _) hx
  dsimp only at hle
  rw [if_pos hPx] at hle
  exact hle

private def hwallGen {N : ℕ} {α : Type*} (rect : Fin N × Fin N → α) (r c : ℕ) : Prop :=
  ∃ hr1 : r - 1 < N, ∃ hr2 : r < N, ∃ hc : c < N,
    rect (⟨r - 1, hr1⟩, ⟨c, hc⟩) ≠ rect (⟨r, hr2⟩, ⟨c, hc⟩)

private def vwallGen {N : ℕ} {α : Type*} (rect : Fin N × Fin N → α) (r c : ℕ) : Prop :=
  ∃ hr : r < N, ∃ hc1 : c - 1 < N, ∃ hc2 : c < N,
    rect (⟨r, hr⟩, ⟨c - 1, hc1⟩) ≠ rect (⟨r, hr⟩, ⟨c, hc2⟩)

private def bhGen {N : ℕ} {α : Type*} (rect : Fin N × Fin N → α) (r c : ℕ) : Prop :=
  (hwallGen rect r c ∧ ¬ hwallGen rect r (c - 1)) ∨
  (hwallGen rect r (c - 1) ∧ hwallGen rect r c ∧ vwallGen rect (r - 1) c ∧ vwallGen rect r c)

private def bvGen {N : ℕ} {α : Type*} (rect : Fin N × Fin N → α) (r c : ℕ) : Prop :=
  vwallGen rect r c ∧ ¬ vwallGen rect (r - 1) c

open Classical in
private lemma topLeft_card_eq {N k : ℕ}
    (lo hi : Fin k → Fin N × Fin N) (hlo : ∀ t, lo t ≤ hi t)
    (e : Fin N ≃ Fin N) (rect : Fin N × Fin N → Fin k ⊕ Fin N)
    (hrect_inr : ∀ p r₀, rect p = Sum.inr r₀ ↔ p = (r₀, e r₀))
    (hrect_inl : ∀ p t, rect p = Sum.inl t ↔ p ∈ Set.Icc (lo t) (hi t)) :
    #(Finset.univ.filter fun p : Fin N × Fin N =>
      (p.1.1 = 0 ∨ hwallGen rect p.1.1 p.2.1) ∧ (p.2.1 = 0 ∨ vwallGen rect p.1.1 p.2.1)) =
    k + N := by
  have hhwall : ∀ {r c : ℕ} (hr1 : r - 1 < N) (hr2 : r < N) (hc : c < N),
      hwallGen rect r c ↔ rect (⟨r - 1, hr1⟩, ⟨c, hc⟩) ≠ rect (⟨r, hr2⟩, ⟨c, hc⟩) := by
    intro r c hr1 hr2 hc
    exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨hr1, hr2, hc, h⟩⟩
  have hvwall : ∀ {r c : ℕ} (hr : r < N) (hc1 : c - 1 < N) (hc2 : c < N),
      vwallGen rect r c ↔ rect (⟨r, hr⟩, ⟨c - 1, hc1⟩) ≠ rect (⟨r, hr⟩, ⟨c, hc2⟩) := by
    intro r c hr hc1 hc2
    exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨hr, hc1, hc2, h⟩⟩
  have hcard_sum : Fintype.card (Fin k ⊕ Fin N) = k + N := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  rw [← hcard_sum, ← Finset.card_univ]
  refine Finset.card_bij (fun p _ => rect p) (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have hTL1 := (Finset.mem_filter.mp hp₁).2
    have hTL2 := (Finset.mem_filter.mp hp₂).2
    have huniq : ∀ (p : Fin N × Fin N),
        (p.1.1 = 0 ∨ hwallGen rect p.1.1 p.2.1) ∧ (p.2.1 = 0 ∨ vwallGen rect p.1.1 p.2.1) →
        ∀ u, rect p = u →
        (∀ t, u = Sum.inl t → p = lo t) ∧ (∀ r₀, u = Sum.inr r₀ → p = (r₀, e r₀)) := by
      intro p hTL u hru
      constructor
      · intro t ht
        rw [ht] at hru
        have hmem : p ∈ Set.Icc (lo t) (hi t) := (hrect_inl p t).mp hru
        have hp1 : p.1 = (lo t).1 := by
          by_contra hne
          have hlt : (lo t).1.1 < p.1.1 := by
            have hle : (lo t).1.1 ≤ p.1.1 := hmem.1.1
            have hne' : p.1.1 ≠ (lo t).1.1 := fun h => hne (Fin.ext h)
            omega
          rcases hTL.1 with h0 | hw
          · omega
          · have hr1 : p.1.1 - 1 < N := by have := p.1.isLt; omega
            rw [hhwall hr1 p.1.isLt p.2.isLt] at hw
            have hprev_mem : (⟨p.1.1 - 1, hr1⟩, p.2) ∈ Set.Icc (lo t) (hi t) :=
              ⟨⟨by show (lo t).1.1 ≤ p.1.1 - 1; omega, hmem.1.2⟩,
               ⟨by show p.1.1 - 1 ≤ (hi t).1.1; have := hmem.2.1; change p.1.1 ≤ _ at this; omega,
                hmem.2.2⟩⟩
            exact hw (((hrect_inl _ t).mpr hprev_mem).trans hru.symm)
        have hp2 : p.2 = (lo t).2 := by
          by_contra hne
          have hlt : (lo t).2.1 < p.2.1 := by
            have hle : (lo t).2.1 ≤ p.2.1 := hmem.1.2
            have hne' : p.2.1 ≠ (lo t).2.1 := fun h => hne (Fin.ext h)
            omega
          rcases hTL.2 with h0 | vw
          · omega
          · have hc1 : p.2.1 - 1 < N := by have := p.2.isLt; omega
            rw [hvwall p.1.isLt hc1 p.2.isLt] at vw
            have hprev_mem : (p.1, ⟨p.2.1 - 1, hc1⟩) ∈ Set.Icc (lo t) (hi t) :=
              ⟨⟨hmem.1.1, by show (lo t).2.1 ≤ p.2.1 - 1; omega⟩,
               ⟨hmem.2.1,
                by show p.2.1 - 1 ≤ (hi t).2.1; have := hmem.2.2; change p.2.1 ≤ _ at this; omega⟩⟩
            exact vw (((hrect_inl _ t).mpr hprev_mem).trans hru.symm)
        exact Prod.ext hp1 hp2
      · intro r₀ hr₀
        rw [hr₀] at hru
        exact (hrect_inr p r₀).mp hru
    cases hu : rect p₁ with
    | inl t =>
      exact ((huniq p₁ hTL1 _ hu).1 t rfl).trans ((huniq p₂ hTL2 _ (heq.symm.trans hu)).1 t rfl).symm
    | inr r₀ =>
      exact ((huniq p₁ hTL1 _ hu).2 r₀ rfl).trans ((huniq p₂ hTL2 _ (heq.symm.trans hu)).2 r₀ rfl).symm
  · intro u _
    cases u with
    | inl t =>
      let p := lo t
      have hp_mem : p ∈ Set.Icc (lo t) (hi t) := ⟨le_rfl, hlo t⟩
      have hrect_p : rect p = Sum.inl t := (hrect_inl p t).mpr hp_mem
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩, hrect_p⟩
      constructor
      · by_cases h0 : p.1.1 = 0
        · exact Or.inl h0
        · refine Or.inr ?_
          have hr1 : p.1.1 - 1 < N := by have := p.1.isLt; omega
          rw [hhwall hr1 p.1.isLt p.2.isLt, hrect_p]
          intro h
          have hmem' := (hrect_inl _ t).mp h
          have hle : p.1.1 ≤ p.1.1 - 1 := hmem'.1.1
          omega
      · by_cases h0 : p.2.1 = 0
        · exact Or.inl h0
        · refine Or.inr ?_
          have hc1 : p.2.1 - 1 < N := by have := p.2.isLt; omega
          rw [hvwall p.1.isLt hc1 p.2.isLt, hrect_p]
          intro h
          have hmem' := (hrect_inl _ t).mp h
          have hle : p.2.1 ≤ p.2.1 - 1 := hmem'.1.2
          omega
    | inr r₀ =>
      let p : Fin N × Fin N := (r₀, e r₀)
      have hrect_p : rect p = Sum.inr r₀ := (hrect_inr p r₀).mpr rfl
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩, hrect_p⟩
      constructor
      · by_cases h0 : p.1.1 = 0
        · exact Or.inl h0
        · refine Or.inr ?_
          have hr1 : p.1.1 - 1 < N := by have := p.1.isLt; omega
          rw [hhwall hr1 p.1.isLt p.2.isLt, hrect_p]
          intro h
          have heq' := (hrect_inr _ r₀).mp h
          have h1 : p.1.1 - 1 = r₀.1 := congrArg (fun q : Fin N × Fin N => q.1.1) heq'
          have h2 : p.1.1 = r₀.1 := rfl
          omega
      · by_cases h0 : p.2.1 = 0
        · exact Or.inl h0
        · refine Or.inr ?_
          have hc1 : p.2.1 - 1 < N := by have := p.2.isLt; omega
          rw [hvwall p.1.isLt hc1 p.2.isLt, hrect_p]
          intro h
          have heq' := (hrect_inr _ r₀).mp h
          have h1 : p.2.1 - 1 = (e r₀).1 := congrArg (fun q : Fin N × Fin N => q.2.1) heq'
          have h2 : p.2.1 = (e r₀).1 := rfl
          omega

open Classical in
private lemma topLeft_sum_decomp {N : ℕ} {α : Type*} (hN : 1 ≤ N)
    (rect : Fin N × Fin N → α)
    (hrect_prod : ∀ {i₁ i₂ j₁ j₂ : Fin N} {u : α},
      rect (i₁, j₂) = u → rect (i₂, j₁) = u → rect (i₂, j₂) = u) :
    #(Finset.univ.filter fun p : Fin N × Fin N =>
      (p.1.1 = 0 ∨ hwallGen rect p.1.1 p.2.1) ∧ (p.2.1 = 0 ∨ vwallGen rect p.1.1 p.2.1)) =
    1 +
    (∑ r ∈ Finset.Ico 1 N,
      ((if hwallGen rect r 0 then 1 else 0) +
        ∑ c ∈ Finset.Ico 1 N, if bhGen rect r c then 1 else 0)) +
    (∑ c ∈ Finset.Ico 1 N,
      ((if vwallGen rect 0 c then 1 else 0) +
        ∑ r ∈ Finset.Ico 1 N, if bvGen rect r c then 1 else 0)) := by
  have hhwall : ∀ {r c : ℕ} (hr1 : r - 1 < N) (hr2 : r < N) (hc : c < N),
      hwallGen rect r c ↔ rect (⟨r - 1, hr1⟩, ⟨c, hc⟩) ≠ rect (⟨r, hr2⟩, ⟨c, hc⟩) := by
    intro r c hr1 hr2 hc
    exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨hr1, hr2, hc, h⟩⟩
  have hvwall : ∀ {r c : ℕ} (hr : r < N) (hc1 : c - 1 < N) (hc2 : c < N),
      vwallGen rect r c ↔ rect (⟨r, hr⟩, ⟨c - 1, hc1⟩) ≠ rect (⟨r, hr⟩, ⟨c, hc2⟩) := by
    intro r c hr hc1 hc2
    exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨hr, hc1, hc2, h⟩⟩
  have h8pat : ∀ r ∈ Finset.Ico 1 N, ∀ c ∈ Finset.Ico 1 N,
      (if hwallGen rect r c ∧ vwallGen rect r c then (1 : ℕ) else 0) =
      (if bhGen rect r c then 1 else 0) + (if bvGen rect r c then 1 else 0) := by
    intro r hr c hc
    have hrb := Finset.mem_Ico.mp hr
    have hcb := Finset.mem_Ico.mp hc
    have hr1 : r - 1 < N := by omega
    have hr2 : r < N := hrb.2
    have hc1 : c - 1 < N := by omega
    have hc2 : c < N := hcb.2
    have hW := hhwall hr1 hr2 hc1
    have hE := hhwall hr1 hr2 hc2
    have hN' := hvwall hr1 hc1 hc2
    have hS := hvwall hr2 hc1 hc2
    have hforb1 : ¬ (hwallGen rect r c ∧ vwallGen rect r c ∧
        ¬ hwallGen rect r (c - 1) ∧ ¬ vwallGen rect (r - 1) c) := by
      rintro ⟨h1, _, h3, h4⟩
      rw [hW, not_not] at h3
      rw [hN', not_not] at h4
      rw [hE] at h1
      exact h1 (hrect_prod rfl (h3.symm.trans h4)).symm
    have hforb2 : ¬ (¬ hwallGen rect r c ∧ vwallGen rect r c ∧ ¬ vwallGen rect (r - 1) c) := by
      rintro ⟨h1, h2, h3⟩
      rw [hE, not_not] at h1
      rw [hN', not_not] at h3
      rw [hS] at h2
      exact h2 (hrect_prod (h3.trans h1) rfl)
    have hforb3 : ¬ (¬ vwallGen rect r c ∧ hwallGen rect r c ∧ ¬ hwallGen rect r (c - 1)) := by
      rintro ⟨h1, h2, h3⟩
      rw [hS, not_not] at h1
      rw [hW, not_not] at h3
      rw [hE] at h2
      exact h2 (hrect_prod rfl (h3.trans h1))
    dsimp only [bhGen, bvGen]
    by_cases hEc : hwallGen rect r c <;> by_cases hSc : vwallGen rect r c <;>
      by_cases hWc : hwallGen rect r (c - 1) <;> by_cases hNc : vwallGen rect (r - 1) c <;>
      simp_all
  have hsum_range_split : ∀ (G : ℕ → ℕ),
      ∑ x ∈ Finset.range N, G x = G 0 + ∑ x ∈ Finset.Ico 1 N, G x := by
    intro G
    have hset : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_insert (by simp)]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h2 : (∑ r : Fin N, ∑ c : Fin N,
      if (r.1 = 0 ∨ hwallGen rect r.1 c.1) ∧ (c.1 = 0 ∨ vwallGen rect r.1 c.1) then 1 else 0) =
      ∑ r ∈ Finset.range N, ∑ c ∈ Finset.range N,
        if (r = 0 ∨ hwallGen rect r c) ∧ (c = 0 ∨ vwallGen rect r c) then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
  rw [h2, hsum_range_split]
  have hrow0 : (∑ c ∈ Finset.range N,
      if (0 = 0 ∨ hwallGen rect 0 c) ∧ (c = 0 ∨ vwallGen rect 0 c) then 1 else 0) =
      1 + ∑ c ∈ Finset.Ico 1 N, if vwallGen rect 0 c then 1 else 0 := by
    rw [hsum_range_split]
    simp only [true_or, true_and, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcb := Finset.mem_Ico.mp hc
    simp only [show c ≠ 0 by omega, false_or]
  rw [hrow0]
  have hrows : (∑ r ∈ Finset.Ico 1 N, ∑ c ∈ Finset.range N,
      if (r = 0 ∨ hwallGen rect r c) ∧ (c = 0 ∨ vwallGen rect r c) then 1 else 0) =
      (∑ r ∈ Finset.Ico 1 N, if hwallGen rect r 0 then 1 else 0) +
      (∑ r ∈ Finset.Ico 1 N, ∑ c ∈ Finset.Ico 1 N, if bhGen rect r c then 1 else 0) +
      (∑ r ∈ Finset.Ico 1 N, ∑ c ∈ Finset.Ico 1 N, if bvGen rect r c then 1 else 0) := by
    have hstep : ∀ r ∈ Finset.Ico 1 N,
        (∑ c ∈ Finset.range N,
          if (r = 0 ∨ hwallGen rect r c) ∧ (c = 0 ∨ vwallGen rect r c) then 1 else 0) =
        (if hwallGen rect r 0 then 1 else 0) +
        (∑ c ∈ Finset.Ico 1 N, if bhGen rect r c then 1 else 0) +
        (∑ c ∈ Finset.Ico 1 N, if bvGen rect r c then 1 else 0) := by
      intro r hr
      have hrb := Finset.mem_Ico.mp hr
      rw [hsum_range_split]
      simp only [show r ≠ 0 by omega, false_or, true_or, and_true]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcb := Finset.mem_Ico.mp hc
      simp only [show c ≠ 0 by omega, false_or]
      exact h8pat r hr c hc
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hrows]
  have hcomm : (∑ r ∈ Finset.Ico 1 N, ∑ c ∈ Finset.Ico 1 N, if bvGen rect r c then 1 else 0) =
      ∑ c ∈ Finset.Ico 1 N, ∑ r ∈ Finset.Ico 1 N, if bvGen rect r c then 1 else 0 :=
    Finset.sum_comm
  rw [hcomm]
  simp only [Finset.sum_add_distrib]
  omega

open Classical in
private lemma lower_bound_gen {N k : ℕ} (hN : 1 ≤ N)
    (lo hi : Fin k → Fin N × Fin N)
    (hlo : ∀ t, lo t ≤ hi t)
    (hdisj : Pairwise (Disjoint on fun t => Set.Icc (lo t) (hi t)))
    (e : Fin N ≃ Fin N)
    (hcov : (⋃ t, Set.Icc (lo t) (hi t))ᶜ = Set.range fun i => (i, e i)) :
    ∃ A B : ℕ, N ≤ A * B ∧ N + A + B ≤ k + 3 := by
  have hex_tile : ∀ p : Fin N × Fin N, p.2 ≠ e p.1 → ∃ t : Fin k, p ∈ Set.Icc (lo t) (hi t) := by
    intro p hp
    have hnot : p ∉ (⋃ i, Set.Icc (lo i) (hi i))ᶜ := by
      rw [hcov]
      rintro ⟨i, hi'⟩
      have h1 : i = p.1 := congrArg Prod.fst hi'
      have h2 : e i = p.2 := congrArg Prod.snd hi'
      exact hp (h1 ▸ h2.symm)
    rw [Set.mem_compl_iff, not_not, Set.mem_iUnion] at hnot
    exact hnot
  let rect : Fin N × Fin N → Fin k ⊕ Fin N := fun p =>
    if h : p.2 = e p.1 then Sum.inr p.1
    else Sum.inl (Classical.choose (hex_tile p h))
  have hrect_inr : ∀ (p : Fin N × Fin N) (r₀ : Fin N), rect p = Sum.inr r₀ ↔ p = (r₀, e r₀) := by
    intro p r₀
    simp only [rect]
    split_ifs with h
    · simp only [Sum.inr.injEq]
      constructor
      · intro hr0; exact Prod.ext hr0 (h.trans (congrArg e hr0))
      · intro hp; exact congrArg Prod.fst hp
    · simp only [false_iff]
      intro hp
      exact h (by rw [hp])
  have hrect_inl : ∀ (p : Fin N × Fin N) (t : Fin k),
      rect p = Sum.inl t ↔ p ∈ Set.Icc (lo t) (hi t) := by
    intro p t
    simp only [rect]
    split_ifs with h
    · simp only [false_iff]
      intro hp
      have hmem : p ∈ (⋃ i, Set.Icc (lo i) (hi i)) := Set.mem_iUnion.mpr ⟨t, hp⟩
      have hrange : p ∈ Set.range fun i => (i, e i) := ⟨p.1, Prod.ext rfl h.symm⟩
      rw [← hcov] at hrange
      exact hrange hmem
    · simp only [Sum.inl.injEq]
      have hch : p ∈ Set.Icc (lo (Classical.choose (hex_tile p h)))
          (hi (Classical.choose (hex_tile p h))) :=
        Classical.choose_spec (hex_tile p h)
      constructor
      · intro heq; rw [← heq]; exact hch
      · intro hp
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hch hp
  have hrect_prod : ∀ {i₁ i₂ j₁ j₂ : Fin N} {u : Fin k ⊕ Fin N},
      rect (i₁, j₂) = u → rect (i₂, j₁) = u → rect (i₂, j₂) = u := by
    intro i₁ i₂ j₁ j₂ u h1 h2
    cases u with
    | inl t =>
      rw [hrect_inl] at h1 h2 ⊢
      exact ⟨⟨h2.1.1, h1.1.2⟩, ⟨h2.2.1, h1.2.2⟩⟩
    | inr r₀ =>
      rw [hrect_inr] at h1 h2 ⊢
      have hi : i₂ = r₀ := congrArg Prod.fst h2
      have hj : j₂ = e r₀ := congrArg Prod.snd h1
      exact Prod.ext hi hj
  have htotal_eq : k + N =
      1 +
      (∑ r ∈ Finset.Ico 1 N,
        ((if hwallGen rect r 0 then 1 else 0) +
          ∑ c ∈ Finset.Ico 1 N, if bhGen rect r c then 1 else 0)) +
      (∑ c ∈ Finset.Ico 1 N,
        ((if vwallGen rect 0 c then 1 else 0) +
          ∑ r ∈ Finset.Ico 1 N, if bvGen rect r c then 1 else 0)) := by
    rw [← topLeft_card_eq lo hi hlo e rect hrect_inr hrect_inl,
      topLeft_sum_decomp hN rect hrect_prod]
  let rowCount (r : ℕ) : ℕ :=
    (if hwallGen rect r 0 then 1 else 0) + ∑ c ∈ Finset.Ico 1 N, if bhGen rect r c then 1 else 0
  let colCount (c : ℕ) : ℕ :=
    (if vwallGen rect 0 c then 1 else 0) + ∑ r ∈ Finset.Ico 1 N, if bvGen rect r c then 1 else 0
  have hhwall_hole_bot : ∀ {r : ℕ} (hr1 : r - 1 < N) (hr2 : r < N), 1 ≤ r →
      hwallGen rect r (e ⟨r - 1, hr1⟩).1 := by
    intro r hr1 hr2 hrge
    refine ⟨hr1, hr2, (e ⟨r - 1, hr1⟩).isLt, ?_⟩
    have h1 : rect (⟨r - 1, hr1⟩, e ⟨r - 1, hr1⟩) = Sum.inr ⟨r - 1, hr1⟩ :=
      (hrect_inr _ _).mpr rfl
    rw [h1]
    intro h2
    have heq := (hrect_inr _ _).mp h2.symm
    have hval : r = r - 1 := congrArg (fun q : Fin N × Fin N => q.1.1) heq
    omega
  have hhwall_hole_top : ∀ {r : ℕ} (hr1 : r - 1 < N) (hr2 : r < N), 1 ≤ r →
      hwallGen rect r (e ⟨r, hr2⟩).1 := by
    intro r hr1 hr2 hrge
    refine ⟨hr1, hr2, (e ⟨r, hr2⟩).isLt, ?_⟩
    have h1 : rect (⟨r, hr2⟩, e ⟨r, hr2⟩) = Sum.inr ⟨r, hr2⟩ :=
      (hrect_inr _ _).mpr rfl
    rw [h1]
    intro h2
    have heq := (hrect_inr _ _).mp h2
    have hval : r - 1 = r := congrArg (fun q : Fin N × Fin N => q.1.1) heq
    omega
  have hvwall_hole_right : ∀ {c : ℕ} (hc1 : c - 1 < N) (hc2 : c < N), 1 ≤ c →
      vwallGen rect (e.symm ⟨c - 1, hc1⟩).1 c := by
    intro c hc1 hc2 hcge
    refine ⟨(e.symm ⟨c - 1, hc1⟩).isLt, hc1, hc2, ?_⟩
    have h1 : rect (e.symm ⟨c - 1, hc1⟩, ⟨c - 1, hc1⟩) = Sum.inr (e.symm ⟨c - 1, hc1⟩) :=
      (hrect_inr _ _).mpr (Prod.ext rfl (Equiv.apply_symm_apply e _).symm)
    rw [h1]
    intro h2
    have heq := (hrect_inr _ _).mp h2.symm
    have hval : c = c - 1 := by
      have := congrArg (fun q : Fin N × Fin N => q.2.1) heq
      simp only [Equiv.apply_symm_apply] at this
      exact this
    omega
  have hvwall_hole_left : ∀ {c : ℕ} (hc1 : c - 1 < N) (hc2 : c < N), 1 ≤ c →
      vwallGen rect (e.symm ⟨c, hc2⟩).1 c := by
    intro c hc1 hc2 hcge
    refine ⟨(e.symm ⟨c, hc2⟩).isLt, hc1, hc2, ?_⟩
    have h1 : rect (e.symm ⟨c, hc2⟩, ⟨c, hc2⟩) = Sum.inr (e.symm ⟨c, hc2⟩) :=
      (hrect_inr _ _).mpr (Prod.ext rfl (Equiv.apply_symm_apply e _).symm)
    rw [h1]
    intro h2
    have heq := (hrect_inr _ _).mp h2
    have hval : c - 1 = c := by
      have := congrArg (fun q : Fin N × Fin N => q.2.1) heq
      simp only [Equiv.apply_symm_apply] at this
      exact this
    omega
  let isBadH (r : ℕ) : Prop :=
    ∃ hr1 : r - 1 < N, ∃ hr2 : r < N,
      ∃ c : ℕ, min (e ⟨r - 1, hr1⟩).1 (e ⟨r, hr2⟩).1 < c ∧
        c ≤ max (e ⟨r - 1, hr1⟩).1 (e ⟨r, hr2⟩).1 ∧
        ¬ (hwallGen rect r (c - 1) ∧ hwallGen rect r c ∧
           ¬ (vwallGen rect (r - 1) c ∧ vwallGen rect r c))
  let isBadV (c : ℕ) : Prop :=
    ∃ hc1 : c - 1 < N, ∃ hc2 : c < N,
      ∃ r : ℕ, min (e.symm ⟨c - 1, hc1⟩).1 (e.symm ⟨c, hc2⟩).1 < r ∧
        r ≤ max (e.symm ⟨c - 1, hc1⟩).1 (e.symm ⟨c, hc2⟩).1 ∧
        ¬ (vwallGen rect (r - 1) c ∧ vwallGen rect r c)
  have hrow_ge : ∀ r ∈ Finset.Ico 1 N, 1 + (if isBadH r then 1 else 0) ≤ rowCount r := by
    intro r hr
    have hrb := Finset.mem_Ico.mp hr
    have hr1 : r - 1 < N := by omega
    have hr2 : r < N := hrb.2
    have htop := hhwall_hole_top hr1 hr2 hrb.1
    have hbot := hhwall_hole_bot hr1 hr2 hrb.1
    by_cases hbad : isBadH r
    · rw [if_pos hbad]
      rcases hbad with ⟨_, _, c₀, hc₀_lo, hc₀_hi, hnot⟩
      let j₁ := min (e ⟨r - 1, hr1⟩).1 (e ⟨r, hr2⟩).1
      let j₂ := max (e ⟨r - 1, hr1⟩).1 (e ⟨r, hr2⟩).1
      have hj₁ : hwallGen rect r j₁ := by
        dsimp only [j₁]
        rcases le_total (e ⟨r - 1, hr1⟩).1 (e ⟨r, hr2⟩).1 with hle | hle
        · rw [min_eq_left hle]; exact hbot
        · rw [min_eq_right hle]; exact htop
      have hj₂ : hwallGen rect r j₂ := by
        dsimp only [j₂]
        rcases le_total (e ⟨r - 1, hr1⟩).1 (e ⟨r, hr2⟩).1 with hle | hle
        · rw [max_eq_right hle]; exact htop
        · rw [max_eq_left hle]; exact hbot
      have hj₂_lt : j₂ < N := max_lt (e ⟨r - 1, hr1⟩).isLt (e ⟨r, hr2⟩).isLt
      have hstart1 := exists_start_le (fun j => hwallGen rect r j) j₁ hj₁
      have htwo_of_bh : ∀ c₂ : ℕ, j₁ < c₂ → c₂ < N → bhGen rect r c₂ → 2 ≤ rowCount r := by
        intro c₂ hc₂_gt hc₂_lt hbh2
        have hc₂_mem : c₂ ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, hc₂_lt⟩
        rcases hstart1 with h0 | ⟨c₁, hc₁_mem, hhc₁, hnhc₁⟩
        · dsimp only [rowCount]
          rw [if_pos h0]
          have h1 := sum_indicator_ge_one hc₂_mem hbh2
          omega
        · have hc₁b := Finset.mem_Icc.mp hc₁_mem
          have hc₁_mem' : c₁ ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hc₁b.1, by omega⟩
          have h2 := sum_indicator_ge_two hc₁_mem' hc₂_mem (by omega)
            (Or.inl ⟨hhc₁, hnhc₁⟩ : bhGen rect r c₁) hbh2
          dsimp only [rowCount]
          omega
      by_cases hprev : hwallGen rect r (c₀ - 1)
      · by_cases hcur : hwallGen rect r c₀
        · have hvboth : vwallGen rect (r - 1) c₀ ∧ vwallGen rect r c₀ := by
            by_contra hvnot
            exact hnot ⟨hprev, hcur, hvnot⟩
          exact htwo_of_bh c₀ hc₀_lo (by omega) (Or.inr ⟨hprev, hcur, hvboth.1, hvboth.2⟩)
        · have hc₀_lt_j₂ : c₀ < j₂ := by
            have : c₀ ≠ j₂ := fun h => hcur (h ▸ hj₂)
            omega
          rcases exists_start_between (fun j => hwallGen rect r j) hc₀_lt_j₂ hcur hj₂ with
            ⟨c₂, hc₂_mem, hhc₂, hnhc₂⟩
          have hc₂b := Finset.mem_Icc.mp hc₂_mem
          exact htwo_of_bh c₂ (by omega) (by omega) (Or.inl ⟨hhc₂, hnhc₂⟩)
      · have hprev_lt_j₂ : c₀ - 1 < j₂ := by omega
        rcases exists_start_between (fun j => hwallGen rect r j) hprev_lt_j₂ hprev hj₂ with
          ⟨c₂, hc₂_mem, hhc₂, hnhc₂⟩
        have hc₂b := Finset.mem_Icc.mp hc₂_mem
        exact htwo_of_bh c₂ (by omega) (by omega) (Or.inl ⟨hhc₂, hnhc₂⟩)
    · rw [if_neg hbad]
      rcases exists_start_le (fun j => hwallGen rect r j) (e ⟨r, hr2⟩).1 htop with
        h0 | ⟨c₁, hc₁_mem, hhc₁, hnhc₁⟩
      · dsimp only [rowCount]
        rw [if_pos h0]
        omega
      · have hc₁b := Finset.mem_Icc.mp hc₁_mem
        have hc₁_mem' : c₁ ∈ Finset.Ico 1 N :=
          Finset.mem_Ico.mpr ⟨hc₁b.1, lt_of_le_of_lt hc₁b.2 (e ⟨r, hr2⟩).isLt⟩
        have h1 := sum_indicator_ge_one (P := fun c => bhGen rect r c) hc₁_mem' (Or.inl ⟨hhc₁, hnhc₁⟩)
        dsimp only at h1
        dsimp only [rowCount]
        omega
  have hcol_ge : ∀ c ∈ Finset.Ico 1 N, 1 + (if isBadV c then 1 else 0) ≤ colCount c := by
    intro c hc
    have hcb := Finset.mem_Ico.mp hc
    have hc1 : c - 1 < N := by omega
    have hc2 : c < N := hcb.2
    have hleft := hvwall_hole_left hc1 hc2 hcb.1
    have hright := hvwall_hole_right hc1 hc2 hcb.1
    by_cases hbad : isBadV c
    · rw [if_pos hbad]
      rcases hbad with ⟨_, _, r₀, hr₀_lo, hr₀_hi, hnot⟩
      let i₁ := min (e.symm ⟨c - 1, hc1⟩).1 (e.symm ⟨c, hc2⟩).1
      let i₂ := max (e.symm ⟨c - 1, hc1⟩).1 (e.symm ⟨c, hc2⟩).1
      have hi₁ : vwallGen rect i₁ c := by
        dsimp only [i₁]
        rcases le_total (e.symm ⟨c - 1, hc1⟩).1 (e.symm ⟨c, hc2⟩).1 with hle | hle
        · rw [min_eq_left hle]; exact hright
        · rw [min_eq_right hle]; exact hleft
      have hi₂ : vwallGen rect i₂ c := by
        dsimp only [i₂]
        rcases le_total (e.symm ⟨c - 1, hc1⟩).1 (e.symm ⟨c, hc2⟩).1 with hle | hle
        · rw [max_eq_right hle]; exact hleft
        · rw [max_eq_left hle]; exact hright
      have hi₂_lt : i₂ < N := max_lt (e.symm ⟨c - 1, hc1⟩).isLt (e.symm ⟨c, hc2⟩).isLt
      have hstart1 := exists_start_le (fun i => vwallGen rect i c) i₁ hi₁
      have htwo_of_bv : ∀ r₂ : ℕ, i₁ < r₂ → r₂ < N → bvGen rect r₂ c → 2 ≤ colCount c := by
        intro r₂ hr₂_gt hr₂_lt hbv2
        have hr₂_mem : r₂ ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, hr₂_lt⟩
        rcases hstart1 with h0 | ⟨r₁, hr₁_mem, hvr₁, hnvr₁⟩
        · dsimp only [colCount]
          rw [if_pos h0]
          have h1 := sum_indicator_ge_one (P := fun i => bvGen rect i c) hr₂_mem hbv2
          dsimp only at h1
          omega
        · have hr₁b := Finset.mem_Icc.mp hr₁_mem
          have hr₁_mem' : r₁ ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hr₁b.1, by omega⟩
          have h2 := sum_indicator_ge_two (P := fun i => bvGen rect i c) hr₁_mem' hr₂_mem (by omega)
            ⟨hvr₁, hnvr₁⟩ hbv2
          dsimp only at h2
          dsimp only [colCount]
          omega
      by_cases hprev : vwallGen rect (r₀ - 1) c
      · have hcur : ¬ vwallGen rect r₀ c := fun h => hnot ⟨hprev, h⟩
        have hr₀_lt_i₂ : r₀ < i₂ := by
          have : r₀ ≠ i₂ := fun h => hcur (h ▸ hi₂)
          omega
        rcases exists_start_between (fun i => vwallGen rect i c) hr₀_lt_i₂ hcur hi₂ with
          ⟨r₂, hr₂_mem, hvr₂, hnvr₂⟩
        have hr₂b := Finset.mem_Icc.mp hr₂_mem
        exact htwo_of_bv r₂ (by omega) (by omega) ⟨hvr₂, hnvr₂⟩
      · have hprev_lt_i₂ : r₀ - 1 < i₂ := by omega
        rcases exists_start_between (fun i => vwallGen rect i c) hprev_lt_i₂ hprev hi₂ with
          ⟨r₂, hr₂_mem, hvr₂, hnvr₂⟩
        have hr₂b := Finset.mem_Icc.mp hr₂_mem
        exact htwo_of_bv r₂ (by omega) (by omega) ⟨hvr₂, hnvr₂⟩
    · rw [if_neg hbad]
      rcases exists_start_le (fun i => vwallGen rect i c) (e.symm ⟨c, hc2⟩).1 hleft with
        h0 | ⟨r₁, hr₁_mem, hvr₁, hnvr₁⟩
      · dsimp only [colCount]
        rw [if_pos h0]
        omega
      · have hr₁b := Finset.mem_Icc.mp hr₁_mem
        have hr₁_mem' : r₁ ∈ Finset.Ico 1 N :=
          Finset.mem_Ico.mpr ⟨hr₁b.1, lt_of_le_of_lt hr₁b.2 (e.symm ⟨c, hc2⟩).isLt⟩
        have h1 := sum_indicator_ge_one (P := fun i => bvGen rect i c) hr₁_mem' ⟨hvr₁, hnvr₁⟩
        dsimp only at h1
        dsimp only [colCount]
        omega
  let BadH : Finset ℕ := (Finset.Ico 1 N).filter isBadH
  let BadV : Finset ℕ := (Finset.Ico 1 N).filter isBadV
  have hsum_rows : (N - 1) + #BadH ≤ ∑ r ∈ Finset.Ico 1 N, rowCount r := by
    have h := Finset.sum_le_sum hrow_ge
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.card_Ico, ← Finset.card_filter] at h
    exact h
  have hsum_cols : (N - 1) + #BadV ≤ ∑ c ∈ Finset.Ico 1 N, colCount c := by
    have h := Finset.sum_le_sum hcol_ge
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.card_Ico, ← Finset.card_filter] at h
    exact h
  let A : ℕ := #BadH + 1
  let B : ℕ := #BadV + 1
  have hAB_sum : N + A + B ≤ k + 3 := by
    dsimp only [A, B, rowCount, colCount] at *
    omega
  let bandH (r : Fin N) : Fin A :=
    ⟨#((Finset.Icc 1 r.1).filter isBadH), by
      have hsub : (Finset.Icc 1 r.1).filter isBadH ⊆ BadH := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxIcc, hxb⟩
        have hxb' := Finset.mem_Icc.mp hxIcc
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hxb'.1, lt_of_le_of_lt hxb'.2 r.isLt⟩, hxb⟩
      have hle := Finset.card_le_card hsub
      dsimp only [A]
      omega⟩
  let bandV (c : Fin N) : Fin B :=
    ⟨#((Finset.Icc 1 c.1).filter isBadV), by
      have hsub : (Finset.Icc 1 c.1).filter isBadV ⊆ BadV := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxIcc, hxb⟩
        have hxb' := Finset.mem_Icc.mp hxIcc
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hxb'.1, lt_of_le_of_lt hxb'.2 c.isLt⟩, hxb⟩
      have hle := Finset.card_le_card hsub
      dsimp only [B]
      omega⟩
  let Φ : Fin N → Fin A × Fin B := fun r => (bandH r, bandV (e r))
  have hband_good : ∀ (P : ℕ → Prop) [DecidablePred P] {x y : ℕ}, x < y →
      #((Finset.Icc 1 x).filter P) = #((Finset.Icc 1 y).filter P) →
      ∀ z : ℕ, x < z → z ≤ y → ¬ P z := by
    intro P _ x y hxy hcard z hxz hzy hPz
    have hsub : (Finset.Icc 1 x).filter P ⊆ (Finset.Icc 1 y).filter P := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwIcc, hPw⟩
      have hwb := Finset.mem_Icc.mp hwIcc
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hwb.1, by omega⟩, hPw⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hz_mem : z ∈ (Finset.Icc 1 y).filter P :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hzy⟩, hPz⟩
    rw [← heq] at hz_mem
    have hzb := Finset.mem_Icc.mp (Finset.mem_filter.mp hz_mem).1
    omega
  have hΦ_inj : Function.Injective Φ := by
    intro r₁ r₂ hΦ
    by_contra hne
    have hval_ne : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
    have horder : ∀ (u v : Fin N), u.1 < v.1 → Φ u = Φ v → False := by
      intro u v huv hΦuv
      have hH_eq : #((Finset.Icc 1 u.1).filter isBadH) = #((Finset.Icc 1 v.1).filter isBadH) :=
        congrArg (fun p : Fin A × Fin B => p.1.1) hΦuv
      have hV_eq : #((Finset.Icc 1 (e u).1).filter isBadV) = #((Finset.Icc 1 (e v).1).filter isBadV) :=
        congrArg (fun p : Fin A × Fin B => p.2.1) hΦuv
      rcases exists_crossing e huv with
        ⟨r, c, hr_lo, hr_hi, hc_lo, hc_hi, ⟨hr1, hr2, h5a, h5b⟩, ⟨hc1, hc2, h6a, h6b⟩⟩
      have hgoodH : ¬ isBadH r := hband_good isBadH huv hH_eq r hr_lo hr_hi
      have hgoodV : ¬ isBadV c := by
        have hene : (e u).1 ≠ (e v).1 := by
          intro h
          have : u = v := e.injective (Fin.ext h)
          omega
        rcases lt_or_gt_of_ne hene with hlt | hgt
        · exact hband_good isBadV hlt hV_eq c (by omega) (by omega)
        · exact hband_good isBadV hgt hV_eq.symm c (by omega) (by omega)
      have hv_both : vwallGen rect (r - 1) c ∧ vwallGen rect r c := by
        by_contra hnotv
        exact hgoodV ⟨hc1, hc2, r, h6a, h6b, hnotv⟩
      exact hgoodH ⟨hr1, hr2, c, h5a, h5b, fun ⟨_, _, hnot⟩ => hnot hv_both⟩
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact horder r₁ r₂ hlt hΦ
    · exact horder r₂ r₁ hgt hΦ.symm
  have hprod_ge : N ≤ A * B := by
    have hcard := Fintype.card_le_of_injective Φ hΦ_inj
    simpa only [Fintype.card_fin, Fintype.card_prod] using hcard
  exact ⟨A, B, hprod_ge, hAB_sum⟩

private lemma lower_bound {k : ℕ} (tiles : Fin k → Tile)
    (hdisj : Pairwise (Disjoint on fun i => (tiles i).cells))
    (e : Fin 2025 ≃ Fin 2025)
    (hcov : (⋃ i, (tiles i).cells)ᶜ = Set.range fun i => (i, e i)) :
    2112 ≤ k := by
  rcases lower_bound_gen (by omega : 1 ≤ 2025)
      (fun i => (tiles i).lowerLeft) (fun i => (tiles i).upperRight)
      (fun i => (tiles i).below_left) hdisj e hcov with ⟨A, B, hprod, hsum⟩
  have hAB_ge_90 : 90 ≤ A + B := by
    by_contra hlt
    have hle : A + B ≤ 89 := by omega
    have hsq : 4 * (A * B) ≤ (A + B) * (A + B) := by
      have : (0 : ℤ) ≤ ((A : ℤ) - (B : ℤ)) * ((A : ℤ) - (B : ℤ)) := mul_self_nonneg _
      have hlin : (4 : ℤ) * ((A : ℤ) * (B : ℤ)) ≤ ((A : ℤ) + (B : ℤ)) * ((A : ℤ) + (B : ℤ)) := by
        linarith
      exact_mod_cast hlin
    nlinarith
  omega

-- Upper bound construction for N = 2025 = 45^2 with k = 2112 tiles.
private abbrev TileIdx : Type :=
  (Fin 44 × Fin 44) ⊕ Fin 44 ⊕ Fin 44 ⊕ Fin 44 ⊕ Fin 44

private def mkTile (r1 c1 r2 c2 : ℕ) (h1 : r1 ≤ r2) (h2 : r2 < 2025)
    (h3 : c1 ≤ c2) (h4 : c2 < 2025) : Tile :=
  ⟨(⟨r1, by omega⟩, ⟨c1, by omega⟩), (⟨r2, h2⟩, ⟨c2, h4⟩), ⟨h1, h3⟩⟩

private def tileOf : TileIdx → Tile
  | Sum.inl (a, b) =>
      mkTile (45 * a.1 + b.1 + 1) (45 * b.1 + 44 - a.1)
        (45 * a.1 + b.1 + 45) (45 * (b.1 + 1) + 43 - a.1)
        (by omega) (by have := a.isLt; have := b.isLt; omega)
        (by have := a.isLt; omega) (by have := a.isLt; have := b.isLt; omega)
  | Sum.inr (Sum.inl a) =>
      mkTile (45 * a.1) 0 (45 * a.1 + 44) (43 - a.1)
        (by omega) (by have := a.isLt; omega)
        (by omega) (by have := a.isLt; omega)
  | Sum.inr (Sum.inr (Sum.inl b)) =>
      mkTile b.1 (45 * (b.1 + 1)) b.1 2024
        le_rfl (by have := b.isLt; omega)
        (by have := b.isLt; omega) (by omega)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl a))) =>
      mkTile (45 * (a.1 + 1)) (2024 - a.1) (45 * (a.1 + 1) + 44) 2024
        (by omega) (by have := a.isLt; omega)
        (by omega) (by omega)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) =>
      mkTile (1981 + b.1) 0 (1981 + b.1) (45 * (b.1 + 1) - 1)
        le_rfl (by have := b.isLt; omega)
        (by omega) (by have := b.isLt; omega)

private def perm : Fin 2025 ≃ Fin 2025 where
  toFun i := ⟨45 * (i.1 % 45) + (44 - i.1 / 45), by have := i.isLt; omega⟩
  invFun j := ⟨45 * (44 - j.1 % 45) + (j.1 / 45), by have := j.isLt; omega⟩
  left_inv i := Fin.ext (by dsimp only; have := i.isLt; omega)
  right_inv j := Fin.ext (by dsimp only; have := j.isLt; omega)

private lemma perm_val (i : Fin 2025) :
    (perm i).1 = 45 * (i.1 % 45) + (44 - i.1 / 45) := rfl

private def owner (p : Cell) : Option TileIdx :=
  let q := p.1.1 / 45
  let r := p.1.1 % 45
  let s := p.2.1 / 45
  let u := p.2.1 % 45
  if h1 : q + u < 44 ∧ s ≤ r then
    if hs : s = 0 then some (Sum.inr (Sum.inl ⟨q, by omega⟩))
    else some (Sum.inl (⟨q, by omega⟩, ⟨s - 1, by have := p.2.isLt; omega⟩))
  else if h2 : 44 < q + u ∧ r ≤ s then
    if hs : s = 44 then
      some (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨q - 1, by have := p.1.isLt; omega⟩))))
    else
      some (Sum.inl (⟨q - 1, by have := p.1.isLt; omega⟩, ⟨s, by have := p.2.isLt; omega⟩))
  else if h3 : s < r ∧ 44 ≤ q + u then
    if hq : q = 44 then
      some (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨r - 1, by omega⟩))))
    else
      some (Sum.inl (⟨q, by have := p.1.isLt; omega⟩, ⟨s, by have := p.2.isLt; omega⟩))
  else if h4 : r < s ∧ q + u ≤ 44 then
    if hq : q = 0 then
      some (Sum.inr (Sum.inr (Sum.inl ⟨r, by have := p.2.isLt; omega⟩)))
    else
      some (Sum.inl (⟨q - 1, by have := p.1.isLt; omega⟩, ⟨s - 1, by have := p.2.isLt; omega⟩))
  else none

private lemma owner_none_iff (p : Cell) : owner p = none ↔ p.2 = perm p.1 := by
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  constructor
  · intro h
    unfold owner at h
    dsimp only at h
    split_ifs at h
    all_goals cases h
    apply Fin.ext
    rw [perm_val]
    omega
  · intro h
    have hv := congrArg Fin.val h
    rw [perm_val] at hv
    unfold owner
    dsimp only
    split_ifs
    all_goals first | rfl | (exfalso; omega)

private lemma mem_tileOf_iff (p : Cell) (t : TileIdx) :
    p ∈ (tileOf t).cells ↔ owner p = some t := by
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have hcell : ∀ (T : Tile), p ∈ T.cells ↔
      T.lowerLeft.1.1 ≤ p.1.1 ∧ p.1.1 ≤ T.upperRight.1.1 ∧
      T.lowerLeft.2.1 ≤ p.2.1 ∧ p.2.1 ≤ T.upperRight.2.1 := by
    intro T
    simp only [Tile.cells, Set.mem_Icc, Prod.le_def, Fin.le_def]
    tauto
  rw [hcell]
  rcases t with ⟨a, b⟩ | a | b | a | b
  · have ha := a.isLt; have hb := b.isLt
    unfold tileOf mkTile
    dsimp only
    constructor
    · intro h
      have hq_cases : p.1.1 / 45 = a.1 ∨ p.1.1 / 45 = a.1 + 1 := by omega
      have hs_cases : p.2.1 / 45 = b.1 ∨ p.2.1 / 45 = b.1 + 1 := by omega
      rcases hq_cases with hq | hq <;> rcases hs_cases with hs | hs <;>
        (unfold owner; dsimp only; split_ifs
         all_goals
           try simp
           first
           | exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
           | (exfalso; omega))
    · intro h
      unfold owner at h
      dsimp only at h
      split_ifs at h
      all_goals
        (simp at h) <;>
          (rcases h with ⟨h1, h2⟩
           have h1' := congrArg Fin.val h1
           have h2' := congrArg Fin.val h2
           dsimp only at h1' h2'
           omega)
  · have ha := a.isLt
    unfold tileOf mkTile owner
    dsimp only
    split_ifs
    all_goals
      constructor
      · intro h
        try simp
        first
        | exact Fin.ext (by dsimp only; omega)
        | (exfalso; omega)
      · intro h
        (simp at h) <;> (have h1 := congrArg Fin.val h; dsimp only at h1; omega)
  · have hb := b.isLt
    unfold tileOf mkTile owner
    dsimp only
    split_ifs
    all_goals
      constructor
      · intro h
        try simp
        first
        | exact Fin.ext (by dsimp only; omega)
        | (exfalso; omega)
      · intro h
        (simp at h) <;> (have h1 := congrArg Fin.val h; dsimp only at h1; omega)
  · have ha := a.isLt
    unfold tileOf mkTile owner
    dsimp only
    split_ifs
    all_goals
      constructor
      · intro h
        try simp
        first
        | exact Fin.ext (by dsimp only; omega)
        | (exfalso; omega)
      · intro h
        (simp at h) <;> (have h1 := congrArg Fin.val h; dsimp only at h1; omega)
  · have hb := b.isLt
    unfold tileOf mkTile owner
    dsimp only
    split_ifs
    all_goals
      constructor
      · intro h
        try simp
        first
        | exact Fin.ext (by dsimp only; omega)
        | (exfalso; omega)
      · intro h
        (simp at h) <;> (have h1 := congrArg Fin.val h; dsimp only at h1; omega)

private lemma upper_bound :
    ∃ tiles : Fin 2112 → Tile,
      Pairwise (Disjoint on fun i => (tiles i).cells) ∧
      ∃ e : Fin 2025 ≃ Fin 2025, (⋃ i, (tiles i).cells)ᶜ = Set.range fun i => (i, e i) := by
  have hcard : Fintype.card TileIdx = 2112 := by
    simp [TileIdx]
  let eqv : TileIdx ≃ Fin 2112 := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => tileOf (eqv.symm i), ?_, perm, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun p hpi hpj => hij ?_
    have h1 := (mem_tileOf_iff p (eqv.symm i)).mp hpi
    have h2 := (mem_tileOf_iff p (eqv.symm j)).mp hpj
    have h3 : eqv.symm i = eqv.symm j := Option.some.inj (h1.symm.trans h2)
    exact eqv.symm.injective h3
  · ext p
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_range, not_exists]
    constructor
    · intro h
      have hnone : owner p = none := by
        cases ho : owner p with
        | none => rfl
        | some t =>
          exfalso
          exact h (eqv t) (by rw [Equiv.symm_apply_apply]; exact (mem_tileOf_iff p t).mpr ho)
      exact ⟨p.1, Prod.ext rfl ((owner_none_iff p).mp hnone).symm⟩
    · rintro ⟨i, rfl⟩ j hj
      have hsome := (mem_tileOf_iff (i, perm i) (eqv.symm j)).mp hj
      have hnone := (owner_none_iff (i, perm i)).mpr rfl
      rw [hnone] at hsome
      cases hsome

end Imo2025p6

export Imo2025p6 (Cell Tile answer)

theorem imo2025p6 :
    IsLeast {k : ℕ | ∃ tiles : Fin k → Tile,
      Pairwise (Disjoint on (fun i ↦ (tiles i).cells)) ∧
      ∃ e : Fin 2025 ≃ Fin 2025, (⋃ i, (tiles i).cells)ᶜ = Set.range fun i ↦ (i, e i)} answer := by
  refine ⟨Imo2025p6.upper_bound, ?_⟩
  rintro k ⟨tiles, hdisj, e, hcov⟩
  exact Imo2025p6.lower_bound tiles hdisj e hcov
