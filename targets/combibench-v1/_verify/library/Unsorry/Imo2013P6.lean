import Mathlib

open Equiv Fintype Finset
def IsBeautiful {n} (e : Perm (Fin (n + 1))) : Prop :=
  ∀ ⦃a b⦄, a < b → ∀ ⦃c⦄, b < c → ∀ ⦃d⦄, c < d → a.val + d.val = b.val + c.val →
    e a < e b ∧ e b < e d ∧ e a < e c ∧ e c < e d ∨
    e d < e b ∧ e b < e a ∧ e d < e c ∧ e c < e a ∨
    e b < e a ∧ e a < e c ∧ e b < e d ∧ e d < e c ∨
    e c < e a ∧ e a < e b ∧ e c < e d ∧ e d < e b ∨
    e a < e b ∧ e a < e c ∧ e d < e b ∧ e d < e c ∨
    e b < e a ∧ e c < e a ∧ e b < e d ∧ e c < e d
instance {n} : DecidablePred (IsBeautiful (n := n)) := by unfold IsBeautiful; infer_instance
def M (n : ℕ) : ℕ := #{e : Perm (Fin (n + 1)) | IsBeautiful e} / (n + 1)
def N (n : ℕ) : ℕ := #{xy ∈ .Icc 1 n ×ˢ .Icc 1 n | xy.1 + xy.2 ≤ n ∧ xy.1.gcd xy.2 = 1}

private def NonCross {α : Type*} [LT α] (x y z w : α) : Prop :=
  x < y ∧ y < w ∧ x < z ∧ z < w ∨
  w < y ∧ y < x ∧ w < z ∧ z < x ∨
  y < x ∧ x < z ∧ y < w ∧ w < z ∨
  z < x ∧ x < y ∧ z < w ∧ w < y ∨
  x < y ∧ x < z ∧ w < y ∧ w < z ∨
  y < x ∧ z < x ∧ y < w ∧ z < w

private lemma fin_add_one_val {n : ℕ} (hn : 1 ≤ n) (u : Fin (n + 1)) :
    (u + 1).val = if u.val = n then 0 else u.val + 1 := by
  have h1 : (1 : Fin (n + 1)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n + 1)
  change (u.val + (1 : Fin (n + 1)).val) % (n + 1) = _
  rw [h1]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma nonCross_add_one {n : ℕ} (hn : 1 ≤ n) {x y z w : Fin (n + 1)}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w)
    (h : NonCross x y z w) :
    NonCross (x + 1) (y + 1) (z + 1) (w + 1) := by
  have hxv := fin_add_one_val hn x
  have hyv := fin_add_one_val hn y
  have hzv := fin_add_one_val hn z
  have hwv := fin_add_one_val hn w
  have hxyv : x.val ≠ y.val := fun he => hxy (Fin.ext he)
  have hxzv : x.val ≠ z.val := fun he => hxz (Fin.ext he)
  have hxwv : x.val ≠ w.val := fun he => hxw (Fin.ext he)
  have hyzv : y.val ≠ z.val := fun he => hyz (Fin.ext he)
  have hywv : y.val ≠ w.val := fun he => hyw (Fin.ext he)
  have hzwv : z.val ≠ w.val := fun he => hzw (Fin.ext he)
  unfold NonCross at h ⊢
  simp only [Fin.lt_def] at h ⊢
  by_cases hxn : x.val = n
  · rw [if_pos hxn] at hxv
    rw [if_neg (by omega)] at hyv hzv hwv
    rcases h with h1 | h2 | h3 | h4 | h5 | h6
    · omega
    · right; right; right; right; left; omega
    · omega
    · omega
    · omega
    · left; omega
  · rw [if_neg hxn] at hxv
    by_cases hwn : w.val = n
    · rw [if_pos hwn] at hwv
      rw [if_neg (by omega)] at hyv hzv
      rcases h with h1 | h2 | h3 | h4 | h5 | h6
      · right; right; right; right; left; omega
      · omega
      · omega
      · omega
      · omega
      · right; left; omega
    · rw [if_neg hwn] at hwv
      by_cases hyn : y.val = n
      · rw [if_pos hyn] at hyv
        rw [if_neg (by omega)] at hzv
        rcases h with h1 | h2 | h3 | h4 | h5 | h6
        · omega
        · omega
        · omega
        · right; right; right; right; right; omega
        · right; right; left; omega
        · omega
      · rw [if_neg hyn] at hyv
        by_cases hzn : z.val = n
        · rw [if_pos hzn] at hzv
          rcases h with h1 | h2 | h3 | h4 | h5 | h6
          · omega
          · omega
          · right; right; right; right; right; omega
          · omega
          · right; right; right; left; omega
          · omega
        · rw [if_neg hzn] at hzv
          rcases h with h1 | h2 | h3 | h4 | h5 | h6
          · left; omega
          · right; left; omega
          · right; right; left; omega
          · right; right; right; left; omega
          · right; right; right; right; left; omega
          · right; right; right; right; right; omega

private lemma isBeautiful_trans_addRight_one {n : ℕ} (hn : 1 ≤ n) {e : Perm (Fin (n + 1))}
    (he : IsBeautiful e) : IsBeautiful (e.trans (Equiv.addRight (1 : Fin (n + 1)))) := by
  intro a b hab c hbc d hcd hsum
  have hnc : NonCross (e a) (e b) (e c) (e d) := he hab hbc hcd hsum
  have hab' : a ≠ b := ne_of_lt hab
  have hac' : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have had' : a ≠ d := ne_of_lt (lt_trans (lt_trans hab hbc) hcd)
  have hbc' : b ≠ c := ne_of_lt hbc
  have hbd' : b ≠ d := ne_of_lt (lt_trans hbc hcd)
  have hcd' : c ≠ d := ne_of_lt hcd
  exact nonCross_add_one hn
    (fun h => hab' (e.injective h))
    (fun h => hac' (e.injective h))
    (fun h => had' (e.injective h))
    (fun h => hbc' (e.injective h))
    (fun h => hbd' (e.injective h))
    (fun h => hcd' (e.injective h)) hnc

private lemma isBeautiful_trans_addRight {n : ℕ} (hn : 1 ≤ n) {e : Perm (Fin (n + 1))}
    (he : IsBeautiful e) (r : Fin (n + 1)) :
    IsBeautiful (e.trans (Equiv.addRight r)) := by
  suffices h : ∀ k : ℕ, ∀ hk : k < n + 1, IsBeautiful (e.trans (Equiv.addRight ⟨k, hk⟩)) by
    exact h r.val r.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : e.trans (Equiv.addRight (⟨0, hk⟩ : Fin (n + 1))) = e := by
      apply Equiv.ext; intro x; exact add_zero (e x)
    simpa [h0] using he
  | succ k ih =>
    intro hk
    have hstep : e.trans (Equiv.addRight (⟨k + 1, hk⟩ : Fin (n + 1))) =
        (e.trans (Equiv.addRight (⟨k, by omega⟩ : Fin (n + 1)))).trans
          (Equiv.addRight (1 : Fin (n + 1))) := by
      apply Equiv.ext
      intro x
      apply Fin.ext
      simp only [Equiv.trans_apply, Equiv.coe_addRight, Fin.val_add]
      have h1 : (1 : Fin (n + 1)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n + 1)
      rw [h1, Nat.mod_add_mod, Nat.add_assoc]
    rw [hstep]
    exact isBeautiful_trans_addRight_one hn (ih (by omega))

private lemma card_beautiful_eq_mul_norm {n : ℕ} (hn : 1 ≤ n) :
    #{e : Perm (Fin (n + 1)) | IsBeautiful e} =
      #{e : Perm (Fin (n + 1)) | IsBeautiful e ∧ e 0 = 0} * (n + 1) := by
  let B := Finset.univ.filter (fun e : Perm (Fin (n + 1)) => IsBeautiful e)
  let B0 := Finset.univ.filter (fun e : Perm (Fin (n + 1)) => IsBeautiful e ∧ e 0 = 0)
  have hbij : (B0 ×ˢ (Finset.univ : Finset (Fin (n + 1)))).card = B.card := by
    refine Finset.card_bij (fun p _ => p.1.trans (Equiv.addRight p.2)) ?_ ?_ ?_
    · rintro ⟨e, r⟩ hp
      simp only [Finset.mem_product, B0, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact isBeautiful_trans_addRight hn hp.1.1 r
    · rintro ⟨e₁, r₁⟩ hp₁ ⟨e₂, r₂⟩ hp₂ heq
      simp only [Finset.mem_product, B0, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hr : r₁ = r₂ := by
        have h0 := Equiv.congr_fun heq 0
        simp [hp₁.1.2, hp₂.1.2] at h0
        exact h0
      subst hr
      have he : e₁ = e₂ := by
        apply Equiv.ext
        intro x
        have hx := Equiv.congr_fun heq x
        simp only [Equiv.trans_apply, Equiv.coe_addRight] at hx
        exact add_right_cancel hx
      subst he
      rfl
    · intro e he
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at he
      refine ⟨(e.trans (Equiv.addRight (-e 0)), e 0), ?_, ?_⟩
      · simp only [Finset.mem_product, B0, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        refine ⟨isBeautiful_trans_addRight hn he (-e 0), ?_⟩
        simp
      · ext x
        simp [add_assoc]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hbij
  exact hbij.symm

private lemma M_eq_card_norm {n : ℕ} (hn : 1 ≤ n) :
    M n = #{e : Perm (Fin (n + 1)) | IsBeautiful e ∧ e 0 = 0} := by
  unfold M
  rw [card_beautiful_eq_mul_norm hn, Nat.mul_div_cancel _ (Nat.succ_pos n)]

private def wSeq {n : ℕ} (e : Perm (Fin (n + 1))) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    wSeq e k +
      if h : k + 1 ≤ n then
        if e ⟨k + 1, by omega⟩ < e ⟨k, by omega⟩ then 1 else 0
      else 0

private lemma wSeq_zero {n : ℕ} (e : Perm (Fin (n + 1))) : wSeq e 0 = 0 := rfl

private lemma wSeq_one {n : ℕ} (hn : 1 ≤ n) {e : Perm (Fin (n + 1))} (he0 : e 0 = 0) :
    wSeq e 1 = 0 := by
  unfold wSeq
  rw [wSeq_zero, dif_pos hn]
  have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
  rw [h0, he0]
  have hnot : ¬ (e ⟨1, by omega⟩ < (0 : Fin (n + 1))) := not_lt_of_ge (Fin.zero_le _)
  rw [if_neg hnot]

private lemma wSeq_step {n : ℕ} (e : Perm (Fin (n + 1))) {k : ℕ} (hk : k + 1 ≤ n) :
    wSeq e (k + 1) = wSeq e k + if e ⟨k + 1, by omega⟩ < e ⟨k, by omega⟩ then 1 else 0 := by
  conv_lhs => unfold wSeq
  rw [dif_pos hk]

private lemma wSeq_lt {n : ℕ} (hn : 1 ≤ n) {e : Perm (Fin (n + 1))} (he0 : e 0 = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) : wSeq e k < k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [wSeq_one hn he0]
      omega
    · rw [wSeq_step e hkn]
      have hprev := ih (by omega) (by omega)
      split_ifs <;> omega

private lemma nonCross_ind_identity {α : Type*} [LinearOrder α] {x y z w : α}
    (h : NonCross x y z w) :
    ((if w < z then (1 : ℤ) else 0) - (if y < x then 1 else 0)) =
      ((if w < y then (1 : ℤ) else 0) - (if z < x then 1 else 0)) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [if_neg (not_lt.mpr (le_of_lt h4)), if_neg (not_lt.mpr (le_of_lt h1)),
      if_neg (not_lt.mpr (le_of_lt h2)), if_neg (not_lt.mpr (le_of_lt h3))]
  · rw [if_pos h3, if_pos h2, if_pos h1, if_pos h4]
  · rw [if_pos h4, if_pos h1, if_neg (not_lt.mpr (le_of_lt h3)),
      if_neg (not_lt.mpr (le_of_lt h2))]
    norm_num
  · rw [if_neg (not_lt.mpr (le_of_lt h3)), if_neg (not_lt.mpr (le_of_lt h2)),
      if_pos h4, if_pos h1]
    norm_num
  · rw [if_pos h4, if_neg (not_lt.mpr (le_of_lt h1)), if_pos h3,
      if_neg (not_lt.mpr (le_of_lt h2))]
  · rw [if_neg (not_lt.mpr (le_of_lt h4)), if_pos h1,
      if_neg (not_lt.mpr (le_of_lt h3)), if_pos h2]

private lemma wSeq_add_eq {n : ℕ} {e : Perm (Fin (n + 1))} (he : IsBeautiful e) (he0 : e 0 = 0)
    {a m : ℕ} (hm : 1 ≤ m) (ham : a + m ≤ n) :
    wSeq e (a + m) = wSeq e a + wSeq e m +
      if e ⟨a + m, by omega⟩ < e ⟨a, by omega⟩ then 1 else 0 := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, wSeq_zero]
    have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, he0]
    have hnot : ¬ (e ⟨m, by omega⟩ < (0 : Fin (n + 1))) := not_lt_of_ge (Fin.zero_le _)
    rw [if_neg hnot, add_zero]
  | succ a ih =>
    have hih := ih (by omega)
    have hstep1 := wSeq_step e (k := a + m) (by omega)
    have hstep2 := wSeq_step e (k := a) (by omega)
    have heq_idx : a + 1 + m = a + m + 1 := by omega
    have hind :
        ((if e ⟨a + m + 1, by omega⟩ < e ⟨a + m, by omega⟩ then (1 : ℤ) else 0) -
          (if e ⟨a + 1, by omega⟩ < e ⟨a, by omega⟩ then 1 else 0)) =
        ((if e ⟨a + m + 1, by omega⟩ < e ⟨a + 1, by omega⟩ then (1 : ℤ) else 0) -
          (if e ⟨a + m, by omega⟩ < e ⟨a, by omega⟩ then 1 else 0)) := by
      by_cases hm1 : m = 1
      · subst hm1
        rfl
      · have hlt1 : (⟨a, by omega⟩ : Fin (n + 1)) < ⟨a + 1, by omega⟩ := by
          simp [Fin.lt_def]
        have hlt2 : (⟨a + 1, by omega⟩ : Fin (n + 1)) < ⟨a + m, by omega⟩ := by
          simp [Fin.lt_def]; omega
        have hlt3 : (⟨a + m, by omega⟩ : Fin (n + 1)) < ⟨a + m + 1, by omega⟩ := by
          simp [Fin.lt_def]
        have hsum : (⟨a, by omega⟩ : Fin (n + 1)).val + (⟨a + m + 1, by omega⟩ : Fin (n + 1)).val =
            (⟨a + 1, by omega⟩ : Fin (n + 1)).val + (⟨a + m, by omega⟩ : Fin (n + 1)).val := by
          dsimp only; omega
        exact nonCross_ind_identity (he hlt1 hlt2 hlt3 hsum)
    have hfin_eq : (⟨a + 1 + m, by omega⟩ : Fin (n + 1)) = ⟨a + m + 1, by omega⟩ :=
      Fin.ext heq_idx
    rw [hfin_eq, heq_idx, hstep1, hstep2]
    zify
    have hihz : (wSeq e (a + m) : ℤ) = (wSeq e a : ℤ) + (wSeq e m : ℤ) +
        if e ⟨a + m, by omega⟩ < e ⟨a, by omega⟩ then 1 else 0 := by
      exact_mod_cast hih
    split_ifs at hind hihz ⊢ <;> linarith

private lemma wSeq_cross_lt {n : ℕ} {e : Perm (Fin (n + 1))} (he : IsBeautiful e) (he0 : e 0 = 0)
    {p q : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) :
    q * wSeq e p < p * (wSeq e q + 1) := by
  suffices h : ∀ s p q, p + q = s → 1 ≤ p → p ≤ n → 1 ≤ q → q ≤ n →
      q * wSeq e p < p * (wSeq e q + 1) by
    exact h (p + q) p q rfl hp1 hpn hq1 hqn
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro p q hs hp1 hpn hq1 hqn
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · let r := q - p
      have hr1 : 1 ≤ r := by omega
      have hpr : p + r = q := by omega
      have hadd := wSeq_add_eq he he0 hr1 (by omega : p + r ≤ n)
      have hrec := ih (p + r) (by omega) p r rfl hp1 hpn hr1 (by omega)
      have hge : wSeq e p + wSeq e r ≤ wSeq e q := by rw [← hpr, hadd]; omega
      calc q * wSeq e p = (p + r) * wSeq e p := by rw [hpr]
        _ = p * wSeq e p + r * wSeq e p := Nat.add_mul p r (wSeq e p)
        _ < p * wSeq e p + p * (wSeq e r + 1) := Nat.add_lt_add_left hrec _
        _ = p * (wSeq e p + wSeq e r + 1) := by ring
        _ ≤ p * (wSeq e q + 1) := Nat.mul_le_mul_left p (by omega)
    · have : p * (wSeq e p + 1) = p * wSeq e p + p := by ring
      omega
    · let r := p - q
      have hr1 : 1 ≤ r := by omega
      have hqr : q + r = p := by omega
      have hadd := wSeq_add_eq he he0 hr1 (by omega : q + r ≤ n)
      have hrec := ih (r + q) (by omega) r q rfl hr1 (by omega) hq1 hqn
      have hle : wSeq e p ≤ wSeq e q + wSeq e r + 1 := by
        rw [← hqr, hadd]; split_ifs <;> omega
      calc q * wSeq e p ≤ q * (wSeq e q + wSeq e r + 1) := Nat.mul_le_mul_left q hle
        _ = q * (wSeq e q + 1) + q * wSeq e r := by ring
        _ < q * (wSeq e q + 1) + r * (wSeq e q + 1) := Nat.add_lt_add_left hrec _
        _ = (q + r) * (wSeq e q + 1) := by ring
        _ = p * (wSeq e q + 1) := by rw [hqr]

private def fareySet (n : ℕ) : Finset ℚ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun xy => xy.1 + xy.2 ≤ n ∧ xy.1.gcd xy.2 = 1)).image
    (fun xy => (xy.1 : ℚ) / ((xy.1 : ℚ) + (xy.2 : ℚ)))

private lemma mem_fareySet_of_frac {n p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (hqn : q ≤ n) :
    (p : ℚ) / (q : ℚ) ∈ fareySet n := by
  let g := p.gcd q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q (by omega)
  have hgp : g ∣ p := Nat.gcd_dvd_left p q
  have hgq : g ∣ q := Nat.gcd_dvd_right p q
  let p' := p / g
  let q' := q / g
  have hp_eq : g * p' = p := Nat.mul_div_cancel' hgp
  have hq_eq : g * q' = q := Nat.mul_div_cancel' hgq
  have hp'_pos : 1 ≤ p' := Nat.div_pos (Nat.le_of_dvd (by omega) hgp) hg_pos
  have hp'q' : p' < q' := by
    by_contra hge
    have : g * q' ≤ g * p' := Nat.mul_le_mul_left g (by omega)
    omega
  have hq'_le : q' ≤ n := le_trans (Nat.div_le_self q g) hqn
  have hgcd_pq : p'.gcd q' = 1 := Nat.coprime_div_gcd_div_gcd hg_pos
  let x := p'
  let y := q' - p'
  have hxy_sum : x + y = q' := by omega
  have hcop : x.gcd y = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hgcd_pq, ← hxy_sum]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left x y)
      (Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))
  rw [fareySet, Finset.mem_image]
  refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp'_pos, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
    by omega, hcop⟩, ?_⟩
  have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hxy_ne : (x : ℚ) + (y : ℚ) ≠ 0 := by
    have hx_pos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast (show 0 < x by omega)
    have hy_pos : (0 : ℚ) < (y : ℚ) := by exact_mod_cast (show 0 < y by omega)
    linarith
  rw [div_eq_div_iff hxy_ne hq_ne]
  have h1 : (p : ℚ) = (g : ℚ) * (x : ℚ) := by exact_mod_cast hp_eq.symm
  have h2 : (q : ℚ) = (g : ℚ) * ((x : ℚ) + (y : ℚ)) := by
    have : g * (x + y) = q := by rw [hxy_sum]; exact hq_eq
    exact_mod_cast this.symm
  rw [h1, h2]
  ring

private lemma card_fareySet (n : ℕ) : (fareySet n).card = N n := by
  unfold fareySet N
  refine Finset.card_image_of_injOn ?_
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h₁ h₂
  have hd1 : (x₁ : ℚ) + (y₁ : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (x₁ : ℚ) + (y₁ : ℚ) := by exact_mod_cast (show 0 < x₁ + y₁ by omega)
    exact ne_of_gt this
  have hd2 : (x₂ : ℚ) + (y₂ : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (x₂ : ℚ) + (y₂ : ℚ) := by exact_mod_cast (show 0 < x₂ + y₂ by omega)
    exact ne_of_gt this
  rw [div_eq_div_iff hd1 hd2] at heq
  have hmul : x₁ * y₂ = x₂ * y₁ := by
    have hq : (x₁ : ℚ) * (y₂ : ℚ) = (x₂ : ℚ) * (y₁ : ℚ) := by linarith
    exact_mod_cast hq
  have hcop1 : Nat.Coprime x₁ y₁ := h₁.2.2
  have hcop2 : Nat.Coprime x₂ y₂ := h₂.2.2
  have h12 : x₁ ∣ x₂ := by
    have hdiv : x₁ ∣ x₂ * y₁ := ⟨y₂, by linarith⟩
    exact (hcop1.dvd_mul_right).mp hdiv
  have h21 : x₂ ∣ x₁ := by
    have hdiv : x₂ ∣ x₁ * y₂ := ⟨y₁, by linarith⟩
    exact (hcop2.dvd_mul_right).mp hdiv
  have hx : x₁ = x₂ := Nat.dvd_antisymm h12 h21
  subst hx
  have hy : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < x₁) hmul.symm
  subst hy
  rfl

private lemma zero_notMem_fareySet (n : ℕ) : (0 : ℚ) ∉ fareySet n := by
  intro h
  rcases Finset.mem_image.mp h with ⟨⟨x, y⟩, hmem, heq⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
  have hx : (0 : ℚ) < (x : ℚ) := by exact_mod_cast (show 0 < x by omega)
  have hy : (0 : ℚ) < (y : ℚ) := by exact_mod_cast (show 0 < y by omega)
  have hpos : (0 : ℚ) < (x : ℚ) / ((x : ℚ) + (y : ℚ)) := by positivity
  linarith

private lemma fareySet_lt_one {n : ℕ} {r : ℚ} (hr : r ∈ fareySet n) : r < 1 := by
  rcases Finset.mem_image.mp hr with ⟨⟨x, y⟩, hmem, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
  have hx : (0 : ℚ) < (x : ℚ) := by exact_mod_cast (show 0 < x by omega)
  have hy : (0 : ℚ) < (y : ℚ) := by exact_mod_cast (show 0 < y by omega)
  have hd : (0 : ℚ) < (x : ℚ) + (y : ℚ) := by positivity
  rw [div_lt_one hd]
  linarith

private lemma fareySet_pos {n : ℕ} {r : ℚ} (hr : r ∈ fareySet n) : 0 < r := by
  rcases Finset.mem_image.mp hr with ⟨⟨x, y⟩, hmem, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
  have hx : (0 : ℚ) < (x : ℚ) := by exact_mod_cast (show 0 < x by omega)
  have hy : (0 : ℚ) < (y : ℚ) := by exact_mod_cast (show 0 < y by omega)
  positivity

private def leftEnd {n : ℕ} (hn : 1 ≤ n) (e : Perm (Fin (n + 1))) : ℚ :=
  ((Finset.Icc 1 n).image (fun m => (wSeq e m : ℚ) / (m : ℚ))).max'
    (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩⟩ _)

private def rightEnd {n : ℕ} (hn : 1 ≤ n) (e : Perm (Fin (n + 1))) : ℚ :=
  ((Finset.Icc 1 n).image (fun m => ((wSeq e m : ℚ) + 1) / (m : ℚ))).min'
    (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩⟩ _)

private lemma leftEnd_lt_rightEnd {n : ℕ} (hn : 1 ≤ n) {e : Perm (Fin (n + 1))}
    (he : IsBeautiful e) (he0 : e 0 = 0) : leftEnd hn e < rightEnd hn e := by
  have hLmem := Finset.max'_mem _ (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩⟩
    (f := fun m => (wSeq e m : ℚ) / (m : ℚ)))
  have hRmem := Finset.min'_mem _ (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩⟩
    (f := fun m => ((wSeq e m : ℚ) + 1) / (m : ℚ)))
  rcases Finset.mem_image.mp hLmem with ⟨p, hp, hpeq⟩
  rcases Finset.mem_image.mp hRmem with ⟨q, hq, hqeq⟩
  simp only [Finset.mem_Icc] at hp hq
  change ((Finset.Icc 1 n).image (fun m => (wSeq e m : ℚ) / (m : ℚ))).max' _ <
    ((Finset.Icc 1 n).image (fun m => ((wSeq e m : ℚ) + 1) / (m : ℚ))).min' _
  rw [← hpeq, ← hqeq]
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  rw [div_lt_div_iff₀ hp_pos hq_pos]
  have hnat := wSeq_cross_lt he he0 hp.1 hp.2 hq.1 hq.2
  have hq' : (q : ℚ) * (wSeq e p : ℚ) < (p : ℚ) * ((wSeq e q : ℚ) + 1) := by
    exact_mod_cast hnat
  linarith

private lemma leftEnd_mem {n : ℕ} (hn : 1 ≤ n) {e : Perm (Fin (n + 1))} (he0 : e 0 = 0) :
    leftEnd hn e ∈ insert (0 : ℚ) (fareySet n) := by
  have hLmem := Finset.max'_mem _ (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩⟩
    (f := fun m => (wSeq e m : ℚ) / (m : ℚ)))
  rcases Finset.mem_image.mp hLmem with ⟨m, hm, hmeq⟩
  simp only [Finset.mem_Icc] at hm
  change ((Finset.Icc 1 n).image (fun m => (wSeq e m : ℚ) / (m : ℚ))).max' _ ∈ _
  rw [← hmeq]
  by_cases hw0 : wSeq e m = 0
  · rw [hw0]; simp
  · exact Finset.mem_insert_of_mem
      (mem_fareySet_of_frac (by omega) (wSeq_lt hn he0 hm.1 hm.2) hm.2)

private lemma order_iff_fract_of_between {n : ℕ} (hn : 1 ≤ n) {e : Perm (Fin (n + 1))}
    (he : IsBeautiful e) (he0 : e 0 = 0) {θ : ℚ}
    (hL : leftEnd hn e < θ) (hR : θ < rightEnd hn e) :
    ∀ a b : Fin (n + 1), e a < e b ↔ Int.fract ((a.val : ℚ) * θ) < Int.fract ((b.val : ℚ) * θ) := by
  have hbounds : ∀ m, 1 ≤ m → m ≤ n →
      (wSeq e m : ℚ) < (m : ℚ) * θ ∧ (m : ℚ) * θ < (wSeq e m : ℚ) + 1 := by
    intro m hm1 hmn
    have hm_mem : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hm1, hmn⟩
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have h1 : (wSeq e m : ℚ) / (m : ℚ) ≤ leftEnd hn e := by
      unfold leftEnd
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun m : ℕ => (wSeq e m : ℚ) / (m : ℚ)) hm_mem)
    have h2 : rightEnd hn e ≤ ((wSeq e m : ℚ) + 1) / (m : ℚ) := by
      unfold rightEnd
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun m : ℕ => ((wSeq e m : ℚ) + 1) / (m : ℚ)) hm_mem)
    constructor
    · have : (wSeq e m : ℚ) / (m : ℚ) < θ := lt_of_le_of_lt h1 hL
      rw [mul_comm]
      exact (div_lt_iff₀ hm_pos).mp this
    · have : θ < ((wSeq e m : ℚ) + 1) / (m : ℚ) := lt_of_lt_of_le hR h2
      have := (lt_div_iff₀ hm_pos).mp this
      linarith
  have hfract_eq : ∀ k : Fin (n + 1),
      Int.fract ((k.val : ℚ) * θ) = (k.val : ℚ) * θ - (wSeq e k.val : ℚ) := by
    intro k
    by_cases hk0 : k.val = 0
    · rw [hk0, wSeq_zero]; simp
    · have hb := hbounds k.val (by omega) (by omega)
      have hfl : ⌊(k.val : ℚ) * θ⌋ = (wSeq e k.val : ℤ) := by
        rw [Int.floor_eq_iff]
        push_cast
        exact ⟨le_of_lt hb.1, hb.2⟩
      have hsum := Int.floor_add_fract ((k.val : ℚ) * θ)
      rw [hfl] at hsum
      push_cast at hsum
      linarith
  have hlt_case : ∀ a b : Fin (n + 1), a < b →
      (e a < e b ↔ Int.fract ((a.val : ℚ) * θ) < Int.fract ((b.val : ℚ) * θ)) := by
    intro a b hab
    let m := b.val - a.val
    have hm1 : 1 ≤ m := by simp only [Fin.lt_def] at hab; omega
    have ham : a.val + m = b.val := by simp only [Fin.lt_def] at hab; omega
    have hadd := wSeq_add_eq he he0 hm1 (by omega : a.val + m ≤ n)
    have hb_fin : (⟨a.val + m, by omega⟩ : Fin (n + 1)) = b := Fin.ext ham
    have ha_fin : (⟨a.val, by omega⟩ : Fin (n + 1)) = a := Fin.ext rfl
    rw [hb_fin, ha_fin, ham] at hadd
    have hbm := hbounds m hm1 (by omega)
    rw [hfract_eq a, hfract_eq b]
    have hbm_eq : (b.val : ℚ) = (a.val : ℚ) + (m : ℚ) := by exact_mod_cast ham.symm
    by_cases heab : e a < e b
    · have hnot : ¬ (e b < e a) := not_lt.mpr (le_of_lt heab)
      rw [if_neg hnot, add_zero] at hadd
      have haddq : (wSeq e b.val : ℚ) = (wSeq e a.val : ℚ) + (wSeq e m : ℚ) := by
        exact_mod_cast hadd
      rw [iff_true_intro heab, true_iff, hbm_eq, haddq]
      linarith
    · have heba : e b < e a := lt_of_le_of_ne (le_of_not_gt heab) (fun h => ne_of_lt hab (e.injective h.symm))
      rw [if_pos heba] at hadd
      have haddq : (wSeq e b.val : ℚ) = (wSeq e a.val : ℚ) + (wSeq e m : ℚ) + 1 := by
        exact_mod_cast hadd
      rw [iff_false_intro heab, false_iff, hbm_eq, haddq]
      linarith
  intro a b
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt_case a b hab
  · simp
  · constructor
    · intro hlt
      by_contra hge
      have hlt2 : Int.fract ((b.val : ℚ) * θ) < Int.fract ((a.val : ℚ) * θ) ∨
          Int.fract ((b.val : ℚ) * θ) = Int.fract ((a.val : ℚ) * θ) :=
        lt_or_eq_of_le (le_of_not_gt hge)
      rcases hlt2 with h1 | h2
      · have := (hlt_case b a hba).mpr h1
        exact lt_asymm hlt this
      · exfalso
        have hm_pos : 1 ≤ a.val - b.val := by omega
        have hbm := hbounds (a.val - b.val) hm_pos (by omega)
        rw [hfract_eq a, hfract_eq b] at h2
        have hcast : ((a.val - b.val : ℕ) : ℚ) = (a.val : ℚ) - (b.val : ℚ) :=
          Nat.cast_sub (le_of_lt hba)
        rw [hcast] at hbm
        have h1 : ((wSeq e (a.val - b.val) : ℤ) : ℚ) <
            ((wSeq e a.val : ℤ) - (wSeq e b.val : ℤ) : ℚ) := by
          push_cast; linarith
        have h2' : ((wSeq e a.val : ℤ) - (wSeq e b.val : ℤ) : ℚ) <
            ((wSeq e (a.val - b.val) : ℤ) + 1 : ℚ) := by
          push_cast; linarith
        have hi1 : (wSeq e (a.val - b.val) : ℤ) < (wSeq e a.val : ℤ) - (wSeq e b.val : ℤ) := by
          exact_mod_cast h1
        have hi2 : (wSeq e a.val : ℤ) - (wSeq e b.val : ℤ) < (wSeq e (a.val - b.val) : ℤ) + 1 := by
          exact_mod_cast h2'
        omega
    · intro hlt
      by_contra hge
      have hba' : e b < e a := lt_of_le_of_ne (le_of_not_gt hge) (fun h => ne_of_lt hba (e.injective h))
      have := (hlt_case b a hba).mp hba'
      exact lt_asymm hlt this

private lemma perm_eq_of_lt_iff {n : ℕ} {e₁ e₂ : Perm (Fin (n + 1))}
    (h : ∀ a b : Fin (n + 1), e₁ a < e₁ b ↔ e₂ a < e₂ b) : e₁ = e₂ := by
  ext a
  have hcard : ∀ e : Perm (Fin (n + 1)), ∀ a : Fin (n + 1),
      (e a).val = #{b : Fin (n + 1) | e b < e a} := by
    intro e a
    have hbij : #{b : Fin (n + 1) | e b < e a} = #{y : Fin (n + 1) | y < e a} := by
      refine Finset.card_bij (fun b _ => e b) ?_ ?_ ?_
      · intro b hb; simpa using hb
      · intro b₁ _ b₂ _ heq; exact e.injective heq
      · intro y hy
        refine ⟨e.symm y, ?_, by simp⟩
        simpa using hy
    rw [hbij]
    have hbij2 : #{y : Fin (n + 1) | y < e a} = (Finset.range (e a).val).card := by
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hy
        exact Finset.mem_range.mpr hy
      · intro y₁ _ y₂ _ heq; exact Fin.ext heq
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; exact hk', rfl⟩
    rw [hbij2, Finset.card_range]
  rw [hcard e₁ a, hcard e₂ a]
  congr 1
  ext b
  simp [h b a]

private lemma nonCross_of_fract_sum {a b c d : ℚ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (_hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hint : ∃ k : ℤ, a + d - (b + c) = k) :
    NonCross a b c d := by
  obtain ⟨k, hk⟩ := hint
  have hk_bounds : -2 < k ∧ k < 2 := by
    constructor
    · have : (-2 : ℚ) < (k : ℚ) := by linarith
      exact_mod_cast this
    · have : (k : ℚ) < (2 : ℚ) := by linarith
      exact_mod_cast this
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  unfold NonCross
  rcases hk_cases with rfl | rfl | rfl
  · push_cast at hk
    right; right; right; right; left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · push_cast at hk
    rcases lt_or_gt_of_ne had with h_ad | h_da
    · rcases lt_or_gt_of_ne hab with h_ab | h_ba
      · rcases lt_or_gt_of_ne hbd with h_bd | h_db
        · left
          refine ⟨h_ab, h_bd, ?_, ?_⟩ <;> linarith
        · right; right; right; left
          refine ⟨?_, h_ab, ?_, h_db⟩ <;> linarith
      · rcases lt_or_gt_of_ne hac with h_ac | h_ca
        · right; right; left
          refine ⟨h_ba, h_ac, ?_, ?_⟩ <;> linarith
        · right; right; right; right; right
          refine ⟨h_ba, h_ca, ?_, ?_⟩ <;> linarith
    · rcases lt_or_gt_of_ne hbd with h_bd | h_db
      · rcases lt_or_gt_of_ne hcd with h_cd | h_dc
        · right; right; right; right; right
          refine ⟨?_, ?_, h_bd, h_cd⟩ <;> linarith
        · right; right; left
          refine ⟨?_, ?_, h_bd, h_dc⟩ <;> linarith
      · rcases lt_or_gt_of_ne hab with h_ab | h_ba
        · right; right; right; left
          refine ⟨?_, h_ab, ?_, h_db⟩ <;> linarith
        · right; left
          refine ⟨h_db, h_ba, ?_, ?_⟩ <;> linarith
  · push_cast at hk
    right; right; right; right; right
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma exists_beautiful_with_leftEnd {n : ℕ} (hn : 1 ≤ n) {r : ℚ}
    (hr : r ∈ insert (0 : ℚ) (fareySet n)) :
    ∃ e : Perm (Fin (n + 1)), IsBeautiful e ∧ e 0 = 0 ∧ leftEnd hn e = r := by
  have hr_ge0 : 0 ≤ r := by
    rcases Finset.mem_insert.mp hr with rfl | hrf
    · exact le_refl 0
    · exact le_of_lt (fareySet_pos hrf)
  have hr_lt1 : r < 1 := by
    rcases Finset.mem_insert.mp hr with rfl | hrf
    · norm_num
    · exact fareySet_lt_one hrf
  let S : Finset ℚ := (insert (1 : ℚ) (fareySet n)).filter (fun q => r < q)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_insert_self 1 _, hr_lt1⟩⟩
  let r' : ℚ := S.min' hS_ne
  have hr'_mem : r' ∈ S := Finset.min'_mem S hS_ne
  have hr_lt_r' : r < r' := (Finset.mem_filter.mp hr'_mem).2
  have hr'_le1 : r' ≤ 1 := Finset.min'_le S 1
    (Finset.mem_filter.mpr ⟨Finset.mem_insert_self 1 _, hr_lt1⟩)
  let θ : ℚ := (r + r') / 2
  have hθ_gt_r : r < θ := by dsimp only [θ]; linarith
  have hθ_lt_r' : θ < r' := by dsimp only [θ]; linarith
  have hθ_pos : 0 < θ := lt_of_le_of_lt hr_ge0 hθ_gt_r
  have hθ_lt1 : θ < 1 := lt_of_lt_of_le hθ_lt_r' hr'_le1
  have hno_farey : ∀ q ∈ fareySet n, q ≤ r ∨ r' ≤ q := by
    intro q hq
    by_contra hnot
    push_neg at hnot
    have hqS : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hq, hnot.1⟩
    have := Finset.min'_le S q hqS
    linarith
  let f : Fin (n + 1) → ℚ := fun k => Int.fract ((k.val : ℚ) * θ)
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    let m := b.val - a.val
    have hm1 : 1 ≤ m := by simp only [Fin.lt_def] at hlt; omega
    have hmn : m ≤ n := by omega
    have h1 := Int.floor_add_fract ((a.val : ℚ) * θ)
    have h2 := Int.floor_add_fract ((b.val : ℚ) * θ)
    have hsub : (m : ℚ) * θ = ((⌊(b.val : ℚ) * θ⌋ - ⌊(a.val : ℚ) * θ⌋ : ℤ) : ℚ) := by
      have hm_q : (m : ℚ) = (b.val : ℚ) - (a.val : ℚ) := by
        have : a.val + m = b.val := by simp only [Fin.lt_def] at hlt; omega
        have : (a.val : ℚ) + (m : ℚ) = (b.val : ℚ) := by exact_mod_cast this
        linarith
      push_cast
      have hfab : Int.fract ((a.val : ℚ) * θ) = Int.fract ((b.val : ℚ) * θ) := hab
      rw [hm_q]
      linarith
    set p : ℤ := ⌊(b.val : ℚ) * θ⌋ - ⌊(a.val : ℚ) * θ⌋
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have hp_pos : 0 < p := by
      have : (0 : ℚ) < (p : ℚ) := by rw [← hsub]; exact mul_pos hm_pos hθ_pos
      exact_mod_cast this
    have hp_lt_m : p < (m : ℤ) := by
      have : (p : ℚ) < (m : ℚ) := by rw [← hsub]; nlinarith
      exact_mod_cast this
    have hθ_eq : θ = ((p.toNat : ℚ) / (m : ℚ)) := by
      have hp_nat : (p.toNat : ℚ) = (p : ℚ) := by
        have : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (le_of_lt hp_pos)
        exact_mod_cast this
      rw [hp_nat, eq_div_iff (ne_of_gt hm_pos)]
      linarith
    have hθ_mem : θ ∈ fareySet n := by
      rw [hθ_eq]
      exact mem_fareySet_of_frac (by omega) (by omega) hmn
    rcases hno_farey θ hθ_mem with hle | hge <;> linarith
  let rank : Fin (n + 1) → Fin (n + 1) := fun k =>
    ⟨#{j : Fin (n + 1) | f j < f k}, by
      have hsub : (Finset.univ.filter (fun j : Fin (n + 1) => f j < f k)) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun heq => ?_⟩
        have hk : k ∈ Finset.univ.filter (fun j : Fin (n + 1) => f j < f k) := by
          rw [heq]; exact Finset.mem_univ k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact lt_irrefl _ hk
      have hlt := Finset.card_lt_card hsub
      simpa using hlt⟩
  have hrank_lt : ∀ a b : Fin (n + 1), f a < f b → rank a < rank b := by
    intro a b hab
    simp only [rank, Fin.lt_def]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun j hj => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_trans hj hab
    · have ha : a ∈ Finset.univ.filter (fun j : Fin (n + 1) => f j < f b) := by
        simp [hab]
      rw [← heq] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact lt_irrefl _ ha
  have hrank_iff : ∀ a b : Fin (n + 1), rank a < rank b ↔ f a < f b := by
    intro a b
    constructor
    · intro hlt
      rcases lt_trichotomy (f a) (f b) with h1 | h2 | h3
      · exact h1
      · have hab : a = b := hf_inj h2
        subst hab
        exact absurd hlt (lt_irrefl _)
      · exact absurd (hrank_lt b a h3) (lt_asymm hlt)
    · exact hrank_lt a b
  have hrank_inj : Function.Injective rank := by
    intro a b heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (hf_inj h)) with h1 | h2
    · exact absurd heq (ne_of_lt (hrank_lt a b h1))
    · exact absurd heq.symm (ne_of_lt (hrank_lt b a h2))
  let e : Perm (Fin (n + 1)) := Equiv.ofBijective rank (Finite.injective_iff_bijective.mp hrank_inj)
  have he_iff : ∀ a b : Fin (n + 1), e a < e b ↔ f a < f b := hrank_iff
  have he0 : e 0 = 0 := by
    apply Fin.ext
    change #{j : Fin (n + 1) | f j < f 0} = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0]
    exact not_lt.mpr (Int.fract_nonneg _)
  have he_beau : IsBeautiful e := by
    intro a b hab c hbc d hcd hsum
    have hnc_f : NonCross (f a) (f b) (f c) (f d) := by
      refine nonCross_of_fract_sum
        (Int.fract_nonneg _) (Int.fract_lt_one _)
        (Int.fract_nonneg _) (Int.fract_lt_one _)
        (Int.fract_nonneg _) (Int.fract_lt_one _)
        (Int.fract_nonneg _) (Int.fract_lt_one _)
        (fun h => ne_of_lt hab (hf_inj h))
        (fun h => ne_of_lt (lt_trans hab hbc) (hf_inj h))
        (fun h => ne_of_lt (lt_trans (lt_trans hab hbc) hcd) (hf_inj h))
        (fun h => ne_of_lt hbc (hf_inj h))
        (fun h => ne_of_lt (lt_trans hbc hcd) (hf_inj h))
        (fun h => ne_of_lt hcd (hf_inj h)) ?_
      refine ⟨⌊(b.val : ℚ) * θ⌋ + ⌊(c.val : ℚ) * θ⌋ - ⌊(a.val : ℚ) * θ⌋ - ⌊(d.val : ℚ) * θ⌋, ?_⟩
      have ha := Int.floor_add_fract ((a.val : ℚ) * θ)
      have hb := Int.floor_add_fract ((b.val : ℚ) * θ)
      have hc := Int.floor_add_fract ((c.val : ℚ) * θ)
      have hd := Int.floor_add_fract ((d.val : ℚ) * θ)
      have hsumq : (a.val : ℚ) + (d.val : ℚ) = (b.val : ℚ) + (c.val : ℚ) := by
        exact_mod_cast hsum
      push_cast
      dsimp only [f]
      nlinarith
    unfold NonCross at hnc_f
    simp only [← he_iff] at hnc_f
    exact hnc_f
  have hw_floor : ∀ k, k ≤ n → (wSeq e k : ℤ) = ⌊(k : ℚ) * θ⌋ := by
    intro k hk
    induction k with
    | zero => simp [wSeq_zero]
    | succ k ih =>
      rw [wSeq_step e hk]
      have hih := ih (by omega)
      have hfk := Int.floor_add_fract ((k : ℚ) * θ)
      have hfk0 := Int.fract_nonneg ((k : ℚ) * θ)
      have hfk1 := Int.fract_lt_one ((k : ℚ) * θ)
      have hcast : ((k + 1 : ℕ) : ℚ) * θ = (k : ℚ) * θ + θ := by push_cast; ring
      by_cases hwrap : Int.fract ((k : ℚ) * θ) + θ < 1
      · have hfl : ⌊((k + 1 : ℕ) : ℚ) * θ⌋ = ⌊(k : ℚ) * θ⌋ := by
          rw [Int.floor_eq_iff, hcast]
          constructor <;> linarith
        have hfr : Int.fract (((k + 1 : ℕ) : ℚ) * θ) = Int.fract ((k : ℚ) * θ) + θ := by
          have := Int.floor_add_fract (((k + 1 : ℕ) : ℚ) * θ)
          rw [hfl] at this
          rw [hcast] at this ⊢
          linarith
        have hnot : ¬ (e ⟨k + 1, by omega⟩ < e ⟨k, by omega⟩) := by
          rw [he_iff]
          dsimp only [f]
          linarith
        rw [if_neg hnot, add_zero, hfl, hih]
      · have hfl : ⌊((k + 1 : ℕ) : ℚ) * θ⌋ = ⌊(k : ℚ) * θ⌋ + 1 := by
          rw [Int.floor_eq_iff, hcast]
          push_cast
          constructor <;> linarith
        have hfr : Int.fract (((k + 1 : ℕ) : ℚ) * θ) = Int.fract ((k : ℚ) * θ) + θ - 1 := by
          have := Int.floor_add_fract (((k + 1 : ℕ) : ℚ) * θ)
          rw [hfl] at this
          rw [hcast] at this ⊢
          push_cast at this
          linarith
        have hlt : e ⟨k + 1, by omega⟩ < e ⟨k, by omega⟩ := by
          rw [he_iff]
          dsimp only [f]
          linarith
        rw [if_pos hlt, hfl]
        push_cast
        linarith
  refine ⟨e, he_beau, he0, le_antisymm ?_ ?_⟩
  · apply Finset.max'_le
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
    simp only [Finset.mem_Icc] at hm
    have hwm := hw_floor m hm.2
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have hlt_θ : (wSeq e m : ℚ) / (m : ℚ) < θ := by
      rw [div_lt_iff₀ hm_pos, mul_comm]
      have hfl := Int.floor_le ((m : ℚ) * θ)
      have hne_eq : (wSeq e m : ℚ) ≠ (m : ℚ) * θ := by
        intro heq
        have hfr0 : f ⟨m, by omega⟩ = f 0 := by
          have hfl' : ⌊(m : ℚ) * θ⌋ = (wSeq e m : ℤ) := hwm.symm
          have hsum := Int.floor_add_fract ((m : ℚ) * θ)
          rw [hfl'] at hsum
          dsimp only [f]
          simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Int.fract_zero]
          push_cast at hsum
          linarith
        have hm0 : (⟨m, by omega⟩ : Fin (n + 1)) = 0 := hf_inj hfr0
        have : m = 0 := congr_arg Fin.val hm0
        omega
      have hle_q : (wSeq e m : ℚ) ≤ (m : ℚ) * θ := by
        have : ((wSeq e m : ℤ) : ℚ) ≤ (m : ℚ) * θ := by rw [hwm]; exact hfl
        exact_mod_cast this
      exact lt_of_le_of_ne hle_q hne_eq
    by_cases hw0 : wSeq e m = 0
    · rw [hw0]; simpa using hr_ge0
    · have hmemF : (wSeq e m : ℚ) / (m : ℚ) ∈ fareySet n :=
        mem_fareySet_of_frac (by omega) (wSeq_lt hn he0 hm.1 hm.2) hm.2
      rcases hno_farey _ hmemF with hle | hge
      · exact hle
      · linarith
  · rcases Finset.mem_insert.mp hr with rfl | hrf
    · have h1 : (wSeq e 1 : ℚ) / (1 : ℚ) ≤ leftEnd hn e := by
        unfold leftEnd
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun m : ℕ => (wSeq e m : ℚ) / (m : ℚ))
          (Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩))
      rw [wSeq_one hn he0] at h1
      simpa using h1
    · rcases Finset.mem_image.mp hrf with ⟨⟨x, y⟩, hxy, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
      let m := x + y
      have hm1 : 1 ≤ m := by omega
      have hmn : m ≤ n := hxy.2.1
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
      have hx_lt : (x : ℚ) < (m : ℚ) * θ := by
        have : (x : ℚ) / (m : ℚ) < θ := by
          have hm_q : (m : ℚ) = (x : ℚ) + (y : ℚ) := by exact_mod_cast rfl
          rwa [hm_q]
        rw [mul_comm]
        exact (div_lt_iff₀ hm_pos).mp this
      have hx_le_w : x ≤ wSeq e m := by
        have hfl := hw_floor m hmn
        have : (x : ℤ) ≤ ⌊(m : ℚ) * θ⌋ := Int.le_floor.mpr (by exact_mod_cast le_of_lt hx_lt)
        omega
      have hdiv_le : (x : ℚ) / ((x : ℚ) + (y : ℚ)) ≤ (wSeq e m : ℚ) / (m : ℚ) := by
        have hm_q : (m : ℚ) = (x : ℚ) + (y : ℚ) := by exact_mod_cast rfl
        rw [← hm_q]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hx_le_w) (le_of_lt hm_pos)
      have hle_left : (wSeq e m : ℚ) / (m : ℚ) ≤ leftEnd hn e := by
        unfold leftEnd
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun m : ℕ => (wSeq e m : ℚ) / (m : ℚ))
          (Finset.mem_Icc.mpr ⟨hm1, hmn⟩))
      exact le_trans hdiv_le hle_left

theorem imo_2013_p6 (n : ℕ) (hn : n ≥ 3) : M n = N n + 1 := by
  have hn1 : 1 ≤ n := by omega
  rw [M_eq_card_norm hn1, ← card_fareySet n, ← Finset.card_insert_of_notMem (zero_notMem_fareySet n)]
  refine Finset.card_bij (fun e _ => leftEnd hn1 e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact leftEnd_mem hn1 he.2
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    dsimp only at heq
    have hlt1 := leftEnd_lt_rightEnd hn1 he₁.1 he₁.2
    have hlt2 := leftEnd_lt_rightEnd hn1 he₂.1 he₂.2
    let θ : ℚ := (leftEnd hn1 e₁ + min (rightEnd hn1 e₁) (rightEnd hn1 e₂)) / 2
    have hmin_gt : leftEnd hn1 e₁ < min (rightEnd hn1 e₁) (rightEnd hn1 e₂) :=
      lt_min hlt1 (heq ▸ hlt2)
    have hL1 : leftEnd hn1 e₁ < θ := by dsimp only [θ]; linarith
    have hR1 : θ < rightEnd hn1 e₁ := by
      have := min_le_left (rightEnd hn1 e₁) (rightEnd hn1 e₂)
      dsimp only [θ]; linarith
    have hL2 : leftEnd hn1 e₂ < θ := by rw [← heq]; exact hL1
    have hR2 : θ < rightEnd hn1 e₂ := by
      have := min_le_right (rightEnd hn1 e₁) (rightEnd hn1 e₂)
      dsimp only [θ]; linarith
    have h1 := order_iff_fract_of_between hn1 he₁.1 he₁.2 hL1 hR1
    have h2 := order_iff_fract_of_between hn1 he₂.1 he₂.2 hL2 hR2
    exact perm_eq_of_lt_iff (fun a b => (h1 a b).trans (h2 a b).symm)
  · intro r hr
    obtain ⟨e, he_b, he0, hL⟩ := exists_beautiful_with_leftEnd hn1 hr
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he_b, he0⟩, hL⟩
