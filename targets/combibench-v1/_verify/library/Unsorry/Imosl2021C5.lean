import Mathlib

def leftNeighbors {n : ℕ+} (people : Fin (2*n+1) → ZMod 2) (k : ℕ+) (i : Fin (2*n+1)) : Fin k → ZMod 2 :=
  fun j ↦ people <| (finRotate (2*n+1))^[j.1 + 1] i
def rightNeighbors {n : ℕ+} (people : Fin (2*n+1) → ZMod 2) (k : ℕ+) (i : Fin (2*n+1)) : Fin k → ZMod 2 :=
  fun j ↦ people <| (finRotate (2*n+1)).symm^[j.1 + 1] i

private lemma count_ofFn_eq_sum {α : Type*} [DecidableEq α] :
    ∀ {m : ℕ} (f : Fin m → α) (v : α),
      (List.ofFn f).count v = ∑ i : Fin m, if f i = v then 1 else 0
  | 0, _, _ => by simp
  | m + 1, f, v => by
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, count_ofFn_eq_sum]
    by_cases h : f 0 = v
    · simp [h, add_comm]
    · simp [h]

private lemma finRotate_val_succ (m : ℕ) (x : Fin (m + 1)) :
    (finRotate (m + 1) x).val = (x.val + 1) % (m + 1) := by
  by_cases h : x.val + 1 < m + 1
  · have hne : x ≠ Fin.last m := by
      intro hx
      subst hx
      simp [Fin.val_last] at h
    rw [coe_finRotate_of_ne_last hne, Nat.mod_eq_of_lt h]
  · have hx : x = Fin.last m := by
      ext
      have := x.isLt
      simp [Fin.val_last]
      omega
    rw [hx, finRotate_last, Fin.val_zero, Fin.val_last, Nat.mod_self]

private lemma finRotate_iterate_val (m : ℕ) (r : ℕ) (x : Fin (m + 1)) :
    ((finRotate (m + 1))^[r] x).val = (x.val + r) % (m + 1) := by
  induction r generalizing x with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ r ih =>
    rw [Function.iterate_succ_apply', finRotate_val_succ, ih]
    rw [Nat.mod_add_mod, add_assoc]

private lemma finRotate_symm_iterate_mod (m : ℕ) (i r : ℕ) (hri : r ≤ i) :
    (finRotate (m + 1)).symm^[r] ⟨i % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ =
    ⟨(i - r) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
  have hfwd : (finRotate (m + 1))^[r] ⟨(i - r) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ =
      ⟨i % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
    ext
    rw [finRotate_iterate_val]
    dsimp only
    rw [Nat.mod_add_mod, Nat.sub_add_cancel hri]
  rw [← hfwd]
  exact Function.LeftInverse.iterate (Equiv.symm_apply_apply (finRotate (m + 1))) r _

private lemma sum_w_add_one_sub {w : ℕ → ℕ} (hw01 : ∀ t, w t ≤ 1) (a b : ℕ) :
    ∑ j ∈ Finset.Ico a b, w j + ∑ j ∈ Finset.Ico a b, (1 - w j) = b - a := by
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ j ∈ Finset.Ico a b, w j + (1 - w j) = 1 := fun j _ => by
    have := hw01 j; omega
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]

private lemma line_bound (k : ℕ) (w : ℕ → ℕ) (hw01 : ∀ t, w t ≤ 1)
    (hvalid : ∀ i, w i = 1 → ∑ j ∈ Finset.Icc (i - k) (i + k), w j ≤ k) :
    ∀ m : ℕ, ∑ j ∈ Finset.Ico 0 (m - k), w j ≤ ∑ j ∈ Finset.Ico 0 m, (1 - w j) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hmk : m ≤ k
    · have : m - k = 0 := Nat.sub_eq_zero_of_le hmk
      simp [this]
    · push_neg at hmk
      let L : ℕ := m - 1
      have hm : m = L + 1 := by omega
      have hkL : k ≤ L := by omega
      have hmk' : m - k = (L - k) + 1 := by omega
      by_cases hw0 : w (L - k) = 0
      · have hL : ∑ j ∈ Finset.Ico 0 (L - k), w j ≤ ∑ j ∈ Finset.Ico 0 L, (1 - w j) :=
          ih L (by omega)
        rw [hmk', Finset.sum_Ico_succ_top (Nat.zero_le _), hw0, add_zero]
        rw [hm, Finset.sum_Ico_succ_top (Nat.zero_le _)]
        omega
      · have hw1 : w (L - k) = 1 := by have := hw01 (L - k); omega
        have hv := hvalid (L - k) hw1
        by_cases hL2k : L < 2 * k
        · have hsub0 : L - k - k = 0 := by omega
          have haddL : L - k + k = L := by omega
          rw [hsub0, haddL] at hv
          have hIcc : Finset.Icc 0 L = Finset.Ico 0 m := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hIcc] at hv
          have htot := sum_w_add_one_sub hw01 0 m
          have hle_len : ∑ j ∈ Finset.Ico 0 (m - k), w j ≤ m - k := by
            calc ∑ j ∈ Finset.Ico 0 (m - k), w j
                ≤ ∑ _j ∈ Finset.Ico 0 (m - k), 1 := Finset.sum_le_sum (fun j _ => hw01 j)
              _ = m - k := by simp
          omega
        · push_neg at hL2k
          have hsub : L - k - k = L - 2 * k := by omega
          have hadd : L - k + k = L := by omega
          rw [hsub, hadd] at hv
          have hIcc : Finset.Icc (L - 2 * k) L = Finset.Ico (L - 2 * k) m := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hIcc] at hv
          have hsplit : ∑ j ∈ Finset.Ico (L - 2 * k) (L - k), w j +
              ∑ j ∈ Finset.Ico (L - k) m, w j = ∑ j ∈ Finset.Ico (L - 2 * k) m, w j :=
            Finset.sum_Ico_consecutive w (by omega) (by omega)
          have hmid1 : ∑ j ∈ Finset.Ico (L - 2 * k) (m - k), w j =
              ∑ j ∈ Finset.Ico (L - 2 * k) (L - k), w j + 1 := by
            rw [hmk', Finset.sum_Ico_succ_top (by omega), hw1]
          have hmid2 := sum_w_add_one_sub hw01 (L - k) m
          have hmid : ∑ j ∈ Finset.Ico (L - 2 * k) (m - k), w j ≤
              ∑ j ∈ Finset.Ico (L - k) m, (1 - w j) := by
            omega
          have hih := ih (L - k) (by omega)
          rw [hsub] at hih
          have hLsplit := Finset.sum_Ico_consecutive w (Nat.zero_le (L - 2 * k)) (by omega : L - 2 * k ≤ m - k)
          have hRsplit := Finset.sum_Ico_consecutive (fun j => 1 - w j) (Nat.zero_le (L - k)) (by omega : L - k ≤ m)
          dsimp only at hRsplit
          omega

private lemma ico_zero_eq_range (a : ℕ) : Finset.Ico 0 a = Finset.range a := by
  ext x; simp

private lemma sum_periodic_mul (N : ℕ) (f : ℕ → ℕ) (hf : ∀ t, f (t + N) = f t) :
    ∀ q : ℕ, ∑ j ∈ Finset.Ico 0 (q * N), f j = q * ∑ j ∈ Finset.Ico 0 N, f j
  | 0 => by simp
  | q + 1 => by
    have hmul : (q + 1) * N = q * N + N := by ring
    rw [hmul, ← Finset.sum_Ico_consecutive f (Nat.zero_le (q * N)) (Nat.le_add_right _ _)]
    rw [sum_periodic_mul N f hf q]
    have hshift : ∑ j ∈ Finset.Ico (q * N) (q * N + N), f j = ∑ j ∈ Finset.Ico 0 N, f j := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hsub : q * N + N - q * N = N := by omega
      rw [hsub, ← ico_zero_eq_range]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      clear hsub hmul
      induction q with
      | zero => simp
      | succ q ih =>
        have h1 : (q + 1) * N + x = (q * N + x) + N := by ring
        rw [h1, hf, ih]
    rw [hshift]
    ring

theorem imosl_2021_c5 (n k : ℕ+) (h : k < n) (people : Fin (2*n+1) → ZMod 2)
    (num_boys : (List.ofFn people).count 0 = n) (num_girls : (List.ofFn people).count 1 = n+1):
    ∃ (i : Fin (2*n+1)), people i = 1 ∧ ((List.ofFn (leftNeighbors people k i)).count 1 +
      (List.ofFn (rightNeighbors people k i)).count 1 >= k) := by
  have hk0 : 0 < (k : ℕ) := k.2
  have hn0 : 0 < (n : ℕ) := lt_trans hk0 h
  let N : ℕ := 2 * (n : ℕ) + 1
  let w : ℕ → ℕ := fun t => if people ⟨t % N, Nat.mod_lt _ (by omega)⟩ = 1 then 1 else 0
  have hw01 : ∀ t, w t ≤ 1 := fun t => by dsimp only [w]; split_ifs <;> omega
  have hw_per : ∀ t, w (t + N) = w t := fun t => by
    simp only [w, Nat.add_mod_right]
  have h1w_per : ∀ t, 1 - w (t + N) = 1 - w t := fun t => by rw [hw_per]
  by_contra hnone
  push_neg at hnone
  have hvalid : ∀ i : ℕ, w i = 1 → ∑ j ∈ Finset.Icc (i - (k : ℕ)) (i + (k : ℕ)), w j ≤ (k : ℕ) := by
    intro i hi
    let p : Fin (2 * n + 1) := ⟨i % N, Nat.mod_lt _ (by omega)⟩
    have hp1 : people p = 1 := by
      dsimp only [w, p] at hi ⊢
      split_ifs at hi with h1
      exact h1
    have hbad : (List.ofFn (leftNeighbors people k p)).count 1 +
        (List.ofFn (rightNeighbors people k p)).count 1 < (k : ℕ) := hnone p hp1
    rw [count_ofFn_eq_sum, count_ofFn_eq_sum] at hbad
    have hleft_sum : ∑ j ∈ Finset.Icc (i + 1) (i + (k : ℕ)), w j =
        ∑ d : Fin k, if leftNeighbors people k p d = 1 then 1 else 0 := by
      have hIccL : Finset.Icc (i + 1) (i + (k : ℕ)) = Finset.Ico (i + 1) (i + (k : ℕ) + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIccL, Finset.sum_Ico_eq_sum_range]
      have hlen : i + (k : ℕ) + 1 - (i + 1) = (k : ℕ) := by omega
      rw [hlen, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      simp only [w, leftNeighbors]
      have hrot : (finRotate (2 * (n : ℕ) + 1))^[d.val + 1] p =
          ⟨(i + 1 + d.val) % N, Nat.mod_lt _ (by omega)⟩ := by
        ext
        rw [finRotate_iterate_val (2 * (n : ℕ))]
        dsimp only [p, N]
        rw [Nat.mod_add_mod]
        congr 1
        omega
      simp only [hrot]
    have hright_sum : ∑ j ∈ Finset.Ico (i - (k : ℕ)) i, w j ≤
        ∑ d : Fin k, if rightNeighbors people k p d = 1 then 1 else 0 := by
      let S : Finset (Fin k) := Finset.univ.filter (fun d : Fin k => d.val + 1 ≤ i)
      have heq : ∑ j ∈ Finset.Ico (i - (k : ℕ)) i, w j =
          ∑ d ∈ S, if rightNeighbors people k p d = 1 then 1 else 0 := by
        refine Finset.sum_bij (fun j hj => ⟨i - j - 1, by
            simp only [Finset.mem_Ico] at hj; omega⟩) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_Ico] at hj₁ hj₂
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        · intro d hd
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hd
          refine ⟨i - (d.val + 1), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          ext; dsimp only; omega
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          simp only [w, rightNeighbors]
          have hsub : i - (i - j - 1 + 1) = j := by omega
          have hrot := finRotate_symm_iterate_mod (2 * (n : ℕ)) i (i - j - 1 + 1) (by omega)
          rw [hsub] at hrot
          have hrot' : (finRotate (2 * (n : ℕ) + 1)).symm^[i - j - 1 + 1] p =
              ⟨j % N, Nat.mod_lt _ (by omega)⟩ := hrot
          simp only [hrot']
      rw [heq]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hIcc_split : ∑ j ∈ Finset.Icc (i - (k : ℕ)) (i + (k : ℕ)), w j =
        ∑ j ∈ Finset.Ico (i - (k : ℕ)) i, w j + w i + ∑ j ∈ Finset.Icc (i + 1) (i + (k : ℕ)), w j := by
      have h1 : Finset.Icc (i - (k : ℕ)) (i + (k : ℕ)) = Finset.Ico (i - (k : ℕ)) (i + (k : ℕ) + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have h2 : Finset.Icc (i + 1) (i + (k : ℕ)) = Finset.Ico (i + 1) (i + (k : ℕ) + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [h1, h2]
      rw [← Finset.sum_Ico_consecutive w (Nat.sub_le i k) (by omega : i ≤ i + (k : ℕ) + 1)]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < i + (k : ℕ) + 1)]
      omega
    omega
  have hbound := line_bound (k : ℕ) w hw01 hvalid (((k : ℕ) + 1) * N)
  have hper_girls : ∑ j ∈ Finset.Ico 0 N, w j = (n : ℕ) + 1 := by
    rw [ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    rw [count_ofFn_eq_sum] at num_girls
    rw [← num_girls]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [w, Nat.mod_eq_of_lt j.isLt, Fin.eta]
  have hper_boys : ∑ j ∈ Finset.Ico 0 N, (1 - w j) = (n : ℕ) := by
    rw [ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    rw [count_ofFn_eq_sum] at num_boys
    rw [← num_boys]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [w, Nat.mod_eq_of_lt j.isLt, Fin.eta]
    have hx : people j = 0 ∨ people j = 1 := by
      generalize people j = z
      fin_cases z <;> simp
    rcases hx with h0 | h1
    · simp [h0]
    · simp [h1]
  have htot_w : ∑ j ∈ Finset.Ico 0 (((k : ℕ) + 1) * N), w j = ((k : ℕ) + 1) * ((n : ℕ) + 1) := by
    rw [sum_periodic_mul N w hw_per ((k : ℕ) + 1), hper_girls]
  have htot_b : ∑ j ∈ Finset.Ico 0 (((k : ℕ) + 1) * N), (1 - w j) = ((k : ℕ) + 1) * (n : ℕ) := by
    rw [sum_periodic_mul N (fun t => 1 - w t) h1w_per ((k : ℕ) + 1), hper_boys]
  have hk_le : (k : ℕ) ≤ ((k : ℕ) + 1) * N := by
    have : 1 ≤ N := by omega
    nlinarith
  have hsplit_end := Finset.sum_Ico_consecutive w (Nat.zero_le (((k : ℕ) + 1) * N - (k : ℕ)))
    (Nat.sub_le (((k : ℕ) + 1) * N) (k : ℕ))
  have htail_le : ∑ j ∈ Finset.Ico (((k : ℕ) + 1) * N - (k : ℕ)) (((k : ℕ) + 1) * N), w j ≤ (k : ℕ) := by
    calc ∑ j ∈ Finset.Ico (((k : ℕ) + 1) * N - (k : ℕ)) (((k : ℕ) + 1) * N), w j
        ≤ ∑ _j ∈ Finset.Ico (((k : ℕ) + 1) * N - (k : ℕ)) (((k : ℕ) + 1) * N), 1 :=
          Finset.sum_le_sum (fun j _ => hw01 j)
      _ = (k : ℕ) := by simp; omega
  have hcontra : ((k : ℕ) + 1) * ((n : ℕ) + 1) ≤ ((k : ℕ) + 1) * (n : ℕ) + (k : ℕ) := by
    omega
  nlinarith
