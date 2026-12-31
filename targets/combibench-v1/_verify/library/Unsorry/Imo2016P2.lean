import Mathlib

open Finset
inductive Letters
  | I | M | O
deriving BEq, DecidableEq
def diagonal_I_set (n k : ℕ) : Finset (Fin n × Fin n) :=
  (@Finset.univ (Fin n × Fin n) _ |>.filter (fun (i, j) => i.1 + j.1 = k))
def diagonal_I (n k : ℕ) (A : Matrix (Fin n) (Fin n) Letters) : Prop :=
  3 ∣ #(diagonal_I_set n k) →
  #(diagonal_I_set n k) = 3 * #{x ∈ diagonal_I_set n k | A x.1 x.2 = Letters.I} ∧
  #(diagonal_I_set n k) = 3 * #{x ∈ diagonal_I_set n k | A x.1 x.2 = Letters.M} ∧
  #(diagonal_I_set n k) = 3 * #{x ∈ diagonal_I_set n k | A x.1 x.2 = Letters.O}
def diagonal_II_set (n : ℕ) (k : ℤ) : Finset (Fin n × Fin n) :=
  (@Finset.univ (Fin n × Fin n) _ |>.filter (fun (i, j) => (i.1 : ℤ) - (j.1 : ℤ) = k))
def diagonal_II (n : ℕ) (k : ℤ) (A : Matrix (Fin n) (Fin n) Letters) : Prop :=
  3 ∣ #(diagonal_II_set n k) →
  #(diagonal_II_set n k) = 3 * #{x ∈ diagonal_II_set n k | A x.1 x.2 = Letters.I} ∧
  #(diagonal_II_set n k) = 3 * #{x ∈ diagonal_II_set n k | A x.1 x.2 = Letters.M} ∧
  #(diagonal_II_set n k) = 3 * #{x ∈ diagonal_II_set n k | A x.1 x.2 = Letters.O}
def exists_valid_table (n : ℕ) : Prop :=
  ∃ (A : Matrix (Fin n) (Fin n) Letters),
  (∀ i : Fin n,
    n = 3 * #{j | A i j = Letters.I} ∧ n = 3 * #{j | A i j = Letters.M} ∧
    n = 3 * #{j | A i j = Letters.O}) ∧
  (∀ j : Fin n,
    n = 3 * #{i | A i j = Letters.I} ∧ n = 3 * #{i | A i j = Letters.M} ∧
    n = 3 * #{i | A i j = Letters.O}) ∧
  (∀ k ∈ Finset.range (2 * n - 1), diagonal_I n k A) ∧
  ∀ k ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1), diagonal_II n k A

namespace Imo2016P2Proof

private def lo1 (n k : ℕ) : ℕ := k + 1 - n
private def hi1 (n k : ℕ) : ℕ := min (k + 1) n

private lemma card_diagonal_I_set (n k : ℕ) :
    #(diagonal_I_set n k) = hi1 n k - lo1 n k := by
  have hbij : #(diagonal_I_set n k) = #(Finset.Ico (lo1 n k) (hi1 n k)) := by
    refine Finset.card_bij (fun x _ => x.2.1) ?_ ?_ ?_
    · intro x hx
      simp only [diagonal_I_set, mem_filter, mem_univ, true_and] at hx
      simp only [mem_Ico, lo1, hi1]
      omega
    · intro x hx y hy hxy
      dsimp at hxy
      simp only [diagonal_I_set, mem_filter, mem_univ, true_and] at hx hy
      ext <;> omega
    · intro j hj
      simp only [mem_Ico, lo1, hi1] at hj
      refine ⟨(⟨k - j, by omega⟩, ⟨j, by omega⟩), ?_, rfl⟩
      simp only [diagonal_I_set, mem_filter, mem_univ, true_and]
      omega
  rw [hbij, Nat.card_Ico]

private def lo2 (k : ℤ) : ℕ := (-k).toNat
private def hi2 (n : ℕ) (k : ℤ) : ℕ := if 0 ≤ k then n - k.toNat else n

private lemma card_diagonal_II_set (n : ℕ) (k : ℤ) :
    #(diagonal_II_set n k) = hi2 n k - lo2 k := by
  have hbij : #(diagonal_II_set n k) = #(Finset.Ico (lo2 k) (hi2 n k)) := by
    refine Finset.card_bij (fun x _ => x.2.1) ?_ ?_ ?_
    · intro x hx
      simp only [diagonal_II_set, mem_filter, mem_univ, true_and] at hx
      simp only [mem_Ico, lo2, hi2]
      split_ifs <;> omega
    · intro x hx y hy hxy
      dsimp at hxy
      simp only [diagonal_II_set, mem_filter, mem_univ, true_and] at hx hy
      ext <;> omega
    · intro j hj
      simp only [mem_Ico, lo2, hi2] at hj
      split_ifs at hj with hk
      · refine ⟨(⟨j + k.toNat, by omega⟩, ⟨j, by omega⟩), ?_, rfl⟩
        simp only [diagonal_II_set, mem_filter, mem_univ, true_and]
        omega
      · refine ⟨(⟨j - (-k).toNat, by omega⟩, ⟨j, by omega⟩), ?_, rfl⟩
        simp only [diagonal_II_set, mem_filter, mem_univ, true_and]
        omega
  rw [hbij, Nat.card_Ico]

private lemma three_dvd_card_diag_I {n k : ℕ} (hn3 : 3 ∣ n) (hk : k < 2 * n - 1) :
    3 ∣ #(diagonal_I_set n k) ↔ k % 3 = 2 := by
  rw [card_diagonal_I_set]
  unfold lo1 hi1
  omega

private lemma three_dvd_card_diag_II {n : ℕ} {k : ℤ} (hn3 : 3 ∣ n)
    (hk1 : -(n : ℤ) + 1 ≤ k) (hk2 : k ≤ (n : ℤ) - 1) :
    3 ∣ #(diagonal_II_set n k) ↔ k % 3 = 0 := by
  rw [card_diagonal_II_set]
  unfold lo2 hi2
  split_ifs <;> omega

private lemma card_filter_mod3_eq_one (m : ℕ) :
    #((Finset.univ : Finset (Fin (3 * m))).filter (fun i => i.1 % 3 = 1)) = m := by
  have hbij : #((Finset.univ : Finset (Fin (3 * m))).filter (fun i => i.1 % 3 = 1)) =
      #(Finset.univ : Finset (Fin m)) := by
    refine Finset.card_bij (fun i hi => ⟨i.1 / 3, by omega⟩) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro a ha b hb hab
      simp only [mem_filter, mem_univ, true_and] at ha hb
      have hab' : a.1 / 3 = b.1 / 3 := congrArg Fin.val hab
      ext; omega
    · intro q _
      refine ⟨⟨3 * q.1 + 1, by omega⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]; omega
      · ext; dsimp; omega
  rw [hbij, Finset.card_fin]

private lemma bal_U {m : ℕ} (A : Matrix (Fin (3 * m)) (Fin (3 * m)) Letters)
    (hrow : ∀ i : Fin (3 * m), 3 * m = 3 * #{j | A i j = Letters.I}) :
    #(Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))) =
      3 * #{x ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))) | A x.1 x.2 = Letters.I} := by
  have h1 : #(Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))) = ∑ _i : Fin (3 * m), (3 * m) := by
    simp [Finset.card_univ, Finset.sum_const, smul_eq_mul]
  have h2 : #{x ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))) | A x.1 x.2 = Letters.I} =
      ∑ i : Fin (3 * m), #{j : Fin (3 * m) | A i j = Letters.I} := by
    have hpart : (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => A x.1 x.2 = Letters.I) =
        Finset.univ.biUnion (fun i : Fin (3 * m) =>
          (Finset.univ.filter (fun j : Fin (3 * m) => A i j = Letters.I)).map
            ⟨fun j => (i, j), fun _ _ h => by simpa using h⟩) := by
      ext ⟨i, j⟩; simp
    rw [hpart, Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun i _ => Finset.card_map _)
    · intro i1 _ i2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => hrow i)

private lemma bal_R1 {m : ℕ} (A : Matrix (Fin (3 * m)) (Fin (3 * m)) Letters)
    (hrow : ∀ i : Fin (3 * m), 3 * m = 3 * #{j | A i j = Letters.I}) :
    #((Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => x.1.1 % 3 = 1)) =
      3 * #{x ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => x.1.1 % 3 = 1) |
        A x.1 x.2 = Letters.I} := by
  let rows := (Finset.univ : Finset (Fin (3 * m))).filter (fun i => i.1 % 3 = 1)
  have h1 : #((Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => x.1.1 % 3 = 1)) =
      ∑ _i ∈ rows, (3 * m) := by
    have hpart : (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => x.1.1 % 3 = 1) =
        rows.biUnion (fun i =>
          Finset.univ.map ⟨fun j : Fin (3 * m) => (i, j), fun _ _ h => by simpa using h⟩) := by
      ext ⟨i, j⟩; simp [rows]
    rw [hpart, Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun i _ => by rw [Finset.card_map, Finset.card_fin])
    · intro i1 _ i2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  have h2 : #{x ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => x.1.1 % 3 = 1) |
        A x.1 x.2 = Letters.I} =
      ∑ i ∈ rows, #{j : Fin (3 * m) | A i j = Letters.I} := by
    have hpart : ((Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => x.1.1 % 3 = 1)).filter
        (fun x => A x.1 x.2 = Letters.I) = rows.biUnion (fun i =>
          (Finset.univ.filter (fun j : Fin (3 * m) => A i j = Letters.I)).map
            ⟨fun j => (i, j), fun _ _ h => by simpa using h⟩) := by
      ext ⟨i, j⟩; simp [rows]
    rw [hpart, Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun i _ => Finset.card_map _)
    · intro i1 _ i2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => hrow i)

private lemma bal_C1 {m : ℕ} (A : Matrix (Fin (3 * m)) (Fin (3 * m)) Letters)
    (hcol : ∀ j : Fin (3 * m), 3 * m = 3 * #{i | A i j = Letters.I}) :
    #((Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => x.2.1 % 3 = 1)) =
      3 * #{x ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => x.2.1 % 3 = 1) |
        A x.1 x.2 = Letters.I} := by
  let cols := (Finset.univ : Finset (Fin (3 * m))).filter (fun j => j.1 % 3 = 1)
  have h1 : #((Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => x.2.1 % 3 = 1)) =
      ∑ _j ∈ cols, (3 * m) := by
    have hpart : (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => x.2.1 % 3 = 1) =
        cols.biUnion (fun j =>
          Finset.univ.map ⟨fun i : Fin (3 * m) => (i, j), fun _ _ h => by simpa using h⟩) := by
      ext ⟨i, j⟩; simp [cols]
    rw [hpart, Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun j _ => by rw [Finset.card_map, Finset.card_fin])
    · intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).2.symm
  have h2 : #{x ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => x.2.1 % 3 = 1) |
        A x.1 x.2 = Letters.I} =
      ∑ j ∈ cols, #{i : Fin (3 * m) | A i j = Letters.I} := by
    have hpart : ((Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => x.2.1 % 3 = 1)).filter
        (fun x => A x.1 x.2 = Letters.I) = cols.biUnion (fun j =>
          (Finset.univ.filter (fun i : Fin (3 * m) => A i j = Letters.I)).map
            ⟨fun i => (i, j), fun _ _ h => by simpa using h⟩) := by
      ext ⟨i, j⟩; simp [cols]
    rw [hpart, Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun j _ => Finset.card_map _)
    · intro j1 _ j2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).2.symm
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => hcol j)

private lemma bal_D1 {m : ℕ} (A : Matrix (Fin (3 * m)) (Fin (3 * m)) Letters)
    (hd1 : ∀ k ∈ Finset.range (2 * (3 * m) - 1), diagonal_I (3 * m) k A) :
    #((Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => (x.1.1 + x.2.1) % 3 = 2)) =
      3 * #{x ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => (x.1.1 + x.2.1) % 3 = 2) |
        A x.1 x.2 = Letters.I} := by
  let ks := (Finset.range (2 * (3 * m) - 1)).filter (fun k => k % 3 = 2)
  have hpart1 : (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => (x.1.1 + x.2.1) % 3 = 2) =
      ks.biUnion (fun k => diagonal_I_set (3 * m) k) := by
    ext ⟨i, j⟩
    simp only [ks, diagonal_I_set, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
    exact ⟨fun hmod => ⟨i.1 + j.1, ⟨by omega, hmod⟩, rfl⟩, fun ⟨k, ⟨_, hmod⟩, hEq⟩ => hEq ▸ hmod⟩
  have hpart2 : ((Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => (x.1.1 + x.2.1) % 3 = 2)).filter
      (fun x => A x.1 x.2 = Letters.I) =
      ks.biUnion (fun k => (diagonal_I_set (3 * m) k).filter (fun x => A x.1 x.2 = Letters.I)) := by
    ext x; rw [mem_filter, hpart1]; simp only [mem_biUnion, mem_filter]
    exact ⟨fun ⟨⟨k, hk, hx⟩, hA⟩ => ⟨k, hk, hx, hA⟩, fun ⟨k, hk, hx, hA⟩ => ⟨⟨k, hk, hx⟩, hA⟩⟩
  have hdisj : ∀ k1 ∈ ks, ∀ k2 ∈ ks, k1 ≠ k2 →
      Disjoint (diagonal_I_set (3 * m) k1) (diagonal_I_set (3 * m) k2) := by
    intro k1 _ k2 _ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [diagonal_I_set, mem_filter, mem_univ, true_and] at hx1 hx2
    exact hne (hx1.symm.trans hx2)
  rw [hpart2, hpart1, Finset.card_biUnion hdisj, Finset.card_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [ks, mem_filter, mem_range] at hk
    have hdvd : 3 ∣ #(diagonal_I_set (3 * m) k) :=
      (three_dvd_card_diag_I ⟨m, rfl⟩ hk.1).2 hk.2
    exact (hd1 k (mem_range.2 hk.1) hdvd).1
  · intro k1 hk1 k2 hk2 hne
    exact (hdisj k1 hk1 k2 hk2 hne).mono (filter_subset _ _) (filter_subset _ _)

private lemma bal_D2 {m : ℕ} (A : Matrix (Fin (3 * m)) (Fin (3 * m)) Letters)
    (hd2 : ∀ k ∈ Finset.Icc (-((3 * m : ℕ) : ℤ) + 1) (((3 * m : ℕ) : ℤ) - 1), diagonal_II (3 * m) k A) :
    #((Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => ((x.1.1 : ℤ) - (x.2.1 : ℤ)) % 3 = 0)) =
      3 * #{x ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => ((x.1.1 : ℤ) - (x.2.1 : ℤ)) % 3 = 0) |
        A x.1 x.2 = Letters.I} := by
  let ks := (Finset.Icc (-((3 * m : ℕ) : ℤ) + 1) (((3 * m : ℕ) : ℤ) - 1)).filter (fun k => k % 3 = 0)
  have hpart1 : (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => ((x.1.1 : ℤ) - (x.2.1 : ℤ)) % 3 = 0) =
      ks.biUnion (fun k => diagonal_II_set (3 * m) k) := by
    ext ⟨i, j⟩
    simp only [ks, diagonal_II_set, mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc]
    exact ⟨fun hmod => ⟨(i.1 : ℤ) - (j.1 : ℤ), ⟨⟨by omega, by omega⟩, hmod⟩, rfl⟩,
      fun ⟨k, ⟨_, hmod⟩, hEq⟩ => hEq ▸ hmod⟩
  have hpart2 : ((Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => ((x.1.1 : ℤ) - (x.2.1 : ℤ)) % 3 = 0)).filter
      (fun x => A x.1 x.2 = Letters.I) =
      ks.biUnion (fun k => (diagonal_II_set (3 * m) k).filter (fun x => A x.1 x.2 = Letters.I)) := by
    ext x; rw [mem_filter, hpart1]; simp only [mem_biUnion, mem_filter]
    exact ⟨fun ⟨⟨k, hk, hx⟩, hA⟩ => ⟨k, hk, hx, hA⟩, fun ⟨k, hk, hx, hA⟩ => ⟨⟨k, hk, hx⟩, hA⟩⟩
  have hdisj : ∀ k1 ∈ ks, ∀ k2 ∈ ks, k1 ≠ k2 →
      Disjoint (diagonal_II_set (3 * m) k1) (diagonal_II_set (3 * m) k2) := by
    intro k1 _ k2 _ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [diagonal_II_set, mem_filter, mem_univ, true_and] at hx1 hx2
    exact hne (hx1.symm.trans hx2)
  rw [hpart2, hpart1, Finset.card_biUnion hdisj, Finset.card_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [ks, mem_filter, mem_Icc] at hk
    have hdvd : 3 ∣ #(diagonal_II_set (3 * m) k) :=
      (three_dvd_card_diag_II ⟨m, rfl⟩ hk.1.1 hk.1.2).2 hk.2
    exact (hd2 k (mem_Icc.2 hk.1) hdvd).1
  · intro k1 hk1 k2 hk2 hne
    exact (hdisj k1 hk1 k2 hk2 hne).mono (filter_subset _ _) (filter_subset _ _)

private lemma sum_indicator_identity {m : ℕ} (T : Finset (Fin (3 * m) × Fin (3 * m))) :
    #{x ∈ T | (x.1.1 + x.2.1) % 3 = 2} +
    #{x ∈ T | ((x.1.1 : ℤ) - (x.2.1 : ℤ)) % 3 = 0} +
    #{x ∈ T | x.1.1 % 3 = 1} +
    #{x ∈ T | x.2.1 % 3 = 1} =
    #T + 3 * #{x ∈ T | x.1.1 % 3 = 1 ∧ x.2.1 % 3 = 1} := by
  have hpt : ∀ x : Fin (3 * m) × Fin (3 * m),
      (if (x.1.1 + x.2.1) % 3 = 2 then (1 : ℕ) else 0) +
      (if ((x.1.1 : ℤ) - (x.2.1 : ℤ)) % 3 = 0 then 1 else 0) +
      (if x.1.1 % 3 = 1 then 1 else 0) +
      (if x.2.1 % 3 = 1 then 1 else 0) =
      1 + 3 * (if x.1.1 % 3 = 1 ∧ x.2.1 % 3 = 1 then 1 else 0) := by
    intro ⟨i, j⟩
    split_ifs <;> omega
  have hs := Finset.sum_congr (s₁ := T) (s₂ := T) rfl (fun x _ => hpt x)
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
    smul_eq_mul, mul_one, ← Finset.mul_sum] at hs
  exact hs

private lemma necessity {n : ℕ} (h : exists_valid_table n) : 9 ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero 9
  rcases h with ⟨A, hrow, hcol, hd1, hd2⟩
  have hn3 : 3 ∣ n := by
    have h0 := (hrow ⟨0, hn⟩).1
    exact ⟨#{j | A ⟨0, hn⟩ j = Letters.I}, h0⟩
  rcases hn3 with ⟨m, rfl⟩
  have hsum_U := sum_indicator_identity (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m)))
  have hsum_I := sum_indicator_identity
    ((Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => A x.1 x.2 = Letters.I))
  have hfc : ∀ (q : Fin (3 * m) × Fin (3 * m) → Prop) [DecidablePred q],
      #{x ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter (fun x => A x.1 x.2 = Letters.I) | q x} =
      #{x ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter q | A x.1 x.2 = Letters.I} :=
    fun q _ => congrArg Finset.card (Finset.filter_comm _ _ _)
  rw [hfc, hfc, hfc, hfc, hfc] at hsum_I
  have hbal_U := bal_U A (fun i => (hrow i).1)
  have hbal_R1 := bal_R1 A (fun i => (hrow i).1)
  have hbal_C1 := bal_C1 A (fun j => (hcol j).1)
  have hbal_D1 := bal_D1 A hd1
  have hbal_D2 := bal_D2 A hd2
  have hS_eq : #((Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter
      (fun x => x.1.1 % 3 = 1 ∧ x.2.1 % 3 = 1)) =
      3 * #{x ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter
        (fun x => x.1.1 % 3 = 1 ∧ x.2.1 % 3 = 1) | A x.1 x.2 = Letters.I} := by
    linarith
  have hS_card : #((Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter
      (fun x => x.1.1 % 3 = 1 ∧ x.2.1 % 3 = 1)) = m * m := by
    have hS_prod : (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter
        (fun x => x.1.1 % 3 = 1 ∧ x.2.1 % 3 = 1) =
        ((Finset.univ : Finset (Fin (3 * m))).filter (fun i => i.1 % 3 = 1)) ×ˢ
        ((Finset.univ : Finset (Fin (3 * m))).filter (fun j => j.1 % 3 = 1)) := by
      ext ⟨i, j⟩; simp
    rw [hS_prod, Finset.card_product, card_filter_mod3_eq_one]
  have h3_dvd_mm : 3 ∣ m * m :=
    ⟨#{x ∈ (Finset.univ : Finset (Fin (3 * m) × Fin (3 * m))).filter
      (fun x => x.1.1 % 3 = 1 ∧ x.2.1 % 3 = 1) | A x.1 x.2 = Letters.I}, by linarith⟩
  have h3_dvd_m : 3 ∣ m := by
    rcases Nat.Prime.dvd_mul Nat.prime_three |>.1 h3_dvd_mm with h3 | h3 <;> exact h3
  rcases h3_dvd_m with ⟨t, rfl⟩
  exact ⟨t, by ring⟩

private def letterOfMod (r : ℕ) : Letters :=
  match r % 3 with
  | 0 => Letters.I
  | 1 => Letters.M
  | _ => Letters.O

private lemma letterOfMod_eq_I (r : ℕ) : letterOfMod r = Letters.I ↔ r % 3 = 0 := by
  unfold letterOfMod
  have h : r % 3 < 3 := Nat.mod_lt _ (by omega)
  interval_cases (r % 3) <;> simp

private lemma letterOfMod_eq_M (r : ℕ) : letterOfMod r = Letters.M ↔ r % 3 = 1 := by
  unfold letterOfMod
  have h : r % 3 < 3 := Nat.mod_lt _ (by omega)
  interval_cases (r % 3) <;> simp

private lemma letterOfMod_eq_O (r : ℕ) : letterOfMod r = Letters.O ↔ r % 3 = 2 := by
  unfold letterOfMod
  have h : r % 3 < 3 := Nat.mod_lt _ (by omega)
  interval_cases (r % 3) <;> simp

private lemma card_Ico_mod3_plus (a b t : ℕ) (ht : t < 3) :
    #((Finset.Ico (3 * a) (3 * b)).filter (fun j => (j % 3 + j / 3) % 3 = t)) = b - a := by
  have hbij : #((Finset.Ico (3 * a) (3 * b)).filter (fun j => (j % 3 + j / 3) % 3 = t)) =
      #(Finset.Ico a b) := by
    refine Finset.card_bij (fun j _ => j / 3) ?_ ?_ ?_
    · intro j hj; simp only [mem_filter, mem_Ico] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 hq
      dsimp at hq
      simp only [mem_filter, mem_Ico] at hj1 hj2
      omega
    · intro q hq
      simp only [mem_Ico] at hq
      let r := (t + 3 - q % 3) % 3
      refine ⟨3 * q + r, ?_, by dsimp [r]; omega⟩
      simp only [mem_filter, mem_Ico]
      refine ⟨⟨by dsimp [r]; omega, by dsimp [r]; omega⟩, by dsimp [r]; omega⟩
  rw [hbij, Nat.card_Ico]

private lemma card_Ico_mod3_minus (a b t : ℕ) (ht : t < 3) :
    #((Finset.Ico (3 * a) (3 * b)).filter (fun j => (2 - j % 3 + j / 3) % 3 = t)) = b - a := by
  have hbij : #((Finset.Ico (3 * a) (3 * b)).filter (fun j => (2 - j % 3 + j / 3) % 3 = t)) =
      #(Finset.Ico a b) := by
    refine Finset.card_bij (fun j _ => j / 3) ?_ ?_ ?_
    · intro j hj; simp only [mem_filter, mem_Ico] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 hq
      dsimp at hq
      simp only [mem_filter, mem_Ico] at hj1 hj2
      omega
    · intro q hq
      simp only [mem_Ico] at hq
      let r := (2 + q % 3 + 3 - t) % 3
      refine ⟨3 * q + r, ?_, by dsimp [r]; omega⟩
      simp only [mem_filter, mem_Ico]
      refine ⟨⟨by dsimp [r]; omega, by dsimp [r]; omega⟩, by dsimp [r]; omega⟩
  rw [hbij, Nat.card_Ico]

private lemma sufficiency {n : ℕ} (h9 : 9 ∣ n) : exists_valid_table n := by
  rcases h9 with ⟨m, rfl⟩
  let A : Matrix (Fin (9 * m)) (Fin (9 * m)) Letters :=
    fun i j => letterOfMod (i.1 % 3 + j.1 / 3)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i
    have hrow_t : ∀ t < 3,
        #{j : Fin (9 * m) | (i.1 % 3 + j.1 / 3) % 3 = t} = 3 * m := by
      intro t ht
      have hbij : #{j : Fin (9 * m) | (i.1 % 3 + j.1 / 3) % 3 = t} =
          #(Finset.univ : Finset (Fin m × Fin 3)) := by
        refine Finset.card_bij (fun j _ => (⟨j.1 / 9, by omega⟩, ⟨j.1 % 3, by omega⟩)) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro j1 hj1 j2 hj2 heq
          simp only [mem_filter, mem_univ, true_and] at hj1 hj2
          have h1 : j1.1 / 9 = j2.1 / 9 := congrArg (fun p => p.1.1) heq
          have h2 : j1.1 % 3 = j2.1 % 3 := congrArg (fun p => p.2.1) heq
          ext; omega
        · intro ⟨q, s⟩ _
          let r := (t + 3 - i.1 % 3) % 3
          refine ⟨⟨9 * q.1 + 3 * r + s.1, by dsimp [r]; omega⟩, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]; dsimp [r]; omega
          · ext <;> (dsimp [r]; omega)
      rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [A, letterOfMod_eq_I]; rw [hrow_t 0 (by omega)]; ring
    · simp only [A, letterOfMod_eq_M]; rw [hrow_t 1 (by omega)]; ring
    · simp only [A, letterOfMod_eq_O]; rw [hrow_t 2 (by omega)]; ring
  · intro j
    have hcol_t : ∀ t < 3,
        #{i : Fin (9 * m) | (i.1 % 3 + j.1 / 3) % 3 = t} = 3 * m := by
      intro t ht
      have hbij : #{i : Fin (9 * m) | (i.1 % 3 + j.1 / 3) % 3 = t} =
          #(Finset.univ : Finset (Fin (3 * m))) := by
        refine Finset.card_bij (fun i _ => ⟨i.1 / 3, by omega⟩) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro i1 hi1 i2 hi2 heq
          simp only [mem_filter, mem_univ, true_and] at hi1 hi2
          have h1 : i1.1 / 3 = i2.1 / 3 := congrArg Fin.val heq
          ext; omega
        · intro q _
          let r := (t + 3 - (j.1 / 3) % 3) % 3
          refine ⟨⟨3 * q.1 + r, by dsimp [r]; omega⟩, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]; dsimp [r]; omega
          · ext; dsimp [r]; omega
      rw [hbij, Finset.card_fin]
    refine ⟨?_, ?_, ?_⟩
    · simp only [A, letterOfMod_eq_I]; rw [hcol_t 0 (by omega)]; ring
    · simp only [A, letterOfMod_eq_M]; rw [hcol_t 1 (by omega)]; ring
    · simp only [A, letterOfMod_eq_O]; rw [hcol_t 2 (by omega)]; ring
  · intro k hk hdvd
    rw [mem_range] at hk
    have hkmod : k % 3 = 2 := (three_dvd_card_diag_I ⟨3 * m, by ring⟩ hk).1 hdvd
    have hlo3 : lo1 (9 * m) k % 3 = 0 := by unfold lo1; omega
    have hhi3 : hi1 (9 * m) k % 3 = 0 := by unfold hi1; omega
    let a := lo1 (9 * m) k / 3
    let b := hi1 (9 * m) k / 3
    have ha_eq : 3 * a = lo1 (9 * m) k := by dsimp [a]; omega
    have hb_eq : 3 * b = hi1 (9 * m) k := by dsimp [b]; omega
    have hcard : #(diagonal_I_set (9 * m) k) = 3 * (b - a) := by
      rw [card_diagonal_I_set]; omega
    have hdiag_t : ∀ t < 3,
        #{x ∈ diagonal_I_set (9 * m) k | (x.1.1 % 3 + x.2.1 / 3) % 3 = t} = b - a := by
      intro t ht
      have hbij : #{x ∈ diagonal_I_set (9 * m) k | (x.1.1 % 3 + x.2.1 / 3) % 3 = t} =
          #((Finset.Ico (3 * a) (3 * b)).filter (fun j => (2 - j % 3 + j / 3) % 3 = t)) := by
        refine Finset.card_bij (fun x _ => x.2.1) ?_ ?_ ?_
        · intro x hx
          simp only [diagonal_I_set, mem_filter, mem_univ, true_and, mem_Ico] at hx ⊢
          refine ⟨⟨by unfold lo1 at ha_eq; omega, by unfold hi1 at hb_eq; omega⟩, by omega⟩
        · intro x hx y hy hxy
          dsimp at hxy
          simp only [diagonal_I_set, mem_filter, mem_univ, true_and] at hx hy
          ext <;> omega
        · intro j hj
          simp only [mem_filter, mem_Ico] at hj
          have hlo : lo1 (9 * m) k ≤ j := by omega
          have hhi : j < hi1 (9 * m) k := by omega
          unfold lo1 at hlo; unfold hi1 at hhi
          refine ⟨(⟨k - j, by omega⟩, ⟨j, by omega⟩), ?_, rfl⟩
          simp only [diagonal_I_set, mem_filter, mem_univ, true_and]
          exact ⟨by omega, by omega⟩
      rw [hbij, card_Ico_mod3_minus a b t ht]
    refine ⟨?_, ?_, ?_⟩
    · simp only [A, letterOfMod_eq_I]; rw [hcard, hdiag_t 0 (by omega)]
    · simp only [A, letterOfMod_eq_M]; rw [hcard, hdiag_t 1 (by omega)]
    · simp only [A, letterOfMod_eq_O]; rw [hcard, hdiag_t 2 (by omega)]
  · intro k hk hdvd
    rw [mem_Icc] at hk
    have hkmod : k % 3 = 0 := (three_dvd_card_diag_II ⟨3 * m, by ring⟩ hk.1 hk.2).1 hdvd
    have hlo3 : lo2 k % 3 = 0 := by unfold lo2; omega
    have hhi3 : hi2 (9 * m) k % 3 = 0 := by unfold hi2; split_ifs <;> omega
    let a := lo2 k / 3
    let b := hi2 (9 * m) k / 3
    have ha_eq : 3 * a = lo2 k := by dsimp [a]; omega
    have hb_eq : 3 * b = hi2 (9 * m) k := by dsimp [b]; omega
    have hcard : #(diagonal_II_set (9 * m) k) = 3 * (b - a) := by
      rw [card_diagonal_II_set]; omega
    have hdiag_t : ∀ t < 3,
        #{x ∈ diagonal_II_set (9 * m) k | (x.1.1 % 3 + x.2.1 / 3) % 3 = t} = b - a := by
      intro t ht
      have hbij : #{x ∈ diagonal_II_set (9 * m) k | (x.1.1 % 3 + x.2.1 / 3) % 3 = t} =
          #((Finset.Ico (3 * a) (3 * b)).filter (fun j => (j % 3 + j / 3) % 3 = t)) := by
        refine Finset.card_bij (fun x _ => x.2.1) ?_ ?_ ?_
        · intro x hx
          simp only [diagonal_II_set, mem_filter, mem_univ, true_and, mem_Ico] at hx ⊢
          refine ⟨⟨by unfold lo2 at ha_eq; omega, by unfold hi2 at hb_eq; split_ifs at hb_eq <;> omega⟩, by omega⟩
        · intro x hx y hy hxy
          dsimp at hxy
          simp only [diagonal_II_set, mem_filter, mem_univ, true_and] at hx hy
          ext <;> omega
        · intro j hj
          simp only [mem_filter, mem_Ico] at hj
          have hlo : lo2 k ≤ j := by omega
          have hhi : j < hi2 (9 * m) k := by omega
          unfold lo2 at hlo; unfold hi2 at hhi
          split_ifs at hhi with hkn
          · refine ⟨(⟨j + k.toNat, by omega⟩, ⟨j, by omega⟩), ?_, rfl⟩
            simp only [diagonal_II_set, mem_filter, mem_univ, true_and]
            exact ⟨by omega, by omega⟩
          · refine ⟨(⟨j - (-k).toNat, by omega⟩, ⟨j, by omega⟩), ?_, rfl⟩
            simp only [diagonal_II_set, mem_filter, mem_univ, true_and]
            exact ⟨by omega, by omega⟩
      rw [hbij, card_Ico_mod3_plus a b t ht]
    refine ⟨?_, ?_, ?_⟩
    · simp only [A, letterOfMod_eq_I]; rw [hcard, hdiag_t 0 (by omega)]
    · simp only [A, letterOfMod_eq_M]; rw [hcard, hdiag_t 1 (by omega)]
    · simp only [A, letterOfMod_eq_O]; rw [hcard, hdiag_t 2 (by omega)]

end Imo2016P2Proof

theorem imo_2016_p2 : {n | exists_valid_table n} = (({n | 9 ∣ n}) : Set ℕ ) := by
  ext n
  exact ⟨Imo2016P2Proof.necessity, Imo2016P2Proof.sufficiency⟩
