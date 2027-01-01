import Mathlib

open Nat
abbrev putnam_1989_b2_solution : Prop := True

private def spow {S : Type} [Semigroup S] (a : S) (n : ℕ) : S :=
  (a * ·)^[n] a

private lemma spow_succ {S : Type} [Semigroup S] (a : S) (n : ℕ) :
    spow a (n + 1) = a * spow a n :=
  Function.iterate_succ_apply' (a * ·) n a

private lemma spow_add {S : Type} [Semigroup S] (a : S) (m n : ℕ) :
    spow a (m + n + 1) = spow a m * spow a n := by
  induction m with
  | zero =>
    simpa [spow] using spow_succ a n
  | succ m ih =>
    have h1 : m + 1 + n + 1 = (m + n + 1) + 1 := by omega
    rw [h1, spow_succ, ih, spow_succ, mul_assoc]

private lemma spow_comm_self {S : Type} [Semigroup S] (a : S) (n : ℕ) :
    spow a n * a = a * spow a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spow_succ, mul_assoc, ih]

private lemma exists_spow_eq {S : Type} [Semigroup S] (a : S)
    (h_fin : {(a * ·)^[n] a | n : ℕ}.Finite) :
    ∃ i d : ℕ, 0 < d ∧ spow a i = spow a (i + d) := by
  haveI : Finite ↑{(a * ·)^[n] a | n : ℕ} := h_fin.to_subtype
  let f : ℕ → ↑{(a * ·)^[n] a | n : ℕ} := fun n => ⟨spow a n, ⟨n, rfl⟩⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hval : spow a i = spow a j := congrArg Subtype.val heq
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨i, j - i, by omega, by rwa [Nat.add_sub_cancel' (le_of_lt hlt)]⟩
  · exact ⟨j, i - j, by omega, by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact hval.symm⟩

theorem putnam_1989_b2 :
    (∀ (S : Type) [Nonempty S] [Semigroup S] [IsCancelMul S]
      (_ : ∀ a : S, {(a * ·)^[n] a | n : ℕ}.Finite),
      ∃ e : S, ∀ x, e * x = x ∧ x * e = x ∧ ∃ y, x * y = e ∧ y * x = e) ↔
    putnam_1989_b2_solution := by
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  intro S hne _ _ h_fin
  obtain ⟨a₀⟩ := hne
  obtain ⟨i₀, d₀, hd₀, heq₀⟩ := exists_spow_eq a₀ (h_fin a₀)
  let e : S := spow a₀ (d₀ - 1)
  have hright_a₀ : spow a₀ i₀ * e = spow a₀ i₀ := by
    have hidx : i₀ + d₀ = i₀ + (d₀ - 1) + 1 := by omega
    rw [hidx, spow_add] at heq₀
    exact heq₀.symm
  have he_left : ∀ x : S, e * x = x := by
    intro x
    apply mul_left_cancel (a := spow a₀ i₀)
    rw [← mul_assoc, hright_a₀]
  have he_right : ∀ x : S, x * e = x := by
    intro x
    apply mul_right_cancel (b := e)
    rw [mul_assoc, he_left e]
  refine ⟨e, fun x => ⟨he_left x, he_right x, ?_⟩⟩
  obtain ⟨i, d, hd, heq⟩ := exists_spow_eq x (h_fin x)
  have hmul : spow x i * spow x (d - 1) = spow x i * e := by
    have hidx : i + d = i + (d - 1) + 1 := by omega
    rw [hidx, spow_add] at heq
    rw [he_right]
    exact heq.symm
  have hpow_e : spow x (d - 1) = e := mul_left_cancel hmul
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hlt
  · have hxe : x = e := by simpa [spow] using hpow_e
    exact ⟨e, by rw [hxe, he_left], by rw [hxe, he_left]⟩
  · refine ⟨spow x (d - 2), ?_, ?_⟩
    · have h1 : d - 1 = (d - 2) + 1 := by omega
      rw [h1, spow_succ] at hpow_e
      exact hpow_e
    · have h1 : d - 1 = (d - 2) + 1 := by omega
      rw [h1, spow_succ, ← spow_comm_self] at hpow_e
      exact hpow_e
