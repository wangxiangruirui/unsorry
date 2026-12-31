import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_543 : (∑ _k ∈ Nat.divisors (30 ^ 4), 1) - 2 = 123 := by
  have hcard : ∀ n : ℕ, (∑ _k ∈ Nat.divisors n, 1) = (Nat.divisors n).card := by
    intro n
    simp
  have hpow : ∀ {p k : ℕ}, Nat.Prime p → (Nat.divisors (p ^ k)).card = k + 1 := by
    intro p k hp
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  have h30 : (30 : ℕ) ^ 4 = 2 ^ 4 * (3 ^ 4 * 5 ^ 4) := by norm_num
  have hcop1 : Nat.Coprime (2 ^ 4) (3 ^ 4 * 5 ^ 4) := by norm_num
  have hcop2 : Nat.Coprime (3 ^ 4) (5 ^ 4) := by norm_num
  have h2 : (Nat.divisors (2 ^ 4)).card = 5 := hpow (by norm_num)
  have h3 : (Nat.divisors (3 ^ 4)).card = 5 := hpow (by norm_num)
  have h5 : (Nat.divisors (5 ^ 4)).card = 5 := hpow (by norm_num)
  have htot : (Nat.divisors (30 ^ 4)).card = 125 := by
    calc (Nat.divisors (30 ^ 4)).card
        = (Nat.divisors (2 ^ 4 * (3 ^ 4 * 5 ^ 4))).card :=
          congrArg (fun m => (Nat.divisors m).card) h30
      _ = (Nat.divisors (2 ^ 4)).card * (Nat.divisors (3 ^ 4 * 5 ^ 4)).card :=
          hcop1.card_divisors_mul
      _ = (Nat.divisors (2 ^ 4)).card *
            ((Nat.divisors (3 ^ 4)).card * (Nat.divisors (5 ^ 4)).card) :=
          congrArg ((Nat.divisors (2 ^ 4)).card * ·) hcop2.card_divisors_mul
      _ = 5 * (5 * 5) := by rw [h2, h3, h5]
      _ = 125 := by norm_num
  have hsum : (∑ _k ∈ Nat.divisors (30 ^ 4), 1) = 125 := (hcard (30 ^ 4)).trans htot
  rw [hsum]
