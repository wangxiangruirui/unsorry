import Mathlib

open Topology Filter Nat

theorem putnam_2000_b2 : (∀ m n : ℕ, m ≥ 1 → n ≥ m → n ∣ Nat.gcd m n * Nat.choose n m) := by
  intro m n hm hnm
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans hm hnm)
  have hcho : (m' + 1) * Nat.choose (n' + 1) (m' + 1) = (n' + 1) * Nat.choose n' m' := by
    rw [mul_comm, Nat.add_one_mul_choose_eq]
  have hbez : ((Nat.gcd (m' + 1) (n' + 1) : ℕ) : ℤ) =
      ((m' + 1 : ℕ) : ℤ) * Nat.gcdA (m' + 1) (n' + 1) +
      ((n' + 1 : ℕ) : ℤ) * Nat.gcdB (m' + 1) (n' + 1) :=
    Nat.gcd_eq_gcd_ab (m' + 1) (n' + 1)
  have hdvd_int : ((n' + 1 : ℕ) : ℤ) ∣
      ((Nat.gcd (m' + 1) (n' + 1) * Nat.choose (n' + 1) (m' + 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hbez, add_mul]
    refine dvd_add ?_ ?_
    · have hcho_int : ((m' + 1 : ℕ) : ℤ) * (Nat.choose (n' + 1) (m' + 1) : ℤ) =
          ((n' + 1 : ℕ) : ℤ) * (Nat.choose n' m' : ℤ) := by exact_mod_cast hcho
      refine ⟨Nat.gcdA (m' + 1) (n' + 1) * (Nat.choose n' m' : ℤ), ?_⟩
      calc ((m' + 1 : ℕ) : ℤ) * Nat.gcdA (m' + 1) (n' + 1) * (Nat.choose (n' + 1) (m' + 1) : ℤ)
          = Nat.gcdA (m' + 1) (n' + 1) *
              (((m' + 1 : ℕ) : ℤ) * (Nat.choose (n' + 1) (m' + 1) : ℤ)) := by ring
        _ = Nat.gcdA (m' + 1) (n' + 1) * (((n' + 1 : ℕ) : ℤ) * (Nat.choose n' m' : ℤ)) := by
            rw [hcho_int]
        _ = ((n' + 1 : ℕ) : ℤ) * (Nat.gcdA (m' + 1) (n' + 1) * (Nat.choose n' m' : ℤ)) := by ring
    · refine ⟨Nat.gcdB (m' + 1) (n' + 1) * (Nat.choose (n' + 1) (m' + 1) : ℤ), ?_⟩
      ring
  exact Int.ofNat_dvd.mp hdvd_int
