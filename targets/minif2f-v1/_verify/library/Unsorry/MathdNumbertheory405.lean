import Mathlib

open BigOperators Real Nat Topology Rat

theorem mathd_numbertheory_405 (a b c : ℕ) (t : ℕ → ℕ) (h₀ : t 0 = 0) (h₁ : t 1 = 1)
  (h₂ : ∀ n > 1, t n = t (n - 2) + t (n - 1)) (h₃ : a ≡ 5 [MOD 16]) (h₄ : b ≡ 10 [MOD 16])
  (h₅ : c ≡ 15 [MOD 16]) : (t a + t b + t c) % 7 = 5 := by
  have hstep : ∀ n, t (n + 2) = t n + t (n + 1) := by
    intro n
    have h := h₂ (n + 2) (by omega)
    simpa using h
  have ht2 : t 2 = 1 := by simpa [h₀, h₁] using hstep 0
  have ht3 : t 3 = 2 := by simpa [h₁, ht2] using hstep 1
  have ht4 : t 4 = 3 := by simpa [ht2, ht3] using hstep 2
  have ht5 : t 5 = 5 := by simpa [ht3, ht4] using hstep 3
  have ht6 : t 6 = 8 := by simpa [ht4, ht5] using hstep 4
  have ht7 : t 7 = 13 := by simpa [ht5, ht6] using hstep 5
  have ht8 : t 8 = 21 := by simpa [ht6, ht7] using hstep 6
  have ht9 : t 9 = 34 := by simpa [ht7, ht8] using hstep 7
  have ht10 : t 10 = 55 := by simpa [ht8, ht9] using hstep 8
  have ht11 : t 11 = 89 := by simpa [ht9, ht10] using hstep 9
  have ht12 : t 12 = 144 := by simpa [ht10, ht11] using hstep 10
  have ht13 : t 13 = 233 := by simpa [ht11, ht12] using hstep 11
  have ht14 : t 14 = 377 := by simpa [ht12, ht13] using hstep 12
  have ht15 : t 15 = 610 := by simpa [ht13, ht14] using hstep 13
  have ht16 : t 16 = 987 := by simpa [ht14, ht15] using hstep 14
  have ht17 : t 17 = 1597 := by simpa [ht15, ht16] using hstep 15
  have hper : ∀ n, t (n + 16) % 7 = t n % 7 ∧ t (n + 17) % 7 = t (n + 1) % 7 := by
    intro n
    induction n with
    | zero =>
      simp [h₀, h₁, ht16, ht17]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hL : t (k + 1 + 17) = t (k + 16) + t (k + 17) := by
        have h := hstep (k + 16)
        rwa [show k + 16 + 2 = k + 1 + 17 by omega, show k + 16 + 1 = k + 17 by omega] at h
      have hR : t (k + 1 + 1) = t k + t (k + 1) := by
        have h := hstep k
        rwa [show k + 2 = k + 1 + 1 by omega] at h
      rw [hL, hR]
      omega
  have hmod : ∀ q r, t (16 * q + r) % 7 = t r % 7 := by
    intro q r
    induction q with
    | zero => simp
    | succ k ih =>
      have hrew : 16 * (k + 1) + r = (16 * k + r) + 16 := by omega
      rw [hrew, (hper (16 * k + r)).1, ih]
  have hred : ∀ n, t n % 7 = t (n % 16) % 7 := by
    intro n
    have hdiv := hmod (n / 16) (n % 16)
    rwa [Nat.div_add_mod] at hdiv
  have ha : a % 16 = 5 := by simpa [Nat.ModEq] using h₃
  have hb : b % 16 = 10 := by simpa [Nat.ModEq] using h₄
  have hc : c % 16 = 15 := by simpa [Nat.ModEq] using h₅
  have hta : t a % 7 = 5 := by simp [hred a, ha, ht5]
  have htb : t b % 7 = 6 := by simp [hred b, hb, ht10]
  have htc : t c % 7 = 1 := by simp [hred c, hc, ht15]
  omega
