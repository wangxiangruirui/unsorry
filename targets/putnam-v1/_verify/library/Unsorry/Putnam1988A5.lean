import Mathlib

open Set Filter Topology

theorem putnam_1988_a5 : (∃ f : ℝ → ℝ, (∀ x > 0, f (f x) = 6 * x - f x ∧ f x > 0) ∧ (∀ g : ℝ → ℝ, (∀ x > 0, g (g x) = 6 * x - g x ∧ g x > 0) → (∀ x > 0, f x = g x))) := by
  refine ⟨fun x => 2 * x, ?_, ?_⟩
  · intro x hx
    exact ⟨by ring, by linarith⟩
  · intro g hg x hx
    let a : ℕ → ℝ := fun n => g^[n] x
    have ha_pos : ∀ n : ℕ, 0 < a n := by
      intro n
      induction n with
      | zero => exact hx
      | succ n ih =>
        have hstep : a (n + 1) = g (a n) := Function.iterate_succ_apply' g n x
        rw [hstep]
        exact (hg (a n) ih).2
    have ha_rec : ∀ n : ℕ, a (n + 2) = 6 * a n - a (n + 1) := by
      intro n
      have h1 : a (n + 1) = g (a n) := Function.iterate_succ_apply' g n x
      have h2 : a (n + 2) = g (a (n + 1)) := Function.iterate_succ_apply' g (n + 1) x
      rw [h2, h1]
      exact (hg (a n) (ha_pos n)).1
    let A : ℝ := (3 * a 0 + a 1) / 5
    let B : ℝ := (2 * a 0 - a 1) / 5
    have hclosed : ∀ n : ℕ, a n = A * 2 ^ n + B * (-3) ^ n ∧
        a (n + 1) = A * 2 ^ (n + 1) + B * (-3) ^ (n + 1) := by
      intro n
      induction n with
      | zero =>
        constructor
        · dsimp only [A, B]; ring
        · dsimp only [A, B]; ring
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        rw [ha_rec n, ih.1, ih.2]
        ring
    have hbern : ∀ m : ℕ, 1 + (m : ℝ) / 2 ≤ ((3 : ℝ) / 2) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        push_cast
        rw [pow_succ]
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
    have hB : B = 0 := by
      rcases lt_trichotomy B 0 with hBneg | hBeq | hBpos
      · obtain ⟨k, hk⟩ := exists_nat_gt (A / (-B))
        have hpos_2k : 0 < a (2 * k) := ha_pos (2 * k)
        have heq_2k : a (2 * k) = A * 2 ^ (2 * k) + B * (-3) ^ (2 * k) := (hclosed (2 * k)).1
        have hpow_neg : ((-3 : ℝ)) ^ (2 * k) = (3 : ℝ) ^ (2 * k) := by
          rw [pow_mul, show ((-3 : ℝ)) ^ 2 = (3 : ℝ) ^ 2 by norm_num, ← pow_mul]
        rw [hpow_neg] at heq_2k
        have h2pos : (0 : ℝ) < 2 ^ (2 * k) := by positivity
        have hdiv : 0 < A + B * ((3 : ℝ) / 2) ^ (2 * k) := by
          have hmul : (A + B * ((3 : ℝ) / 2) ^ (2 * k)) * 2 ^ (2 * k) = a (2 * k) := by
            rw [heq_2k, add_mul, mul_assoc, div_pow, div_mul_cancel₀ _ h2pos.ne']
          nlinarith
        have hbm : (1 : ℝ) + ((2 * k : ℕ) : ℝ) / 2 ≤ ((3 : ℝ) / 2) ^ (2 * k) := hbern (2 * k)
        have hge : A / (-B) < ((3 : ℝ) / 2) ^ (2 * k) := by
          push_cast at hbm
          linarith
        have hmul_lt : A < (-B) * ((3 : ℝ) / 2) ^ (2 * k) := by
          rw [mul_comm]
          exact (div_lt_iff₀ (by linarith : 0 < -B)).mp hge
        linarith
      · exact hBeq
      · obtain ⟨k, hk⟩ := exists_nat_gt (A / B)
        have hpos_2k1 : 0 < a (2 * k + 1) := ha_pos (2 * k + 1)
        have heq_2k1 : a (2 * k + 1) = A * 2 ^ (2 * k + 1) + B * (-3) ^ (2 * k + 1) :=
          (hclosed (2 * k + 1)).1
        have hpow_neg : ((-3 : ℝ)) ^ (2 * k + 1) = -((3 : ℝ) ^ (2 * k + 1)) := by
          rw [pow_succ, pow_mul, show ((-3 : ℝ)) ^ 2 = (3 : ℝ) ^ 2 by norm_num, ← pow_mul, pow_succ]
          ring
        rw [hpow_neg] at heq_2k1
        have h2pos : (0 : ℝ) < 2 ^ (2 * k + 1) := by positivity
        have hdiv : 0 < A - B * ((3 : ℝ) / 2) ^ (2 * k + 1) := by
          have hmul : (A - B * ((3 : ℝ) / 2) ^ (2 * k + 1)) * 2 ^ (2 * k + 1) = a (2 * k + 1) := by
            rw [heq_2k1, sub_mul, mul_assoc, div_pow, div_mul_cancel₀ _ h2pos.ne']
            ring
          nlinarith
        have hbm : (1 : ℝ) + ((2 * k + 1 : ℕ) : ℝ) / 2 ≤ ((3 : ℝ) / 2) ^ (2 * k + 1) :=
          hbern (2 * k + 1)
        have hge : A / B < ((3 : ℝ) / 2) ^ (2 * k + 1) := by
          push_cast at hbm
          linarith
        have hmul_lt : A < B * ((3 : ℝ) / 2) ^ (2 * k + 1) := by
          rw [mul_comm]
          exact (div_lt_iff₀ hBpos).mp hge
        linarith
    have ha0 : a 0 = x := rfl
    have ha1 : a 1 = g x := rfl
    dsimp only [B] at hB
    linarith
