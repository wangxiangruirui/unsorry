import Mathlib

open MvPolynomial Set Nat

private def listLcm (m : ℕ) : ℕ :=
  ((List.range m).map succ).foldl Nat.lcm 1

private lemma foldl_lcm_shift (l : List ℕ) (acc : ℕ) :
    l.foldl Nat.lcm acc = Nat.lcm acc (l.foldl Nat.lcm 1) := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (Nat.lcm acc a), ih (Nat.lcm 1 a), Nat.lcm_one_left, Nat.lcm_assoc]

private lemma listLcm_zero : listLcm 0 = 1 := rfl

private lemma listLcm_succ (m : ℕ) : listLcm (m + 1) = Nat.lcm (listLcm m) (m + 1) := by
  dsimp only [listLcm]
  rw [List.range_succ, List.map_append, List.foldl_append]
  simp

private lemma listLcm_ne_zero (m : ℕ) : listLcm m ≠ 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [listLcm_succ]
    exact Nat.lcm_ne_zero ih (Nat.succ_ne_zero m)

private lemma prime_pow_dvd_lcm_iff {p a b k : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    p ^ k ∣ Nat.lcm a b ↔ p ^ k ∣ a ∨ p ^ k ∣ b := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb),
    hp.pow_dvd_iff_le_factorization ha, hp.pow_dvd_iff_le_factorization hb,
    Nat.factorization_lcm ha hb, Finsupp.sup_apply, le_sup_iff]

private lemma prime_pow_dvd_listLcm_iff {p m k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ^ k ∣ listLcm m ↔ p ^ k ≤ m := by
  induction m with
  | zero =>
    rw [listLcm_zero]
    have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    constructor
    · intro h; have := Nat.le_of_dvd one_pos h; omega
    · intro h; omega
  | succ m ih =>
    rw [listLcm_succ, prime_pow_dvd_lcm_iff hp (listLcm_ne_zero m) (Nat.succ_ne_zero m), ih]
    constructor
    · rintro (h | h)
      · omega
      · exact Nat.le_of_dvd (Nat.succ_pos m) h
    · intro h
      rcases lt_or_eq_of_le h with hlt | heq
      · exact Or.inl (by omega)
      · exact Or.inr (heq ▸ dvd_refl (m + 1))

private lemma factorization_listLcm_eq {p m n : ℕ} (hp : p.Prime) (hmn : m ≤ n) :
    (listLcm m).factorization p = ((Finset.Icc 1 n).filter (fun k => p ^ k ≤ m)).card := by
  set v := (listLcm m).factorization p
  have hv_le : v ≤ n := by
    by_cases hv0 : v = 0
    · omega
    · have hdvd : p ^ v ∣ listLcm m := Nat.ordProj_dvd (listLcm m) p
      have hle : p ^ v ≤ m := (prime_pow_dvd_listLcm_iff hp (by omega)).mp hdvd
      have h2v : v < 2 ^ v := Nat.lt_two_pow_self
      have h2p : 2 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp.two_le v
      omega
  have hset : (Finset.Icc 1 n).filter (fun k => p ^ k ≤ m) = Finset.Icc 1 v := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, _⟩, hpk⟩
      have hdvd : p ^ k ∣ listLcm m := (prime_pow_dvd_listLcm_iff hp hk1).mpr hpk
      exact ⟨hk1, (hp.pow_dvd_iff_le_factorization (listLcm_ne_zero m)).mp hdvd⟩
    · rintro ⟨hk1, hkv⟩
      have hdvd : p ^ k ∣ listLcm m :=
        (hp.pow_dvd_iff_le_factorization (listLcm_ne_zero m)).mpr hkv
      exact ⟨⟨hk1, le_trans hkv hv_le⟩, (prime_pow_dvd_listLcm_iff hp hk1).mp hdvd⟩
  rw [hset, Nat.card_Icc]
  omega

private lemma factorization_factorial_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n !).factorization p = ∑ k ∈ Finset.Icc 1 n, n / p ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, ih]
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    have hlast : (n + 1) / p ^ (n + 1) = 0 := by
      apply Nat.div_eq_of_lt
      have h1 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (n + 1) ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp.two_le (n + 1)
      omega
    rw [hsplit, Finset.sum_insert hnotmem, hlast, zero_add]
    have hstep : ∀ k ∈ Finset.Icc 1 n,
        (n + 1) / p ^ k = n / p ^ k + if p ^ k ∣ n + 1 then 1 else 0 := by
      intro k _
      exact Nat.succ_div
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, add_comm]
    congr 1
    have hcard : (∑ k ∈ Finset.Icc 1 n, if p ^ k ∣ n + 1 then 1 else 0) =
        ((Finset.Icc 1 n).filter (fun k => p ^ k ∣ n + 1)).card := by
      rw [Finset.card_filter]
    rw [hcard]
    set v := (n + 1).factorization p
    have hv_le : v ≤ n := by
      have hdvd : p ^ v ∣ n + 1 := Nat.ordProj_dvd (n + 1) p
      have hle : p ^ v ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
      have h1 : v < 2 ^ v := Nat.lt_two_pow_self
      have h2 : 2 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp.two_le v
      omega
    have hset : (Finset.Icc 1 n).filter (fun k => p ^ k ∣ n + 1) = Finset.Icc 1 v := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk1, _⟩, hdvd⟩
        exact ⟨hk1, (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mp hdvd⟩
      · rintro ⟨hk1, hkv⟩
        exact ⟨⟨hk1, le_trans hkv hv_le⟩,
          (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mpr hkv⟩
    rw [hset, Nat.card_Icc]
    omega

theorem putnam_2003_b3 (n : ℕ) :
    n ! = ∏ i ∈ Finset.Icc 1 n, ((List.range ⌊n / i⌋₊).map succ).foldl Nat.lcm 1 := by
  have hfloor : ∀ i : ℕ, ⌊n / i⌋₊ = n / i := fun _ => rfl
  have hrhs_eq :
      (∏ i ∈ Finset.Icc 1 n, ((List.range ⌊n / i⌋₊).map succ).foldl Nat.lcm 1) =
      ∏ i ∈ Finset.Icc 1 n, listLcm (n / i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hfloor i]
    rfl
  rw [hrhs_eq]
  have hlhs_ne : n ! ≠ 0 := Nat.factorial_ne_zero n
  have hrhs_ne : (∏ i ∈ Finset.Icc 1 n, listLcm (n / i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => listLcm_ne_zero (n / i)
  apply Nat.eq_of_factorization_eq hlhs_ne hrhs_ne
  intro p
  by_cases hp : p.Prime
  · rw [factorization_factorial_eq hp n,
      Nat.factorization_prod (fun i _ => listLcm_ne_zero (n / i)), Finsupp.finset_sum_apply]
    have hterm : ∀ i ∈ Finset.Icc 1 n,
        (listLcm (n / i)).factorization p =
        ∑ k ∈ Finset.Icc 1 n, if p ^ k ≤ n / i then 1 else 0 := by
      intro i _
      rw [factorization_listLcm_eq hp (Nat.div_le_self n i), Finset.card_filter]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner : (∑ i ∈ Finset.Icc 1 n, if p ^ k ≤ n / i then 1 else 0) =
        ((Finset.Icc 1 n).filter (fun i => p ^ k ≤ n / i)).card := by
      rw [Finset.card_filter]
    rw [hinner]
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    have hset : (Finset.Icc 1 n).filter (fun i => p ^ k ≤ n / i) = Finset.Icc 1 (n / p ^ k) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hi1, _⟩, hdiv⟩
        have hmul : p ^ k * i ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hdiv
        have hmul' : i * p ^ k ≤ n := by rwa [mul_comm] at hmul
        exact ⟨hi1, (Nat.le_div_iff_mul_le hpk_pos).mpr hmul'⟩
      · rintro ⟨hi1, hidiv⟩
        have hmul : i * p ^ k ≤ n := (Nat.le_div_iff_mul_le hpk_pos).mp hidiv
        have hmul' : p ^ k * i ≤ n := by rwa [mul_comm] at hmul
        exact ⟨⟨hi1, le_trans hidiv (Nat.div_le_self n (p ^ k))⟩,
          (Nat.le_div_iff_mul_le (by omega)).mpr hmul'⟩
    rw [hset, Nat.card_Icc]
    exact (Nat.add_sub_cancel (n / p ^ k) 1).symm
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
      Nat.factorization_eq_zero_of_not_prime _ hp]
