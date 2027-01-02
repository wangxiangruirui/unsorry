import Mathlib

def Bonza (f : ℕ+ → ℕ+) : Prop := ∀ a b : ℕ+, (f a : ℤ) ∣ (b ^ (a : ℕ) : ℤ) - (f b ^ (f a : ℕ) : ℤ)

def Imo2025p3.answer : ℝ := 4
export Imo2025p3 (answer)

private lemma bonza_dvd_self_pow {f : ℕ+ → ℕ+} (hf : Bonza f) (a : ℕ+) :
    (f a : ℕ) ∣ (a : ℕ) ^ (a : ℕ) := by
  have h := hf a a
  have hdvd_self : (f a : ℤ) ∣ ((f a : ℕ) : ℤ) ^ (f a : ℕ) :=
    dvd_pow_self _ (Nat.ne_of_gt (f a).pos)
  have h1 : (f a : ℤ) ∣ ((a : ℕ) : ℤ) ^ (a : ℕ) := (dvd_sub_left hdvd_self).mp h
  rw [← Nat.cast_pow] at h1
  exact Int.ofNat_dvd.mp h1

private lemma bonza_prime_dvd_at_prime {f : ℕ+ → ℕ+} (hf : Bonza f) {p : ℕ} (hp : p.Prime)
    {a : ℕ+} (hpa : p ∣ (f a : ℕ)) : p ∣ (f ⟨p, hp.pos⟩ : ℕ) := by
  let p' : ℕ+ := ⟨p, hp.pos⟩
  have h := dvd_trans (Int.ofNat_dvd.mpr hpa) (hf a p')
  have hp1 : (p : ℤ) ∣ ((p' : ℕ) : ℤ) ^ (a : ℕ) :=
    dvd_pow_self _ (Nat.ne_of_gt a.pos)
  have h2 : (p : ℤ) ∣ ((f p' : ℕ) : ℤ) ^ (f a : ℕ) := (dvd_sub_right hp1).mp h
  rw [← Nat.cast_pow] at h2
  exact hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp h2)

private lemma zmod_pow_prime_pow {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    ∀ r : ℕ, x ^ (p ^ r) = x
  | 0 => by simp
  | r + 1 => by
    rw [pow_succ, pow_mul, zmod_pow_prime_pow x r, ZMod.pow_card]

private lemma bonza_mod_prime {f : ℕ+ → ℕ+} (hf : Bonza f) {p : ℕ} (hp : p.Prime)
    (hfp : p ∣ (f ⟨p, hp.pos⟩ : ℕ)) (b : ℕ+) : (p : ℤ) ∣ (b : ℤ) - (f b : ℤ) := by
  let p' : ℕ+ := ⟨p, hp.pos⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hdvd : (f p' : ℕ) ∣ p ^ p := bonza_dvd_self_pow hf p'
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have h := dvd_trans (Int.ofNat_dvd.mpr hfp) (hf p' b)
  have h0 : ((((b : ℕ) : ℤ) ^ (p' : ℕ) - ((f b : ℕ) : ℤ) ^ (f p' : ℕ) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] at h0
  change ((b : ℕ) : ZMod p) ^ p - ((f b : ℕ) : ZMod p) ^ (f p' : ℕ) = 0 at h0
  rw [hr, ZMod.pow_card, zmod_pow_prime_pow] at h0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using h0)

private lemma bonza_eq_id_of_odd_prime_dvd {f : ℕ+ → ℕ+} (hf : Bonza f) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {a : ℕ+} (hpa : p ∣ (f a : ℕ)) : ∀ b : ℕ+, f b = b := by
  have hfp : p ∣ (f ⟨p, hp.pos⟩ : ℕ) := bonza_prime_dvd_at_prime hf hp hpa
  have hmodp : ∀ b : ℕ+, (p : ℤ) ∣ (b : ℤ) - (f b : ℤ) := bonza_mod_prime hf hp hfp
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  intro b
  by_contra hne
  set M : ℕ := ((b : ℤ) - (f b : ℤ)).natAbs with hM_def
  have hM_pos : 0 < M := by
    rw [hM_def]
    refine Int.natAbs_pos.mpr ?_
    intro hsub
    apply hne
    apply PNat.eq
    have : ((b : ℕ) : ℤ) = ((f b : ℕ) : ℤ) := sub_eq_zero.mp hsub
    exact (Int.ofNat.inj this).symm
  set N : ℕ := p * M - 1
  have hN_add : N + 1 = p * M := Nat.sub_add_cancel (by nlinarith)
  have hN_ne : N ≠ 0 := by
    have : 3 ≤ p * M := by nlinarith
    omega
  have hex : ∃ q ∈ N.primeFactorsList, (q : ZMod p) ≠ 1 := by
    by_contra hall
    push Not at hall
    have hprod : (N : ZMod p) = 1 := by
      rw [← Nat.prod_primeFactorsList hN_ne, Nat.cast_list_prod]
      exact List.prod_eq_one (by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        exact hall q hq)
    have hadd0 : ((N + 1 : ℕ) : ZMod p) = 0 := by
      rw [hN_add, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [Nat.cast_add, Nat.cast_one, hprod] at hadd0
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
      exact hadd0
    have hp_dvd_2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd_2
    omega
  obtain ⟨q, hq_mem, hq_ne1⟩ := hex
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList hq_mem
  have hqN : q ∣ N := Nat.dvd_of_mem_primeFactorsList hq_mem
  let q' : ℕ+ := ⟨q, hq.pos⟩
  have hfq_ne1 : (f q' : ℕ) ≠ 1 := by
    intro h1
    have hmod : (p : ℤ) ∣ (q' : ℤ) - (f q' : ℤ) := hmodp q'
    have hz : (((q' : ℤ) - (f q' : ℤ) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hmod
    simp only [Int.cast_sub, Int.cast_natCast] at hz
    have hqeq : (q : ZMod p) = ((f q' : ℕ) : ZMod p) := sub_eq_zero.mp hz
    rw [h1, Nat.cast_one] at hqeq
    exact hq_ne1 hqeq
  have hfq_dvd : q ∣ (f q' : ℕ) := by
    obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hq).mp (bonza_dvd_self_pow hf q')
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hr
      exact hfq_ne1 hr
    rw [hr]
    exact dvd_pow_self q hr0
  have hq_mod : (q : ℤ) ∣ (b : ℤ) - (f b : ℤ) := bonza_mod_prime hf hq hfq_dvd b
  have hqM : q ∣ M := by
    rw [hM_def]
    exact Int.natCast_dvd.mp hq_mod
  have hqN1 : q ∣ N + 1 := by
    rw [hN_add]
    exact dvd_mul_of_dvd_right hqM p
  have hq1 : q ∣ 1 := (Nat.dvd_add_right hqN).mp hqN1
  exact hq.not_dvd_one hq1

private lemma list_prod_eq_pow_of_all_eq {a : ℕ} :
    ∀ l : List ℕ, (∀ x ∈ l, x = a) → l.prod = a ^ l.length
  | [], _ => by simp
  | x :: xs, h => by
    have hx : x = a := h x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y = a := fun y hy => h y (List.mem_cons_of_mem x hy)
    simp [hx, list_prod_eq_pow_of_all_eq xs hxs, pow_succ']

private lemma eightyone_pow_mod (j : ℕ) : ∃ s : ℕ, 81 ^ j = 1 + 16 * s := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨5 + 81 * s, ?_⟩
    rw [pow_succ', hs]
    ring

private lemma three_pow_two_pow_mul_odd (e m : ℕ) (he : 1 ≤ e) (hm : Odd m) :
    ∃ t : ℕ, Odd t ∧ 3 ^ (2 ^ e * m) = 1 + 2 ^ (e + 2) * t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  clear he
  induction k with
  | zero =>
    obtain ⟨j, rfl⟩ := hm
    obtain ⟨s, hs⟩ := eightyone_pow_mod j
    refine ⟨1 + 18 * s, ⟨9 * s, by ring⟩, ?_⟩
    have h1 : 3 ^ (2 ^ 1 * (2 * j + 1)) = 9 * 81 ^ j := by
      calc 3 ^ (2 ^ 1 * (2 * j + 1))
          = 3 ^ (2 + 4 * j) := by congr 1; ring
        _ = 3 ^ 2 * (3 ^ 4) ^ j := by rw [pow_add, pow_mul]
        _ = 9 * 81 ^ j := by norm_num
    rw [h1, hs]
    ring
  | succ k ih =>
    obtain ⟨t, ht, h3⟩ := ih
    obtain ⟨u, rfl⟩ := ht
    refine ⟨(2 * u + 1) + 2 ^ (k + 2) * (2 * u + 1) ^ 2,
      ⟨u + 2 ^ (k + 1) * (2 * u + 1) ^ 2, by ring⟩, ?_⟩
    have hsq : 3 ^ (2 ^ (k + 1 + 1) * m) = (3 ^ (2 ^ (k + 1) * m)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hsq, h3]
    ring

private lemma bonza_le_four_mul {f : ℕ+ → ℕ+} (hf : Bonza f) (n : ℕ+) :
    (f n : ℕ) ≤ 4 * (n : ℕ) := by
  by_cases hodd : ∃ (p : ℕ) (a : ℕ+), p.Prime ∧ p ≠ 2 ∧ p ∣ (f a : ℕ)
  · obtain ⟨p, a, hp, hp2, hpa⟩ := hodd
    have hfn : f n = n := bonza_eq_id_of_odd_prime_dvd hf hp hp2 hpa n
    rw [hfn]
    omega
  · push Not at hodd
    have hall_pow2 : ∀ a : ℕ+, ∃ k : ℕ, (f a : ℕ) = 2 ^ k := by
      intro a
      refine ⟨(f a : ℕ).primeFactorsList.length, ?_⟩
      conv_lhs => rw [← Nat.prod_primeFactorsList (Nat.ne_of_gt (f a).pos)]
      refine list_prod_eq_pow_of_all_eq _ ?_
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
      have hpa : p ∣ (f a : ℕ) := Nat.dvd_of_mem_primeFactorsList hp_mem
      by_contra hp2
      exact hodd p a hp hp2 hpa
    obtain ⟨k, hk⟩ := hall_pow2 n
    by_cases hk0 : k = 0
    · rw [hk, hk0, pow_zero]
      have := n.pos
      omega
    · have h2fn : 2 ∣ (f n : ℕ) := by
        rw [hk]
        exact dvd_pow_self 2 hk0
      have h2n : 2 ∣ (n : ℕ) :=
        Nat.prime_two.dvd_of_dvd_pow (dvd_trans h2fn (bonza_dvd_self_pow hf n))
      obtain ⟨e, m, hm_odd, hn_eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt n.pos)
      have he1 : 1 ≤ e := by
        by_contra he0
        have hez : e = 0 := by omega
        rw [hez, pow_zero, one_mul] at hn_eq
        rw [hn_eq] at h2n
        obtain ⟨u, rfl⟩ := hm_odd
        omega
      let three : ℕ+ := ⟨3, by decide⟩
      have hf3 : (f three : ℕ) = 1 := by
        obtain ⟨r, hr⟩ := hall_pow2 three
        have hd3 : (f three : ℕ) ∣ 3 ^ 3 := bonza_dvd_self_pow hf three
        rw [hr] at hd3 ⊢
        by_cases hr0 : r = 0
        · rw [hr0, pow_zero]
        · exfalso
          have h2dvd : 2 ∣ 3 ^ 3 := dvd_trans (dvd_pow_self 2 hr0) hd3
          omega
      have hbonza3 := hf n three
      simp only [hf3, Nat.cast_one, one_pow] at hbonza3
      rw [hk] at hbonza3
      have h3ge1 : 1 ≤ 3 ^ (n : ℕ) := Nat.one_le_pow _ _ (by decide)
      have h2k_dvd : 2 ^ k ∣ 3 ^ (n : ℕ) - 1 := by
        have hcast : ((3 ^ (n : ℕ) - 1 : ℕ) : ℤ) = (3 : ℤ) ^ (n : ℕ) - 1 := by
          rw [Nat.cast_sub h3ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        have hd : ((2 ^ k : ℕ) : ℤ) ∣ ((3 ^ (n : ℕ) - 1 : ℕ) : ℤ) := by
          rw [hcast, Nat.cast_pow, Nat.cast_ofNat]
          simpa using hbonza3
        exact Int.ofNat_dvd.mp hd
      obtain ⟨t, ht_odd, h3eq⟩ := three_pow_two_pow_mul_odd e m he1 hm_odd
      rw [← hn_eq] at h3eq
      have hsub : 3 ^ (n : ℕ) - 1 = 2 ^ (e + 2) * t := by omega
      rw [hsub] at h2k_dvd
      have hkle : k ≤ e + 2 := by
        by_contra hgt
        have hle : e + 3 ≤ k := by omega
        have hdvd1 : 2 ^ (e + 3) ∣ 2 ^ (e + 2) * t :=
          dvd_trans (Nat.pow_dvd_pow 2 hle) h2k_dvd
        have hpow_eq : 2 ^ (e + 3) = 2 ^ (e + 2) * 2 := by rw [pow_succ]
        rw [hpow_eq] at hdvd1
        have h2t : 2 ∣ t := (Nat.mul_dvd_mul_iff_left (by positivity)).mp hdvd1
        obtain ⟨u, rfl⟩ := ht_odd
        omega
      have hm1 : 1 ≤ m := by
        obtain ⟨u, rfl⟩ := hm_odd
        omega
      calc (f n : ℕ) = 2 ^ k := hk
        _ ≤ 2 ^ (e + 2) := Nat.pow_le_pow_right (by decide) hkle
        _ = 4 * 2 ^ e := by ring
        _ ≤ 4 * (2 ^ e * m) := by nlinarith [Nat.one_le_pow e 2 (by decide)]
        _ = 4 * (n : ℕ) := by rw [hn_eq]

private def bonzaExtremal (n : ℕ+) : ℕ+ :=
  if (n : ℕ) % 2 = 1 then 1 else if (n : ℕ) = 4 then 16 else 2

private lemma bonzaExtremal_even_of_even (b : ℕ+) (hb : (b : ℕ) % 2 ≠ 1) :
    (2 : ℤ) ∣ (bonzaExtremal b : ℤ) := by
  unfold bonzaExtremal
  rw [if_neg hb]
  split_ifs <;> decide

private lemma bonzaExtremal_bonza : Bonza bonzaExtremal := by
  intro a b
  by_cases ha_odd : (a : ℕ) % 2 = 1
  · have hfa : (bonzaExtremal a : ℕ) = 1 := by simp [bonzaExtremal, ha_odd]
    rw [hfa, Nat.cast_one]
    exact one_dvd _
  · by_cases ha4 : (a : ℕ) = 4
    · have hfa : (bonzaExtremal a : ℕ) = 16 := by simp [bonzaExtremal, ha4]
      rw [hfa, ha4]
      by_cases hb_odd : (b : ℕ) % 2 = 1
      · have hfb : (bonzaExtremal b : ℕ) = 1 := by simp [bonzaExtremal, hb_odd]
        rw [hfb]
        simp only [Nat.cast_ofNat, Nat.cast_one, one_pow]
        have hb_eq : (b : ℕ) = 2 * ((b : ℕ) / 2) + 1 := by omega
        set k : ℤ := (((b : ℕ) / 2 : ℕ) : ℤ)
        have hbz : ((b : ℕ) : ℤ) = 2 * k + 1 := by
          have : ((b : ℕ) : ℤ) = ((2 * ((b : ℕ) / 2) + 1 : ℕ) : ℤ) := congrArg Nat.cast hb_eq
          push_cast at this
          exact this
        rw [hbz]
        rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm]
          refine ⟨m * (2 * m + 1) * (8 * m ^ 2 + 4 * m + 1), ?_⟩
          ring
        · rw [hm]
          refine ⟨(2 * m + 1) * (m + 1) * (8 * m ^ 2 + 12 * m + 5), ?_⟩
          ring
      · have h2b : (2 : ℤ) ∣ ((b : ℕ) : ℤ) := by
          have : (b : ℕ) = 2 * ((b : ℕ) / 2) := by omega
          refine ⟨((b : ℕ) / 2 : ℕ), ?_⟩
          exact_mod_cast this
        have h2fb : (2 : ℤ) ∣ (bonzaExtremal b : ℤ) := bonzaExtremal_even_of_even b hb_odd
        have h16b : (16 : ℤ) ∣ ((b : ℕ) : ℤ) ^ 4 := by
          obtain ⟨k, hk⟩ := h2b
          rw [hk]
          exact ⟨k ^ 4, by ring⟩
        have h16fb : (16 : ℤ) ∣ (bonzaExtremal b : ℤ) ^ 16 := by
          obtain ⟨k, hk⟩ := h2fb
          rw [hk]
          exact ⟨2 ^ 12 * k ^ 16, by ring⟩
        exact dvd_sub h16b h16fb
    · have hfa : (bonzaExtremal a : ℕ) = 2 := by simp [bonzaExtremal, ha_odd, ha4]
      rw [hfa]
      by_cases hb_odd : (b : ℕ) % 2 = 1
      · have hfb : (bonzaExtremal b : ℕ) = 1 := by simp [bonzaExtremal, hb_odd]
        rw [hfb]
        simp only [Nat.cast_ofNat, Nat.cast_one, one_pow]
        have hodd_b : Odd ((b : ℕ) : ℤ) := by
          refine ⟨((b : ℕ) / 2 : ℕ), ?_⟩
          have : (b : ℕ) = 2 * ((b : ℕ) / 2) + 1 := by omega
          exact_mod_cast this
        obtain ⟨m, hm⟩ := hodd_b.pow (n := (a : ℕ))
        refine ⟨m, ?_⟩
        linarith
      · have h2b : (2 : ℤ) ∣ ((b : ℕ) : ℤ) := by
          have : (b : ℕ) = 2 * ((b : ℕ) / 2) := by omega
          refine ⟨((b : ℕ) / 2 : ℕ), ?_⟩
          exact_mod_cast this
        have h2pow : (2 : ℤ) ∣ ((b : ℕ) : ℤ) ^ (a : ℕ) :=
          dvd_trans h2b (dvd_pow_self _ (Nat.ne_of_gt a.pos))
        have h2fb : (2 : ℤ) ∣ (bonzaExtremal b : ℤ) ^ 2 :=
          dvd_trans (bonzaExtremal_even_of_even b hb_odd) (dvd_pow_self _ (by decide))
        exact dvd_sub h2pow h2fb

theorem imo2025p3 : IsLeast {c : ℝ | ∀ f : ℕ+ → ℕ+, Bonza f → ∀ n, f n ≤ c * n}
    answer := by
  refine ⟨?_, ?_⟩
  · intro f hf n
    have h : (f n : ℕ) ≤ 4 * (n : ℕ) := bonza_le_four_mul hf n
    have hr : ((f n : ℕ) : ℝ) ≤ (4 : ℝ) * ((n : ℕ) : ℝ) := by exact_mod_cast h
    simpa [Imo2025p3.answer] using hr
  · intro c hc
    have h4 := hc bonzaExtremal bonzaExtremal_bonza ⟨4, by decide⟩
    have hval : (bonzaExtremal ⟨4, by decide⟩ : ℕ) = 16 := by decide
    simp only [hval, PNat.mk_coe, Nat.cast_ofNat] at h4
    change (4 : ℝ) ≤ c
    linarith
