import Mathlib

open scoped Finset

def Imo2025p4.answer : Set ℕ :=
  {n | ∃ k b, Nat.Coprime b 10 ∧ n = 6 * 12 ^ k * b}

export Imo2025p4 (answer)

namespace Imo2025p4

private lemma sort_reverse_pairwise_gt (s : Finset ℕ) :
    ((s.sort (· ≤ ·)).reverse).Pairwise (· > ·) := by
  rw [List.pairwise_reverse]
  have h1 : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  have h2 : (s.sort (· ≤ ·)).Pairwise (· ≠ ·) := s.sort_nodup (· ≤ ·)
  exact (h1.and h2).imp (fun ⟨hle, hne⟩ => lt_of_le_of_ne hle hne)

private lemma div_lt_of_lt {n a b : ℕ} (ha : a ∣ n) (hb : b ∣ n)
    (hn : 0 < n) (hab : b < a) : n / a < n / b := by
  have h1 := Nat.div_mul_cancel ha
  have h2 := Nat.div_mul_cancel hb
  have hda : 0 < n / a := by
    rcases Nat.eq_zero_or_pos (n / a) with h | h
    · rw [h, zero_mul] at h1; omega
    · exact h
  by_contra hle
  have hge : n / b ≤ n / a := Nat.le_of_not_lt hle
  have : n < n := calc
    n = n / b * b := h2.symm
    _ ≤ n / a * b := Nat.mul_le_mul_right b hge
    _ < n / a * a := Nat.mul_lt_mul_of_pos_left hab hda
    _ = n := h1
  omega

private lemma le_of_mul_eq_mul_of_le {a b c d : ℕ} (heq : a * b = c * d)
    (hb : 0 < b) (hbd : b ≤ d) : c ≤ a := by
  by_contra hlt
  have hca : a < c := Nat.lt_of_not_ge hlt
  have : a * b < c * d := calc
    a * b < c * b := Nat.mul_lt_mul_of_pos_right hca hb
    _ ≤ c * d := Nat.mul_le_mul_left c hbd
  omega

private lemma lt_of_mul_eq_mul_of_lt {a b c d : ℕ} (heq : a * b = c * d)
    (hb : 0 < b) (hca : c < a) : b < d := by
  by_contra hle
  have hdb : d ≤ b := Nat.le_of_not_lt hle
  have : c * d < a * b := calc
    c * d ≤ c * b := Nat.mul_le_mul_left c hdb
    _ < a * b := Nat.mul_lt_mul_of_pos_right hca hb
  omega

private lemma top3_eq_of_spec {n x y z : ℕ}
    (hzy : z < y) (hyx : y < x)
    (hx : x ∈ Nat.properDivisors n) (hy : y ∈ Nat.properDivisors n)
    (hz : z ∈ Nat.properDivisors n)
    (hmax : ∀ u ∈ Nat.properDivisors n, u ≤ z ∨ u = y ∨ u = x) :
    3 ≤ #(Nat.properDivisors n) ∧
    (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3) = [x, y, z] := by
  have hsub : ({x, y, z} : Finset ℕ) ⊆ Nat.properDivisors n := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hcard3 : 3 ≤ #(Nat.properDivisors n) := by
    have h3 : #({x, y, z} : Finset ℕ) = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp; omega
      · simp; omega
    calc 3 = #({x, y, z} : Finset ℕ) := h3.symm
      _ ≤ #(Nat.properDivisors n) := Finset.card_le_card hsub
  refine ⟨hcard3, ?_⟩
  set R := ((Nat.properDivisors n).sort (· ≤ ·)).reverse
  have hRlen : 3 ≤ R.length := by
    simp only [R, List.length_reverse, Finset.length_sort]
    exact hcard3
  have hRmem : ∀ u, u ∈ R ↔ u ∈ Nat.properDivisors n := by
    intro u
    simp only [R, List.mem_reverse, Finset.mem_sort]
  have hRgt : R.Pairwise (· > ·) := sort_reverse_pairwise_gt (Nat.properDivisors n)
  match R with
  | [] => simp at hRlen
  | [_] => simp at hRlen
  | [_, _] => simp at hRlen
  | a :: b :: c :: rest =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hRgt
    rcases hRgt with ⟨⟨hab, hac, harest⟩, ⟨hbc, hbrest⟩, hcrest, _⟩
    have ha_mem : a ∈ Nat.properDivisors n := (hRmem a).mp (by simp)
    have hb_mem : b ∈ Nat.properDivisors n := (hRmem b).mp (by simp)
    have hc_mem : c ∈ Nat.properDivisors n := (hRmem c).mp (by simp)
    have hx_in : x ∈ a :: b :: c :: rest := (hRmem x).mpr hx
    have hy_in : y ∈ a :: b :: c :: rest := (hRmem y).mpr hy
    have hz_in : z ∈ a :: b :: c :: rest := (hRmem z).mpr hz
    have hax : a = x := by
      have hxa : x ≤ a := by
        simp only [List.mem_cons] at hx_in
        rcases hx_in with rfl | rfl | rfl | h
        · exact le_rfl
        · exact le_of_lt hab
        · exact le_of_lt hac
        · exact le_of_lt (harest x h)
      rcases hmax a ha_mem with h | h | h <;> omega
    subst hax
    have hby : b = y := by
      have hyb : y ≤ b := by
        simp only [List.mem_cons] at hy_in
        rcases hy_in with h | rfl | rfl | h
        · omega
        · exact le_rfl
        · exact le_of_lt hbc
        · exact le_of_lt (hbrest y h)
      rcases hmax b hb_mem with h | h | h <;> omega
    subst hby
    have hcz : c = z := by
      have hzc : z ≤ c := by
        simp only [List.mem_cons] at hz_in
        rcases hz_in with h | h | rfl | h
        · omega
        · omega
        · exact le_rfl
        · exact le_of_lt (hcrest z h)
      rcases hmax c hc_mem with h | h | h <;> omega
    subst hcz
    rfl

private lemma exists_top3 {n : ℕ} (hn : 0 < n) (h3 : 3 ≤ #(Nat.properDivisors n)) :
    ∃ x y z d₁ d₂ d₃ : ℕ,
      (((Nat.properDivisors n).sort (· ≤ ·)).reverse.take 3).sum = x + y + z ∧
      1 < d₁ ∧ d₁ < d₂ ∧ d₂ < d₃ ∧
      d₁ * x = n ∧ d₂ * y = n ∧ d₃ * z = n ∧
      (∀ d, d ∣ n → 1 < d → d₁ ≤ d) ∧
      (∀ d, d ∣ n → d₁ < d → d₂ ≤ d) ∧
      (∀ d, d ∣ n → d₂ < d → d₃ ≤ d) := by
  set R := ((Nat.properDivisors n).sort (· ≤ ·)).reverse
  have hRlen : 3 ≤ R.length := by
    simp only [R, List.length_reverse, Finset.length_sort]
    exact h3
  have hRmem : ∀ u, u ∈ R ↔ u ∈ Nat.properDivisors n := by
    intro u
    simp only [R, List.mem_reverse, Finset.mem_sort]
  have hRgt : R.Pairwise (· > ·) := sort_reverse_pairwise_gt (Nat.properDivisors n)
  match R with
  | [] => simp at hRlen
  | [_] => simp at hRlen
  | [_, _] => simp at hRlen
  | x :: y :: z :: rest =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hRgt
    rcases hRgt with ⟨⟨hxy, hxz, hxrest⟩, ⟨hyz, hyrest⟩, hzrest, _⟩
    have hx_mem : x ∈ Nat.properDivisors n := (hRmem x).mp (by simp)
    have hy_mem : y ∈ Nat.properDivisors n := (hRmem y).mp (by simp)
    have hz_mem : z ∈ Nat.properDivisors n := (hRmem z).mp (by simp)
    rw [Nat.mem_properDivisors] at hx_mem hy_mem hz_mem
    have h1 := Nat.div_mul_cancel hx_mem.1
    have h2 := Nat.div_mul_cancel hy_mem.1
    have h3' := Nat.div_mul_cancel hz_mem.1
    have hdx_gt1 : 1 < n / x := by
      by_contra hle
      have hle1 : n / x ≤ 1 := by omega
      have : n ≤ x := calc
        n = n / x * x := h1.symm
        _ ≤ 1 * x := Nat.mul_le_mul_right x hle1
        _ = x := one_mul x
      omega
    have hxy_div : n / x < n / y := div_lt_of_lt hx_mem.1 hy_mem.1 hn hxy
    have hyz_div : n / y < n / z := div_lt_of_lt hy_mem.1 hz_mem.1 hn hyz
    refine ⟨x, y, z, n / x, n / y, n / z, ?_, hdx_gt1, hxy_div, hyz_div, h1, h2, h3', ?_, ?_, ?_⟩
    · simp [add_assoc]
    · intro d hd hd1
      have hu_mul : d * (n / d) = n := Nat.mul_div_cancel' hd
      have hu_pos : 0 < n / d := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hu_mul; omega)
      have hu_lt : n / d < n := calc
        n / d = 1 * (n / d) := (one_mul _).symm
        _ < d * (n / d) := Nat.mul_lt_mul_of_pos_right hd1 hu_pos
        _ = n := hu_mul
      have hu_dvd : n / d ∣ n := ⟨d, (Nat.div_mul_cancel hd).symm⟩
      have hu_in : n / d ∈ x :: y :: z :: rest :=
        (hRmem (n / d)).mpr (Nat.mem_properDivisors.mpr ⟨hu_dvd, hu_lt⟩)
      have hux : n / d ≤ x := by
        simp only [List.mem_cons] at hu_in
        rcases hu_in with h | h | h | h
        · omega
        · omega
        · omega
        · exact le_of_lt (hxrest _ h)
      exact le_of_mul_eq_mul_of_le (hu_mul.trans h1.symm) hu_pos hux
    · intro d hd hd1
      have hd_gt1 : 1 < d := lt_trans hdx_gt1 hd1
      have hu_mul : d * (n / d) = n := Nat.mul_div_cancel' hd
      have hu_pos : 0 < n / d := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hu_mul; omega)
      have hu_lt : n / d < n := calc
        n / d = 1 * (n / d) := (one_mul _).symm
        _ < d * (n / d) := Nat.mul_lt_mul_of_pos_right hd_gt1 hu_pos
        _ = n := hu_mul
      have hu_dvd : n / d ∣ n := ⟨d, (Nat.div_mul_cancel hd).symm⟩
      have hu_in : n / d ∈ x :: y :: z :: rest :=
        (hRmem (n / d)).mpr (Nat.mem_properDivisors.mpr ⟨hu_dvd, hu_lt⟩)
      have hu_lt_x : n / d < x := lt_of_mul_eq_mul_of_lt (hu_mul.trans h1.symm) hu_pos hd1
      have huy : n / d ≤ y := by
        simp only [List.mem_cons] at hu_in
        rcases hu_in with h | h | h | h
        · omega
        · omega
        · omega
        · exact le_of_lt (hyrest _ h)
      exact le_of_mul_eq_mul_of_le (hu_mul.trans h2.symm) hu_pos huy
    · intro d hd hd2
      have hd_gt1 : 1 < d := lt_trans hdx_gt1 (lt_trans hxy_div hd2)
      have hu_mul : d * (n / d) = n := Nat.mul_div_cancel' hd
      have hu_pos : 0 < n / d := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hu_mul; omega)
      have hu_lt : n / d < n := calc
        n / d = 1 * (n / d) := (one_mul _).symm
        _ < d * (n / d) := Nat.mul_lt_mul_of_pos_right hd_gt1 hu_pos
        _ = n := hu_mul
      have hu_dvd : n / d ∣ n := ⟨d, (Nat.div_mul_cancel hd).symm⟩
      have hu_in : n / d ∈ x :: y :: z :: rest :=
        (hRmem (n / d)).mpr (Nat.mem_properDivisors.mpr ⟨hu_dvd, hu_lt⟩)
      have hu_lt_y : n / d < y := lt_of_mul_eq_mul_of_lt (hu_mul.trans h2.symm) hu_pos hd2
      have huz : n / d ≤ z := by
        simp only [List.mem_cons] at hu_in
        rcases hu_in with h | h | h | h
        · omega
        · omega
        · omega
        · exact le_of_lt (hzrest _ h)
      exact le_of_mul_eq_mul_of_le (hu_mul.trans h3'.symm) hu_pos huz

private lemma odd_step {a : ℕ → ℕ}
    (ha : ∀ i, 0 < a i ∧ 3 ≤ #(Nat.properDivisors (a i)) ∧
      a (i + 1) = (((Nat.properDivisors (a i)).sort (· ≤ ·)).reverse.take 3).sum)
    {i : ℕ} (hodd : ¬ 2 ∣ a i) :
    ¬ 2 ∣ a (i + 1) ∧ a (i + 1) < a i := by
  rcases ha i with ⟨hpos, h3, hnext⟩
  rcases exists_top3 hpos h3 with
    ⟨x, y, z, d₁, d₂, d₃, hsum, hd₁, hd₁₂, hd₂₃, hx, hy, hz, _, _, _⟩
  rw [hnext, hsum]
  have hodd_d₁ : ¬ 2 ∣ d₁ := fun h => hodd (dvd_trans h ⟨x, hx.symm⟩)
  have hodd_d₂ : ¬ 2 ∣ d₂ := fun h => hodd (dvd_trans h ⟨y, hy.symm⟩)
  have hodd_d₃ : ¬ 2 ∣ d₃ := fun h => hodd (dvd_trans h ⟨z, hz.symm⟩)
  have hodd_x : ¬ 2 ∣ x := fun h => hodd (dvd_trans h ⟨d₁, by linarith⟩)
  have hodd_y : ¬ 2 ∣ y := fun h => hodd (dvd_trans h ⟨d₂, by linarith⟩)
  have hodd_z : ¬ 2 ∣ z := fun h => hodd (dvd_trans h ⟨d₃, by linarith⟩)
  constructor
  · omega
  · have h3d : 3 ≤ d₁ := by omega
    have h5d : 5 ≤ d₂ := by omega
    have h7d : 7 ≤ d₃ := by omega
    have h1 : 3 * x ≤ a i := by nlinarith
    have h2 : 5 * y ≤ a i := by nlinarith
    have h3' : 7 * z ≤ a i := by nlinarith
    omega

private lemma all_even {a : ℕ → ℕ}
    (ha : ∀ i, 0 < a i ∧ 3 ≤ #(Nat.properDivisors (a i)) ∧
      a (i + 1) = (((Nat.properDivisors (a i)).sort (· ≤ ·)).reverse.take 3).sum)
    (i : ℕ) : 2 ∣ a i := by
  by_contra hodd
  have hdesc : ∀ m, ¬ 2 ∣ a (i + m) ∧ a (i + m) + m ≤ a i := by
    intro m
    induction m with
    | zero => exact ⟨hodd, by simp⟩
    | succ m ih =>
      have hstep := odd_step ha ih.1
      rw [show i + (m + 1) = (i + m) + 1 by omega]
      exact ⟨hstep.1, by omega⟩
  have hcontra := (hdesc (a i + 1)).2
  omega

private lemma not_dvd3_step {a : ℕ → ℕ}
    (ha : ∀ i, 0 < a i ∧ 3 ≤ #(Nat.properDivisors (a i)) ∧
      a (i + 1) = (((Nat.properDivisors (a i)).sort (· ≤ ·)).reverse.take 3).sum)
    {i : ℕ} (hnd3 : ¬ 3 ∣ a i) :
    ¬ 3 ∣ a (i + 1) ∧ a (i + 1) < a i := by
  have heven : 2 ∣ a i := all_even ha i
  have heven_next : 2 ∣ a (i + 1) := all_even ha (i + 1)
  rcases ha i with ⟨hpos, h3, hnext⟩
  rcases exists_top3 hpos h3 with
    ⟨x, y, z, d₁, d₂, d₃, hsum, hd₁, hd₁₂, hd₂₃, hx, hy, hz, hmin₁, hmin₂, hmin₃⟩
  rw [hnext, hsum] at heven_next ⊢
  have hd₁_eq : d₁ = 2 := by
    have hle := hmin₁ 2 heven (by omega)
    omega
  subst hd₁_eq
  have hnd3_d₂ : ¬ 3 ∣ d₂ := fun h => hnd3 (dvd_trans h ⟨y, hy.symm⟩)
  have hd₂_ge4 : 4 ≤ d₂ := by omega
  have hd₃_ge5 : 5 ≤ d₃ := by omega
  have hlt : x + y + z < a i := by
    have h2y : 4 * y ≤ a i := by nlinarith
    have h3z : 5 * z ≤ a i := by nlinarith
    omega
  refine ⟨?_, hlt⟩
  by_cases h4 : 4 ∣ a i
  · have hd₂_eq : d₂ = 4 := by
      have hle := hmin₂ 4 h4 (by omega)
      omega
    subst hd₂_eq
    have hnd3_z : ¬ 3 ∣ z := fun h => hnd3 (dvd_trans h ⟨d₃, by linarith⟩)
    omega
  · have hodd_x : ¬ 2 ∣ x := by omega
    have hodd_d₂ : ¬ 2 ∣ d₂ := by
      rintro ⟨k, rfl⟩
      have hk2 : 2 ≤ k := by omega
      have hk_dvd : k ∣ a i := dvd_trans ⟨2, by ring⟩ ⟨y, hy.symm⟩
      have hodd_k : ¬ 2 ∣ k := by
        rintro ⟨t, rfl⟩
        exact h4 ⟨t * y, by linarith⟩
      have hk3 : 3 ≤ k := by omega
      have hle := hmin₂ k hk_dvd (by omega)
      omega
    have heven_y : 2 ∣ y := by
      have hcop : Nat.Coprime 2 d₂ := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        exact hodd_d₂
      exact hcop.dvd_of_dvd_mul_left (hy.symm ▸ heven)
    have hodd_z : ¬ 2 ∣ z := by omega
    have heven_d₃ : 2 ∣ d₃ := by
      have hcop : Nat.Coprime 2 z := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        exact hodd_z
      exact hcop.dvd_of_dvd_mul_right (hz.symm ▸ heven)
    have hd₃_eq : d₃ = 2 * d₂ := by
      rcases heven_d₃ with ⟨k, rfl⟩
      have hk3 : 3 ≤ k := by omega
      have hk_dvd : k ∣ a i := dvd_trans ⟨2, by ring⟩ ⟨z, hz.symm⟩
      have hge : d₂ ≤ k := hmin₂ k hk_dvd (by omega)
      have hcop : Nat.Coprime 2 d₂ := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        exact hodd_d₂
      have h2d₂_dvd : 2 * d₂ ∣ a i := hcop.mul_dvd_of_dvd_of_dvd heven ⟨y, hy.symm⟩
      have hle : 2 * k ≤ 2 * d₂ := hmin₃ (2 * d₂) h2d₂_dvd (by omega)
      omega
    subst hd₃_eq
    have hx_eq : x = d₂ * z := by linarith
    have hy_eq : y = 2 * z := by nlinarith
    have hsum_eq : x + y + z = (d₂ + 3) * z := by
      rw [hx_eq, hy_eq]; ring
    rw [hsum_eq]
    have hnd3_z : ¬ 3 ∣ z := fun h => hnd3 (dvd_trans h ⟨2 * d₂, by linarith⟩)
    have hnd3_d23 : ¬ 3 ∣ d₂ + 3 := by omega
    intro h3mul
    rcases Nat.prime_three.dvd_mul.mp h3mul with h | h
    · exact hnd3_d23 h
    · exact hnd3_z h

private lemma all_dvd3 {a : ℕ → ℕ}
    (ha : ∀ i, 0 < a i ∧ 3 ≤ #(Nat.properDivisors (a i)) ∧
      a (i + 1) = (((Nat.properDivisors (a i)).sort (· ≤ ·)).reverse.take 3).sum)
    (i : ℕ) : 3 ∣ a i := by
  by_contra hnd3
  have hdesc : ∀ m, ¬ 3 ∣ a (i + m) ∧ a (i + m) + m ≤ a i := by
    intro m
    induction m with
    | zero => exact ⟨hnd3, by simp⟩
    | succ m ih =>
      have hstep := not_dvd3_step ha ih.1
      rw [show i + (m + 1) = (i + m) + 1 by omega]
      exact ⟨hstep.1, by omega⟩
  have hcontra := (hdesc (a i + 1)).2
  omega

private lemma transition_dvd6 {a : ℕ → ℕ}
    (ha : ∀ i, 0 < a i ∧ 3 ≤ #(Nat.properDivisors (a i)) ∧
      a (i + 1) = (((Nat.properDivisors (a i)).sort (· ≤ ·)).reverse.take 3).sum)
    (i : ℕ) :
    (∃ q, a i = 12 * q ∧ a (i + 1) = 13 * q) ∨
    (∃ b, Nat.Coprime b 10 ∧ a i = 6 * b) := by
  have h2 : 2 ∣ a i := all_even ha i
  have h3 : 3 ∣ a i := all_dvd3 ha i
  have h2_next : 2 ∣ a (i + 1) := all_even ha (i + 1)
  rcases ha i with ⟨hpos, hcard, hnext⟩
  rcases exists_top3 hpos hcard with
    ⟨x, y, z, d₁, d₂, d₃, hsum, hd₁, hd₁₂, hd₂₃, hx, hy, hz, hmin₁, hmin₂, hmin₃⟩
  rw [hnext, hsum] at h2_next ⊢
  have hd₁_eq : d₁ = 2 := by
    have hle := hmin₁ 2 h2 (by omega)
    omega
  subst hd₁_eq
  have hd₂_eq : d₂ = 3 := by
    have hle := hmin₂ 3 h3 (by omega)
    omega
  subst hd₂_eq
  by_cases h4 : 4 ∣ a i
  · left
    have hd₃_eq : d₃ = 4 := by
      have hle := hmin₃ 4 h4 (by omega)
      omega
    subst hd₃_eq
    have h12 : 12 ∣ a i := by
      have hcop : Nat.Coprime 3 4 := by decide
      exact hcop.mul_dvd_of_dvd_of_dvd h3 h4
    rcases h12 with ⟨q, hq⟩
    refine ⟨q, hq, ?_⟩
    omega
  · right
    have hnd5 : ¬ 5 ∣ a i := by
      intro h5
      have hd₃_eq : d₃ = 5 := by
        have hle := hmin₃ 5 h5 (by omega)
        have hne4 : d₃ ≠ 4 := fun h => h4 ⟨z, by rw [h] at hz; exact hz.symm⟩
        omega
      subst hd₃_eq
      have hodd_x : ¬ 2 ∣ x := by omega
      have heven_y : 2 ∣ y := by omega
      have heven_z : 2 ∣ z := by omega
      omega
    have h6 : 6 ∣ a i := by
      have hcop : Nat.Coprime 2 3 := by decide
      exact hcop.mul_dvd_of_dvd_of_dvd h2 h3
    rcases h6 with ⟨b, hb⟩
    refine ⟨b, ?_, hb⟩
    have hnd2b : ¬ 2 ∣ b := by
      rintro ⟨t, rfl⟩
      exact h4 ⟨3 * t, by linarith⟩
    have hnd5b : ¬ 5 ∣ b := by
      rintro ⟨t, rfl⟩
      exact hnd5 ⟨6 * t, by linarith⟩
    have hcop2 : Nat.Coprime b 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd2b |>.symm
    have hcop5 : Nat.Coprime b 5 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hnd5b |>.symm
    exact hcop2.mul_right hcop5

private lemma mem_answer_of_not_pow2_dvd {a : ℕ → ℕ}
    (ha : ∀ i, 0 < a i ∧ 3 ≤ #(Nat.properDivisors (a i)) ∧
      a (i + 1) = (((Nat.properDivisors (a i)).sort (· ≤ ·)).reverse.take 3).sum) :
    ∀ m i, ¬ 2 ^ m ∣ a i → a i ∈ Imo2025p4.answer := by
  intro m
  induction m with
  | zero =>
    intro i h
    exfalso
    exact h (one_dvd _)
  | succ m ih =>
    intro i hnd
    rcases transition_dvd6 ha i with ⟨q, hq, hnext⟩ | ⟨b, hcop, hb⟩
    · have hnd_next : ¬ 2 ^ m ∣ a (i + 1) := by
        intro hdvd
        rw [hnext] at hdvd
        have hcop2_13 : Nat.Coprime (2 ^ m) 13 :=
          (show Nat.Coprime 2 13 by decide).pow_left m
        have h2mq : 2 ^ m ∣ q := hcop2_13.dvd_of_dvd_mul_left hdvd
        rcases h2mq with ⟨t, rfl⟩
        apply hnd
        refine ⟨6 * t, ?_⟩
        rw [hq, pow_succ]
        ring
      rcases ih (i + 1) hnd_next with ⟨k, b, hcop, hnext_eq⟩
      rw [hnext] at hnext_eq
      have h13_dvd : 13 ∣ 6 * 12 ^ k * b := ⟨q, hnext_eq.symm⟩
      have hcop13 : Nat.Coprime 13 (6 * 12 ^ k) :=
        (show Nat.Coprime 13 6 by decide).mul_right ((show Nat.Coprime 13 12 by decide).pow_right k)
      have h13b : 13 ∣ b := hcop13.dvd_of_dvd_mul_left h13_dvd
      rcases h13b with ⟨b', rfl⟩
      have hq_eq : q = 6 * 12 ^ k * b' := by linarith
      have hcop' : Nat.Coprime b' 10 := (Nat.coprime_mul_iff_left.mp hcop).2
      refine ⟨k + 1, b', hcop', ?_⟩
      rw [hq, hq_eq, pow_succ]
      ring
    · exact ⟨0, b, hcop, by simp [hb]⟩

private lemma step_mul12 {q : ℕ} (hq : 0 < q) :
    3 ≤ #(Nat.properDivisors (12 * q)) ∧
    (((Nat.properDivisors (12 * q)).sort (· ≤ ·)).reverse.take 3).sum = 13 * q := by
  have hspec := top3_eq_of_spec (n := 12 * q) (x := 6 * q) (y := 4 * q) (z := 3 * q)
    (by omega) (by omega)
    (Nat.mem_properDivisors.mpr ⟨⟨2, by ring⟩, by omega⟩)
    (Nat.mem_properDivisors.mpr ⟨⟨3, by ring⟩, by omega⟩)
    (Nat.mem_properDivisors.mpr ⟨⟨4, by ring⟩, by omega⟩)
    (by
      intro u hu
      rw [Nat.mem_properDivisors] at hu
      rcases hu.1 with ⟨d, hd⟩
      have hd2 : 2 ≤ d := by nlinarith
      by_cases h2 : d = 2
      · subst h2; right; right; omega
      · by_cases h3 : d = 3
        · subst h3; right; left; omega
        · have hd4 : 4 ≤ d := by omega
          left; nlinarith)
  refine ⟨hspec.1, ?_⟩
  rw [hspec.2]
  simp
  omega

private lemma step_mul6_coprime10 {b : ℕ} (hcop : Nat.Coprime b 10) :
    3 ≤ #(Nat.properDivisors (6 * b)) ∧
    (((Nat.properDivisors (6 * b)).sort (· ≤ ·)).reverse.take 3).sum = 6 * b := by
  have hb_pos : 0 < b := by
    by_contra h
    have hb0 : b = 0 := by omega
    subst hb0
    exact absurd hcop (by decide)
  have hnd2 : ¬ 2 ∣ b := by
    intro h2
    have h2_10 : 2 ∣ 10 := by decide
    have := Nat.dvd_gcd h2 h2_10
    rw [hcop.gcd_eq_one] at this
    omega
  have hnd5 : ¬ 5 ∣ b := by
    intro h5
    have h5_10 : 5 ∣ 10 := by decide
    have := Nat.dvd_gcd h5 h5_10
    rw [hcop.gcd_eq_one] at this
    omega
  have hspec := top3_eq_of_spec (n := 6 * b) (x := 3 * b) (y := 2 * b) (z := b)
    (by omega) (by omega)
    (Nat.mem_properDivisors.mpr ⟨⟨2, by ring⟩, by omega⟩)
    (Nat.mem_properDivisors.mpr ⟨⟨3, by ring⟩, by omega⟩)
    (Nat.mem_properDivisors.mpr ⟨⟨6, by ring⟩, by omega⟩)
    (by
      intro u hu
      rw [Nat.mem_properDivisors] at hu
      rcases hu.1 with ⟨d, hd⟩
      have hd2 : 2 ≤ d := by nlinarith
      by_cases h2 : d = 2
      · subst h2; right; right; omega
      · by_cases h3 : d = 3
        · subst h3; right; left; omega
        · by_cases h4 : d = 4
          · subst h4
            exfalso
            apply hnd2
            rw [Nat.dvd_iff_mod_eq_zero]
            omega
          · by_cases h5 : d = 5
            · subst h5
              exfalso
              apply hnd5
              rw [Nat.dvd_iff_mod_eq_zero]
              omega
            · have hd6 : 6 ≤ d := by omega
              left; nlinarith)
  refine ⟨hspec.1, ?_⟩
  rw [hspec.2]
  simp
  omega

end Imo2025p4

theorem imo2025p4 : {a₁ | ∃ a : ℕ → ℕ, a 0 = a₁ ∧ ∀ i, 0 < a i ∧ 3 ≤ #(Nat.properDivisors (a i)) ∧
    a (i + 1) = (((Nat.properDivisors (a i)).sort (· ≤ ·)).reverse.take 3).sum} = answer := by
  ext a₁
  constructor
  · rintro ⟨a, rfl, ha⟩
    have hnd : ¬ 2 ^ (a 0 + 1) ∣ a 0 := by
      intro hdvd
      have hle : 2 ^ (a 0 + 1) ≤ a 0 := Nat.le_of_dvd (ha 0).1 hdvd
      have hlt : a 0 < 2 ^ (a 0 + 1) := by
        calc a 0 < 2 ^ (a 0) := Nat.lt_two_pow_self
          _ ≤ 2 ^ (a 0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact Imo2025p4.mem_answer_of_not_pow2_dvd ha (a 0 + 1) 0 hnd
  · rintro ⟨k, b, hcop, rfl⟩
    have hb_pos : 0 < b := by
      by_contra h
      have hb0 : b = 0 := by omega
      subst hb0
      exact absurd hcop (by decide)
    let a : ℕ → ℕ := fun i =>
      if i ≤ k then 6 * 12 ^ (k - i) * 13 ^ i * b else 6 * 13 ^ k * b
    refine ⟨a, ?_, ?_⟩
    · simp [a]
    · intro i
      by_cases hi : i < k
      · have hle : i ≤ k := le_of_lt hi
        have hle1 : i + 1 ≤ k := hi
        have hai : a i = 12 * (6 * 12 ^ (k - (i + 1)) * 13 ^ i * b) := by
          simp only [a, hle, ↓reduceIte]
          have hsub : k - i = (k - (i + 1)) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        have hai1 : a (i + 1) = 13 * (6 * 12 ^ (k - (i + 1)) * 13 ^ i * b) := by
          simp only [a, hle1, ↓reduceIte]
          rw [pow_succ]
          ring
        have hq_pos : 0 < 6 * 12 ^ (k - (i + 1)) * 13 ^ i * b := by positivity
        have hstep := Imo2025p4.step_mul12 hq_pos
        rw [hai, hai1]
        exact ⟨by omega, hstep.1, hstep.2.symm⟩
      · have hai : a i = 6 * (13 ^ k * b) := by
          by_cases heq : i = k
          · subst heq; simp [a]; ring
          · have hgt : ¬ i ≤ k := by omega
            simp only [a, hgt, ↓reduceIte]; ring
        have hai1 : a (i + 1) = 6 * (13 ^ k * b) := by
          have hgt : ¬ i + 1 ≤ k := by omega
          simp only [a, hgt, ↓reduceIte]; ring
        have hcop_all : Nat.Coprime (13 ^ k * b) 10 :=
          ((show Nat.Coprime 13 10 by decide).pow_left k).mul_left hcop
        have hstep := Imo2025p4.step_mul6_coprime10 hcop_all
        rw [hai, hai1]
        exact ⟨by positivity, hstep.1, hstep.2.symm⟩
