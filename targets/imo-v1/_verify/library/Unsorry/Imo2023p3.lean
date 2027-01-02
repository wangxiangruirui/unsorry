import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Polynomial

def Imo2023p3.answer : Set.Ici 2 → Set (ℕ → ℕ) :=
  fun _ => {a : ℕ → ℕ | ∃ c d : ℕ, 0 < c ∧ ∀ n, a n = c + n * d}
export Imo2023p3 (answer)

private lemma prod_Icc_eq_prod_fin (a : ℕ → ℕ) (n k : ℕ) :
    ∏ i ∈ Finset.Icc (n + 1) (n + k), a i = ∏ j : Fin k, a (n + j.1 + 1) := by
  symm
  refine Finset.prod_bij (fun (j : Fin k) _ => n + j.1 + 1) ?_ ?_ ?_ ?_
  · intro j _
    dsimp only
    exact Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩
  · intro j₁ _ j₂ _ h
    dsimp only at h
    exact Fin.ext (by omega)
  · intro b hb
    have hb' := Finset.mem_Icc.mp hb
    refine ⟨⟨b - n - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro _ _
    rfl

private lemma prod_Icc_shift (a : ℕ → ℕ) (n k : ℕ) (hk : 1 ≤ k) :
    a (n + k + 1) * (∏ i ∈ Finset.Icc (n + 1) (n + k), a i) =
    a (n + 1) * (∏ i ∈ Finset.Icc ((n + 1) + 1) ((n + 1) + k), a i) := by
  rw [prod_Icc_eq_prod_fin a n k, prod_Icc_eq_prod_fin a (n + 1) k]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  have hcongr :
      (∏ x : Fin m, a (n + x.succ.1 + 1)) = ∏ x : Fin m, a (n + 1 + x.castSucc.1 + 1) := by
    refine Finset.prod_congr rfl fun x _ => ?_
    congr 1
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  rw [hcongr]
  have h0 : n + (0 : Fin (m + 1)).1 + 1 = n + 1 := by simp
  have hlast : n + 1 + (Fin.last m).1 + 1 = n + (m + 1) + 1 := by
    simp only [Fin.val_last]
    omega
  rw [h0, hlast]
  ring

private lemma add_prod_lower_bound (x : ℕ) : ∀ (m : ℕ) (f : ℕ → ℕ),
    x ^ (m + 1) + (∑ j ∈ Finset.range (m + 1), f j) * x ^ m ≤
    ∏ j ∈ Finset.range (m + 1), (x + f j) := by
  intro m
  induction m with
  | zero =>
    intro f
    simp
  | succ m ih =>
    intro f
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hih := ih f
    have hexp :
        (x ^ (m + 1) + (∑ j ∈ Finset.range (m + 1), f j) * x ^ m) * (x + f (m + 1)) =
        x ^ (m + 2) + ((∑ j ∈ Finset.range (m + 1), f j) + f (m + 1)) * x ^ (m + 1) +
        (∑ j ∈ Finset.range (m + 1), f j) * f (m + 1) * x ^ m := by
      ring
    calc x ^ (m + 2) + ((∑ j ∈ Finset.range (m + 1), f j) + f (m + 1)) * x ^ (m + 1)
        ≤ (x ^ (m + 1) + (∑ j ∈ Finset.range (m + 1), f j) * x ^ m) * (x + f (m + 1)) := by
          omega
      _ ≤ (∏ j ∈ Finset.range (m + 1), (x + f j)) * (x + f (m + 1)) :=
          Nat.mul_le_mul_right _ hih

private lemma natDegree_prod_X_add_C : ∀ (k : ℕ) (f : Fin k → ℕ),
    (∏ j : Fin k, (Polynomial.X + Polynomial.C (f j))).natDegree = k := by
  intro k
  induction k with
  | zero =>
    intro f
    simp
  | succ k ih =>
    intro f
    rw [Fin.prod_univ_succ]
    have hm1 : (Polynomial.X + Polynomial.C (f 0)).Monic := Polynomial.monic_X_add_C _
    have hm2 : (∏ j : Fin k, (Polynomial.X + Polynomial.C (f j.succ))).Monic :=
      Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ => Polynomial.monic_X_add_C _
    rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, Polynomial.natDegree_X_add_C, ih]
    omega

private lemma eval_map_natCast (R : ℕ[X]) (x : ℕ) :
    (R.map (Nat.castRingHom ℤ)).eval (x : ℤ) = ((R.eval x : ℕ) : ℤ) := by
  induction R using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [Polynomial.map_add, Polynomial.eval_add, ihp, ihq]
  | monomial n a =>
    simp [Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma prod_lt_prod_of_lt {k : ℕ} (hk : 0 < k) {f g : Fin k → ℕ}
    (hfg : ∀ j, f j < g j) : ∏ j : Fin k, f j < ∏ j : Fin k, g j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  induction m with
  | zero =>
    simp only [Fin.prod_univ_one]
    exact hfg 0
  | succ m ih =>
    rw [Fin.prod_univ_succ (f := f), Fin.prod_univ_succ (f := g)]
    have h1 : f 0 < g 0 := hfg 0
    have h2 : ∏ j : Fin (m + 1), f j.succ < ∏ j : Fin (m + 1), g j.succ :=
      ih (Nat.succ_pos m) fun j => hfg j.succ
    calc f 0 * ∏ j : Fin (m + 1), f j.succ
        ≤ f 0 * ∏ j : Fin (m + 1), g j.succ := Nat.mul_le_mul_left _ (le_of_lt h2)
      _ < g 0 * ∏ j : Fin (m + 1), g j.succ := Nat.mul_lt_mul_of_pos_right h1 (by omega)

theorem imo2023p3 : (fun (k : Set.Ici 2) ↦ {a : ℕ → ℕ |
    (∀ i, 0 < a i) ∧ ∃ P : ℕ[X], P.Monic ∧ P.degree = k ∧
    ∀ n, P.eval (a n) = ∏ i ∈ Finset.Icc (n + 1) (n + ↑k), a i}) = answer := by
  funext ⟨k, hk⟩
  have hk2 : 2 ≤ k := hk
  ext a
  simp only [Set.mem_setOf_eq, answer]
  constructor
  · rintro ⟨hpos, P, hmonic, hdeg, hPprod⟩
    have hnatDeg : P.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some hdeg
    have hcoeff_k : P.coeff k = 1 := by
      rw [← hnatDeg]
      exact hmonic.coeff_natDegree
    have hPeval : ∀ x : ℕ, P.eval x = x ^ k + ∑ j ∈ Finset.range k, P.coeff j * x ^ j := by
      intro x
      rw [Polynomial.eval_eq_sum_range, hnatDeg, Finset.sum_range_succ, hcoeff_k, one_mul, add_comm]
    by_cases hzero : ∀ j ∈ Finset.range k, P.coeff j = 0
    · -- Case A: P = X^k, so the sequence a is constant.
      have hPeval_pow : ∀ x : ℕ, P.eval x = x ^ k := by
        intro x
        rw [hPeval x]
        have hsum0 : ∑ j ∈ Finset.range k, P.coeff j * x ^ j = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hzero j hj, zero_mul]
        omega
      classical
      have hex : ∃ m : ℕ, ∃ r : ℕ, a r = m := ⟨a 0, 0, rfl⟩
      let m : ℕ := Nat.find hex
      have hm_spec : ∃ r : ℕ, a r = m := Nat.find_spec hex
      have hm_le : ∀ i : ℕ, m ≤ a i := by
        intro i
        by_contra hlt
        exact Nat.find_min hex (lt_of_not_ge hlt) ⟨i, rfl⟩
      rcases hm_spec with ⟨r, hr⟩
      have hm_pos : 0 < m := by rw [← hr]; exact hpos r
      have hstep_min : ∀ t : ℕ, a t = m → a (t + 1) = m := by
        intro t ht
        by_contra hne
        have hgt : m < a (t + 1) := by
          have := hm_le (t + 1)
          omega
        have hprod_eq : ∏ j : Fin k, a (t + j.1 + 1) = m ^ k := by
          rw [← prod_Icc_eq_prod_fin, ← hPprod t, hPeval_pow, ht]
        let j0 : Fin k := ⟨0, by omega⟩
        have hprod_lt : m ^ k < ∏ j : Fin k, a (t + j.1 + 1) := by
          have h1 : m ^ k = ∏ _j : Fin k, m := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [h1, ← Finset.mul_prod_erase Finset.univ (fun _ : Fin k => m) (Finset.mem_univ j0),
            ← Finset.mul_prod_erase Finset.univ (fun j : Fin k => a (t + j.1 + 1)) (Finset.mem_univ j0)]
          have h0_lt : m < a (t + j0.1 + 1) := by
            simpa only [j0, Nat.add_zero] using hgt
          have herase_le : ∏ j ∈ Finset.univ.erase j0, m ≤
              ∏ j ∈ Finset.univ.erase j0, a (t + j.1 + 1) :=
            Finset.prod_le_prod' fun j _ => hm_le _
          have herase_pos : 0 < ∏ _j ∈ Finset.univ.erase j0, m :=
            Finset.prod_pos fun _ _ => hm_pos
          nlinarith
        omega
      have hge_r : ∀ n : ℕ, r ≤ n → a n = m := by
        intro n hn
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        clear hn
        induction d with
        | zero => simpa using hr
        | succ d ih =>
          rw [← Nat.add_assoc]
          exact hstep_min (r + d) ih
      have hdown : ∀ t : ℕ, ∀ n : ℕ, r ≤ n + t → a n = m := by
        intro t
        induction t with
        | zero =>
          intro n hn
          exact hge_r n (by omega)
        | succ t ih =>
          intro n hn
          have hpow_eq : a n ^ k = m ^ k := by
            calc a n ^ k
                = P.eval (a n) := (hPeval_pow (a n)).symm
              _ = ∏ i ∈ Finset.Icc (n + 1) (n + k), a i := hPprod n
              _ = ∏ j : Fin k, a (n + j.1 + 1) := prod_Icc_eq_prod_fin a n k
              _ = ∏ _j : Fin k, m := Finset.prod_congr rfl fun j _ => ih (n + j.1 + 1) (by omega)
              _ = m ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rcases lt_trichotomy (a n) m with hlt | heq | hgt
          · have := Nat.pow_lt_pow_left hlt (by omega : k ≠ 0)
            omega
          · exact heq
          · have := Nat.pow_lt_pow_left hgt (by omega : k ≠ 0)
            omega
      exact ⟨m, 0, hm_pos, fun n => by simpa using hdown r n (by omega)⟩
    · -- Case B: P ≠ X^k, so a is a strictly increasing arithmetic progression.
      rw [not_forall] at hzero
      rcases hzero with ⟨j₀, hj₀⟩
      rw [Classical.not_imp] at hj₀
      rcases hj₀ with ⟨hj₀mem, hj₀ne⟩
      have hP_strictMono : ∀ {x y : ℕ}, x < y → P.eval x < P.eval y := by
        intro x y hxy
        rw [hPeval x, hPeval y]
        have hpow : x ^ k < y ^ k := Nat.pow_lt_pow_left hxy (by omega : k ≠ 0)
        have hsum : ∑ j ∈ Finset.range k, P.coeff j * x ^ j ≤
            ∑ j ∈ Finset.range k, P.coeff j * y ^ j :=
          Finset.sum_le_sum fun j _ =>
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_lt hxy) j)
        omega
      have hP_gt_pow : ∀ {x : ℕ}, 0 < x → x ^ k < P.eval x := by
        intro x hx
        rw [hPeval x]
        have hterm : 0 < P.coeff j₀ * x ^ j₀ :=
          Nat.mul_pos (Nat.pos_of_ne_zero hj₀ne) (pow_pos hx j₀)
        have hle : P.coeff j₀ * x ^ j₀ ≤ ∑ j ∈ Finset.range k, P.coeff j * x ^ j :=
          Finset.single_le_sum (f := fun j => P.coeff j * x ^ j) (fun _ _ => Nat.zero_le _) hj₀mem
        omega
      have hP_pos : ∀ {x : ℕ}, 0 < x → 0 < P.eval x := by
        intro x hx
        have h1 : 0 < x ^ k := pow_pos hx k
        have h2 : x ^ k < P.eval x := hP_gt_pow hx
        omega
      have hshift : ∀ n : ℕ, a (n + k + 1) * P.eval (a n) = a (n + 1) * P.eval (a (n + 1)) := by
        intro n
        rw [hPprod n, hPprod (n + 1)]
        exact prod_Icc_shift a n k (by omega)
      -- Sub-step B2: a is strictly increasing.
      have ha_step : ∀ N : ℕ, a N < a (N + 1) := by
        intro N
        classical
        have hex : ∃ m : ℕ, ∃ r : ℕ, N ≤ r ∧ a r = m := ⟨a N, N, le_rfl, rfl⟩
        let mN : ℕ := Nat.find hex
        have hmN_spec : ∃ r : ℕ, N ≤ r ∧ a r = mN := Nat.find_spec hex
        have hmN_le : ∀ i : ℕ, N ≤ i → mN ≤ a i := by
          intro i hi
          by_contra hlt
          exact Nat.find_min hex (lt_of_not_ge hlt) ⟨i, hi, rfl⟩
        have hback : ∀ t : ℕ, N < t → a t = mN → a (t - 1) = mN := by
          intro t ht hat
          have hle_prev : mN ≤ a (t - 1) := hmN_le (t - 1) (by omega)
          by_contra hne
          have hlt_prev : a t < a (t - 1) := by omega
          have hPlt : P.eval (a t) < P.eval (a (t - 1)) := hP_strictMono hlt_prev
          have hsh := hshift (t - 1)
          have ht1 : t - 1 + 1 = t := by omega
          have htk : t - 1 + k + 1 = t + k := by omega
          rw [ht1, htk] at hsh
          have hmul_lt : a (t + k) * P.eval (a (t - 1)) < a t * P.eval (a (t - 1)) := by
            rw [hsh]
            exact Nat.mul_lt_mul_of_pos_left hPlt (hpos t)
          have hatk_lt : a (t + k) < a t :=
            Nat.lt_of_mul_lt_mul_right hmul_lt
          have hatk_ge : mN ≤ a (t + k) := hmN_le (t + k) (by omega)
          omega
        have huniq : ∀ r : ℕ, N ≤ r → a r = mN → r = N := by
          intro r hr har
          by_contra hne
          have hrgt : N < r := by omega
          have har_prev : a (r - 1) = mN := hback r hrgt har
          have hsh := hshift (r - 1)
          have hr1 : r - 1 + 1 = r := by omega
          have hrk : r - 1 + k + 1 = r + k := by omega
          rw [hr1, hrk, har_prev, har] at hsh
          have hark : a (r + k) = mN :=
            Nat.mul_right_cancel (hP_pos (by rw [← har]; exact hpos r)) hsh
          have hchain : ∀ j : ℕ, j ≤ k → a (r + k - j) = mN := by
            intro j
            induction j with
            | zero =>
              intro _
              simpa using hark
            | succ j ih =>
              intro hjk
              have hprev := ih (by omega)
              have hgtN : N < r + k - j := by omega
              have hsub : r + k - j - 1 = r + k - (j + 1) := by omega
              rw [← hsub]
              exact hback (r + k - j) hgtN hprev
          have hPeq : P.eval (a r) = a r ^ k := by
            calc P.eval (a r)
                = ∏ i ∈ Finset.Icc (r + 1) (r + k), a i := hPprod r
              _ = ∏ j : Fin k, a (r + j.1 + 1) := prod_Icc_eq_prod_fin a r k
              _ = ∏ _j : Fin k, mN := by
                  refine Finset.prod_congr rfl fun j _ => ?_
                  have hidx : r + k - (k - 1 - j.1) = r + j.1 + 1 := by
                    have := j.isLt
                    omega
                  rw [← hidx]
                  exact hchain (k - 1 - j.1) (by omega)
              _ = mN ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              _ = a r ^ k := by rw [har]
          have hPgt := hP_gt_pow (hpos r)
          omega
        rcases hmN_spec with ⟨r0, hr0ge, har0⟩
        have hr0eq : r0 = N := huniq r0 hr0ge har0
        have haN : a N = mN := by rw [← hr0eq]; exact har0
        have haN1_ge : mN ≤ a (N + 1) := hmN_le (N + 1) (by omega)
        have haN1_ne : a (N + 1) ≠ mN := by
          intro heq
          have := huniq (N + 1) (by omega) heq
          omega
        omega
      have ha_strict : StrictMono a := strictMono_nat_of_lt_succ ha_step
      have ha_ge_id : ∀ n : ℕ, n ≤ a n := by
        intro n
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih =>
          have := ha_step n
          omega
      -- Sub-step B3: Differences a (n + j + 1) - a n are uniformly bounded for large n.
      let c : ℕ := P.coeff (k - 1)
      let C : ℕ := ∑ j ∈ Finset.range (k - 1), P.coeff j
      have hk_eq : k - 1 + 1 = k := by omega
      have hPeval_upper : ∀ x : ℕ, C + 1 ≤ x → P.eval x < x ^ k + (c + 1) * x ^ (k - 1) := by
        intro x hx
        have hsplit : P.eval x =
            x ^ k + c * x ^ (k - 1) + ∑ j ∈ Finset.range (k - 1), P.coeff j * x ^ j := by
          rw [hPeval x]
          have hsum_split : ∑ j ∈ Finset.range k, P.coeff j * x ^ j =
              (∑ j ∈ Finset.range (k - 1), P.coeff j * x ^ j) + c * x ^ (k - 1) := by
            conv_lhs => rw [← hk_eq, Finset.sum_range_succ]
          omega
        have hlow_sum : ∑ j ∈ Finset.range (k - 1), P.coeff j * x ^ j ≤ C * x ^ (k - 2) := by
          calc ∑ j ∈ Finset.range (k - 1), P.coeff j * x ^ j
              ≤ ∑ j ∈ Finset.range (k - 1), P.coeff j * x ^ (k - 2) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjlt : j < k - 1 := Finset.mem_range.mp hj
                exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
            _ = C * x ^ (k - 2) := (Finset.sum_mul _ _ _).symm
        have hstrict : C * x ^ (k - 2) < x ^ (k - 1) := by
          calc C * x ^ (k - 2)
              < x * x ^ (k - 2) := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
            _ = x ^ (k - 2 + 1) := (pow_succ' x (k - 2)).symm
            _ = x ^ (k - 1) := by congr 1; omega
        have hring : x ^ k + c * x ^ (k - 1) + x ^ (k - 1) = x ^ k + (c + 1) * x ^ (k - 1) := by
          ring
        omega
      have hdiff_lt : ∀ n : ℕ, C + 1 ≤ n → ∀ j : Fin k, a (n + j.1 + 1) - a n < c + 1 := by
        intro n hn j
        have hlow := add_prod_lower_bound (a n) (k - 1) (fun i => a (n + i + 1) - a n)
        rw [hk_eq] at hlow
        have hprod_eq : ∏ i ∈ Finset.range k, (a n + (a (n + i + 1) - a n)) = P.eval (a n) := by
          rw [hPprod n, prod_Icc_eq_prod_fin, Fin.prod_univ_eq_prod_range (fun i => a (n + i + 1)) k]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hle : a n ≤ a (n + i + 1) := ha_strict.monotone (by omega)
          omega
        rw [hprod_eq] at hlow
        have hup := hPeval_upper (a n) (by have := ha_ge_id n; omega)
        have hmul_lt : (∑ i ∈ Finset.range k, (a (n + i + 1) - a n)) * a n ^ (k - 1) <
            (c + 1) * a n ^ (k - 1) := by
          omega
        have hsum_lt : ∑ i ∈ Finset.range k, (a (n + i + 1) - a n) < c + 1 :=
          Nat.lt_of_mul_lt_mul_right hmul_lt
        have hsingle : a (n + j.1 + 1) - a n ≤ ∑ i ∈ Finset.range k, (a (n + i + 1) - a n) :=
          Finset.single_le_sum (f := fun i => a (n + i + 1) - a n)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr j.isLt)
        omega
      -- Sub-step B4: Eventually Q(tuple n) = P, forcing constant step d for n ≥ N₁.
      let Q : (Fin k → ℕ) → ℕ[X] := fun r => ∏ j : Fin k, (Polynomial.X + Polynomial.C (r j))
      let tuple : ℕ → (Fin k → Fin (c + 1)) := fun n j =>
        if h : C + 1 ≤ n then ⟨a (n + j.1 + 1) - a n, hdiff_lt n h j⟩ else ⟨0, Nat.succ_pos c⟩
      let Qf : (Fin k → Fin (c + 1)) → ℕ[X] := fun r => Q (fun j => (r j).1)
      have hQeval : ∀ n : ℕ, C + 1 ≤ n → (Qf (tuple n)).eval (a n) = P.eval (a n) := by
        intro n hn
        rw [hPprod n, prod_Icc_eq_prod_fin]
        simp only [Qf, Q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [tuple, hn, ↓reduceDIte]
        have hle : a n ≤ a (n + j.1 + 1) := ha_strict.monotone (by omega)
        omega
      have hfin_eq : ∀ R : ℕ[X], R ≠ P → ({n : ℕ | R.eval (a n) = P.eval (a n)}).Finite := by
        intro R hRP
        let f : ℕ →+* ℤ := Nat.castRingHom ℤ
        let Pz : ℤ[X] := P.map f
        let Rz : ℤ[X] := R.map f
        have hRz_ne : Rz ≠ Pz := by
          intro h
          exact hRP (Polynomial.map_injective f Nat.cast_injective h)
        have hsub_ne : Pz - Rz ≠ 0 := sub_ne_zero.mpr (Ne.symm hRz_ne)
        have hsub_set : {n : ℕ | R.eval (a n) = P.eval (a n)} ⊆
            (fun n => (a n : ℤ)) ⁻¹' ((Pz - Rz).roots.toFinset : Set ℤ) := by
          intro n hn
          change (a n : ℤ) ∈ (Pz - Rz).roots.toFinset
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
            Polynomial.eval_sub]
          have h1 : Pz.eval (a n : ℤ) = ((P.eval (a n) : ℕ) : ℤ) := eval_map_natCast P (a n)
          have h2 : Rz.eval (a n : ℤ) = ((R.eval (a n) : ℕ) : ℤ) := eval_map_natCast R (a n)
          rw [h1, h2, hn, sub_self]
        have hinj : Function.Injective (fun n : ℕ => (a n : ℤ)) :=
          Nat.cast_injective.comp ha_strict.injective
        exact ((Finset.finite_toSet _).preimage hinj.injOn).subset hsub_set
      let Bad : Set ℕ := {n : ℕ | C + 1 ≤ n ∧ Qf (tuple n) ≠ P}
      have hBad_sub : Bad ⊆ ⋃ r ∈ {r : Fin k → Fin (c + 1) | Qf r ≠ P},
          {n : ℕ | (Qf r).eval (a n) = P.eval (a n)} := by
        intro n ⟨hn, hne⟩
        exact Set.mem_iUnion₂.mpr ⟨tuple n, hne, hQeval n hn⟩
      have hBad_fin : Bad.Finite :=
        (Set.Finite.biUnion (Set.toFinite _) fun r hr => hfin_eq (Qf r) hr).subset hBad_sub
      rcases hBad_fin.bddAbove with ⟨M, hM⟩
      let N₁ : ℕ := max (C + 1) (M + 1)
      have hQ_eq_P : ∀ n : ℕ, N₁ ≤ n → Q (fun j : Fin k => a (n + j.1 + 1) - a n) = P := by
        intro n hn
        have hnC : C + 1 ≤ n := le_trans (le_max_left _ _) hn
        have hnotBad : n ∉ Bad := by
          intro hmem
          have := hM hmem
          omega
        have hQf_eq : Qf (tuple n) = P := by
          by_contra hne
          exact hnotBad ⟨hnC, hne⟩
        have hfun : (fun j : Fin k => (tuple n j).1) = (fun j : Fin k => a (n + j.1 + 1) - a n) := by
          funext j
          simp only [tuple, hnC, ↓reduceDIte]
        rw [← hfun]
        exact hQf_eq
      let d : ℕ := a (N₁ + 1) - a N₁
      have hstep_tail : ∀ n : ℕ, N₁ ≤ n → a (n + 1) = a n + d := by
        intro n hn
        have hQQ : Q (fun j : Fin k => a (n + j.1 + 1) - a n) =
            Q (fun j : Fin k => a (N₁ + j.1 + 1) - a N₁) := by
          rw [hQ_eq_P n hn, hQ_eq_P N₁ le_rfl]
        have hroot_le : ∀ (u v : Fin k → ℕ),
            Q u = Q v → (∀ j : Fin k, v ⟨0, by omega⟩ ≤ v j) → v ⟨0, by omega⟩ ≤ u ⟨0, by omega⟩ := by
          intro u v hQuv hvmin
          let f : ℕ →+* ℤ := Nat.castRingHom ℤ
          have hmap : (Q u).map f = (Q v).map f := congrArg (Polynomial.map f) hQuv
          have heval := congrArg (fun R : ℤ[X] => R.eval (-(u ⟨0, by omega⟩ : ℤ))) hmap
          simp only [Q, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
            Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, f,
            Nat.coe_castRingHom] at heval
          have hlhs : ∏ j : Fin k, (-(u ⟨0, by omega⟩ : ℤ) + (u j : ℤ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by ring)
          rw [hlhs] at heval
          rcases Finset.prod_eq_zero_iff.mp heval.symm with ⟨j, _, hj0⟩
          have huv : u ⟨0, by omega⟩ = v j := by omega
          have hmin := hvmin j
          omega
        have hmin_r : ∀ m : ℕ, ∀ j : Fin k,
            a (m + (⟨0, by omega⟩ : Fin k).1 + 1) - a m ≤ a (m + j.1 + 1) - a m := by
          intro m j
          have h1 : a (m + 1) ≤ a (m + j.1 + 1) := ha_strict.monotone (by omega)
          simpa using Nat.sub_le_sub_right h1 (a m)
        have hle1 := hroot_le _ _ hQQ (hmin_r N₁)
        have hle2 := hroot_le _ _ hQQ.symm (hmin_r n)
        have hdiff_eq : a (n + 1) - a n = d := by
          simpa only [d, Nat.add_zero] using le_antisymm hle2 hle1
        have hlt : a n < a (n + 1) := ha_step n
        omega
      have htail_formula : ∀ j : ℕ, a (N₁ + j) = a N₁ + j * d := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [← Nat.add_assoc, hstep_tail (N₁ + j) (by omega), ih]
          ring
      have hP_formula : P = Q (fun j : Fin k => (j.1 + 1) * d) := by
        rw [← hQ_eq_P N₁ le_rfl]
        congr 1
        funext j
        have hj := htail_formula (j.1 + 1)
        have hidx : N₁ + j.1 + 1 = N₁ + (j.1 + 1) := by omega
        rw [hidx, hj]
        omega
      -- Sub-step B5: Downward induction from N₁ to 0.
      have hstep_all : ∀ t : ℕ, ∀ m : ℕ, N₁ ≤ m + t → a (m + 1) = a m + d := by
        intro t
        induction t with
        | zero =>
          intro m hm
          exact hstep_tail m (by omega)
        | succ t ih =>
          intro m hm
          have hfrom : ∀ j : ℕ, a (m + 1 + j) = a (m + 1) + j * d := by
            intro j
            induction j with
            | zero => simp
            | succ j ihj =>
              have hstep_j : a (m + 1 + j + 1) = a (m + 1 + j) + d := ih (m + 1 + j) (by omega)
              have hidx : m + 1 + (j + 1) = m + 1 + j + 1 := by omega
              rw [hidx, hstep_j, ihj]
              ring
          have hprod_eq :
              ∏ j : Fin k, (a m + d + j.1 * d) = ∏ j : Fin k, (a (m + 1) + j.1 * d) := by
            calc ∏ j : Fin k, (a m + d + j.1 * d)
                = ∏ j : Fin k, (a m + (j.1 + 1) * d) := by
                  refine Finset.prod_congr rfl fun j _ => ?_
                  ring
              _ = P.eval (a m) := by
                  rw [hP_formula]
                  simp only [Q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
                    Polynomial.eval_C]
              _ = ∏ i ∈ Finset.Icc (m + 1) (m + k), a i := hPprod m
              _ = ∏ j : Fin k, a (m + j.1 + 1) := prod_Icc_eq_prod_fin a m k
              _ = ∏ j : Fin k, (a (m + 1) + j.1 * d) := by
                  refine Finset.prod_congr rfl fun j _ => ?_
                  have hidx : m + j.1 + 1 = m + 1 + j.1 := by omega
                  rw [hidx, hfrom j.1]
          rcases lt_trichotomy (a m + d) (a (m + 1)) with hlt | heq | hgt
          · have := prod_lt_prod_of_lt (by omega : 0 < k) (fun j : Fin k => by
              change a m + d + j.1 * d < a (m + 1) + j.1 * d
              omega)
            omega
          · exact heq.symm
          · have := prod_lt_prod_of_lt (by omega : 0 < k) (fun j : Fin k => by
              change a (m + 1) + j.1 * d < a m + d + j.1 * d
              omega)
            omega
      have ha_arith : ∀ n : ℕ, a n = a 0 + n * d := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [hstep_all N₁ n (by omega), ih]
          ring
      exact ⟨a 0, d, hpos 0, ha_arith⟩
  · rintro ⟨c, d, hc, ha⟩
    refine ⟨fun i => by rw [ha i]; omega, ?_⟩
    let P : ℕ[X] := ∏ j : Fin k, (Polynomial.X + Polynomial.C ((j.1 + 1) * d))
    have hmonic : P.Monic :=
      Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ => Polynomial.monic_X_add_C _
    refine ⟨P, hmonic, ?_, ?_⟩
    · exact (Polynomial.degree_eq_iff_natDegree_eq hmonic.ne_zero).mpr (natDegree_prod_X_add_C k _)
    · intro n
      rw [prod_Icc_eq_prod_fin]
      simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [ha n, ha (n + j.1 + 1)]
      ring
