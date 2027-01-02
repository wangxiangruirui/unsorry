import Mathlib

open MeasureTheory

private def steinerY (A : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | ∃ y₁ y₂ : ℝ, (p.1, y₁) ∈ A ∧ (p.1, y₂) ∈ A ∧ |p.2| ≤ (y₂ - y₁) / 2}

private lemma steinerY_isCompact {A : Set (ℝ × ℝ)} (hA : IsCompact A)
    (hD : ∀ p ∈ A, ∀ q ∈ A, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1) :
    IsCompact (steinerY A) := by
  let B : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℝ) := A ×ˢ (A ×ˢ Set.Icc (-1 : ℝ) 1)
  have hB : IsCompact B := hA.prod (hA.prod isCompact_Icc)
  let T : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℝ) :=
    B ∩ {t | t.1.1 = t.2.1.1} ∩ {t | |t.2.2| ≤ (t.2.1.2 - t.1.2) / 2}
  have hT_closed : IsClosed T := by
    have h1 : IsClosed B := hB.isClosed
    have h2 : IsClosed {t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ | t.1.1 = t.2.1.1} :=
      isClosed_eq (continuous_fst.comp continuous_fst)
        (continuous_fst.comp (continuous_fst.comp continuous_snd))
    have h3 : IsClosed {t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ | |t.2.2| ≤ (t.2.1.2 - t.1.2) / 2} :=
      isClosed_le (continuous_abs.comp (continuous_snd.comp continuous_snd))
        (((continuous_snd.comp (continuous_fst.comp continuous_snd)).sub
          (continuous_snd.comp continuous_fst)).div_const 2)
    exact (h1.inter h2).inter h3
  have hT_compact : IsCompact T :=
    hB.of_isClosed_subset hT_closed (fun _ ht => ht.1.1)
  have himg : (fun t : (ℝ × ℝ) × (ℝ × ℝ) × ℝ => (t.1.1, t.2.2)) '' T = steinerY A := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, y'⟩, ⟨⟨⟨h1, h2, _⟩, hx⟩, hy⟩, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      simp only [Set.mem_setOf_eq] at hx hy
      dsimp only at h1 h2 hx hy
      rw [← hx] at h2
      exact ⟨y₁, y₂, h1, h2, hy⟩
    · rintro ⟨y₁, y₂, h1, h2, hy⟩
      have hdiff : (y₂ - y₁) ^ 2 ≤ 1 := by
        have := hD (x, y₂) h2 (x, y₁) h1
        simpa using this
      have hy_abs : |y| ≤ 1 := by
        have hle1 : y₂ - y₁ ≤ 1 := by nlinarith
        have habs : |y| ≤ (y₂ - y₁) / 2 := hy
        linarith
      have hy_icc : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy_abs
      refine ⟨((x, y₁), (x, y₂), y), ⟨⟨⟨h1, h2, hy_icc⟩, rfl⟩, hy⟩, rfl⟩
  rw [← himg]
  exact hT_compact.image
    ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))

private lemma steinerY_diam {A : Set (ℝ × ℝ)}
    (hD : ∀ p ∈ A, ∀ q ∈ A, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1) :
    ∀ p ∈ steinerY A, ∀ q ∈ steinerY A, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1 := by
  rintro ⟨x₁, y₁⟩ ⟨a₁, b₁, ha₁, hb₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨a₂, b₂, ha₂, hb₂, hy₂⟩
  have h1 : (x₁ - x₂) ^ 2 + (b₁ - a₂) ^ 2 ≤ 1 := hD (x₁, b₁) hb₁ (x₂, a₂) ha₂
  have h2 : (x₁ - x₂) ^ 2 + (a₁ - b₂) ^ 2 ≤ 1 := hD (x₁, a₁) ha₁ (x₂, b₂) hb₂
  have hsum : |y₁ - y₂| ≤ ((b₁ - a₂) + (b₂ - a₁)) / 2 := by
    have htri : |y₁ - y₂| ≤ |y₁| + |y₂| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le y₁ (-y₂)
    linarith
  have hsq1 : (y₁ - y₂) ^ 2 ≤ (((b₁ - a₂) + (b₂ - a₁)) / 2) ^ 2 := by
    have habs : |y₁ - y₂| ^ 2 ≤ (((b₁ - a₂) + (b₂ - a₁)) / 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsum 2
    simpa [sq_abs] using habs
  nlinarith [sq_nonneg ((b₁ - a₂) - (b₂ - a₁))]

private lemma steinerY_symm {A : Set (ℝ × ℝ)} {x y : ℝ} (h : (x, y) ∈ steinerY A) :
    (x, -y) ∈ steinerY A := by
  rcases h with ⟨y₁, y₂, h1, h2, hy⟩
  exact ⟨y₁, y₂, h1, h2, by simpa [abs_neg] using hy⟩

private lemma volume_le_steinerY {A : Set (ℝ × ℝ)} (hA : IsCompact A)
    (hD : ∀ p ∈ A, ∀ q ∈ A, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1) :
    volume A ≤ volume (steinerY A) := by
  have hA_meas : MeasurableSet A := hA.measurableSet
  have hS_meas : MeasurableSet (steinerY A) := (steinerY_isCompact hA hD).measurableSet
  change (volume.prod volume) A ≤ (volume.prod volume) (steinerY A)
  rw [Measure.prod_apply hA_meas, Measure.prod_apply hS_meas]
  apply lintegral_mono
  intro x
  set Sx : Set ℝ := Prod.mk x ⁻¹' A
  set Tx : Set ℝ := Prod.mk x ⁻¹' steinerY A
  by_cases hne : Sx.Nonempty
  · rcases hne with ⟨y₀, hy₀⟩
    have hSx_closed : IsClosed Sx := hA.isClosed.preimage (continuous_const.prodMk continuous_id)
    have hSx_sub : Sx ⊆ Set.Icc (y₀ - 1) (y₀ + 1) := by
      intro y hy
      have hsq : (y - y₀) ^ 2 ≤ 1 := by
        have := hD (x, y) hy (x, y₀) hy₀
        simpa using this
      constructor <;> nlinarith
    have hSx_compact : IsCompact Sx := isCompact_Icc.of_isClosed_subset hSx_closed hSx_sub
    rcases hSx_compact.exists_isMinOn ⟨y₀, hy₀⟩ continuousOn_id with ⟨a, ha_mem, ha_min⟩
    rcases hSx_compact.exists_isMaxOn ⟨y₀, hy₀⟩ continuousOn_id with ⟨b, hb_mem, hb_max⟩
    have hsub1 : Sx ⊆ Set.Icc a b := fun y hy => ⟨ha_min hy, hb_max hy⟩
    have hsub2 : Set.Icc (-(b - a) / 2) ((b - a) / 2) ⊆ Tx := by
      intro y ⟨hlo, hhi⟩
      refine ⟨a, b, ha_mem, hb_mem, ?_⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc volume Sx
        ≤ volume (Set.Icc a b) := measure_mono hsub1
      _ = ENNReal.ofReal (b - a) := Real.volume_Icc
      _ = volume (Set.Icc (-(b - a) / 2) ((b - a) / 2)) := by
          rw [Real.volume_Icc]
          congr 1; ring
      _ ≤ volume Tx := measure_mono hsub2
  · change volume Sx ≤ volume Tx
    rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact zero_le _

theorem putnam_1967_a5_isodiametric_area_le (R : Set (EuclideanSpace ℝ (Fin 2))) (hd : ∀ P ∈ R, ∀ Q ∈ R, dist P Q ≤ 1) : (MeasureTheory.volume R).toReal ≤ Real.pi / 4 := by
  by_cases hR : R.Nonempty
  · rcases hR with ⟨P₀, hP₀⟩
    set K := closure R
    have hK_diam : ∀ P ∈ K, ∀ Q ∈ K, dist P Q ≤ 1 := by
      have h1 : ∀ P ∈ R, ∀ Q ∈ K, dist P Q ≤ 1 := fun P hP =>
        closure_minimal (fun Q hQ => hd P hP Q hQ)
          (isClosed_le (continuous_const.dist continuous_id) continuous_const)
      intro P hP Q hQ
      exact closure_minimal (fun P' hP' => h1 P' hP' Q hQ)
        (isClosed_le (continuous_id.dist continuous_const) continuous_const) hP
    have hK_sub_ball : K ⊆ Metric.closedBall P₀ 1 := by
      intro Q hQ
      exact hK_diam Q hQ P₀ (subset_closure hP₀)
    have hK_compact : IsCompact K :=
      (isCompact_closedBall P₀ 1).of_isClosed_subset isClosed_closure hK_sub_ball
    let f : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun P => (P 0, P 1)
    let g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => WithLp.toLp 2 ![p.1, p.2]
    have hgf : ∀ P : EuclideanSpace ℝ (Fin 2), g (f P) = P := by
      intro P; ext i; fin_cases i <;> simp [f, g]
    have hf_cont : Continuous f :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).prodMk (PiLp.continuous_apply 2 (fun _ => ℝ) 1)
    have hf_mp : MeasurePreserving f volume volume := by
      have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
        PiLp.volume_preserving_ofLp (Fin 2)
      have h2 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _) volume volume :=
        MeasureTheory.volume_preserving_finTwoArrow ℝ
      have hcomp := h2.comp h1
      have hfun : (⇑(@MeasurableEquiv.finTwoArrow ℝ _) ∘ @WithLp.ofLp 2 (Fin 2 → ℝ)) = f := by
        funext P; rfl
      rwa [hfun] at hcomp
    set A₀ : Set (ℝ × ℝ) := f '' K
    have hA₀_compact : IsCompact A₀ := hK_compact.image hf_cont
    have hA₀_diam : ∀ p ∈ A₀, ∀ q ∈ A₀, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1 := by
      rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
      have hle : dist P Q ≤ 1 := hK_diam P hP Q hQ
      have hsq : dist P Q ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := P) (y := Q)]
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at hsq
      simpa [f, Real.dist_eq] using hsq
    have hvol_K_A₀ : volume K = volume A₀ := by
      have hpre : f ⁻¹' A₀ = K := by
        ext P
        constructor
        · rintro ⟨Q, hQ, hfeq⟩
          have : Q = P := by rw [← hgf Q, ← hgf P, hfeq]
          rwa [← this]
        · intro hP; exact ⟨P, hP, rfl⟩
      rw [← hpre]
      exact hf_mp.measure_preimage hA₀_compact.measurableSet.nullMeasurableSet
    set A₁ : Set (ℝ × ℝ) := steinerY A₀
    have hA₁_compact : IsCompact A₁ := steinerY_isCompact hA₀_compact hA₀_diam
    have hA₁_diam : ∀ p ∈ A₁, ∀ q ∈ A₁, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1 :=
      steinerY_diam hA₀_diam
    have hvol_01 : volume A₀ ≤ volume A₁ := volume_le_steinerY hA₀_compact hA₀_diam
    set A₁' : Set (ℝ × ℝ) := Prod.swap ⁻¹' A₁
    have hA₁'_compact : IsCompact A₁' := by
      have : Prod.swap ⁻¹' A₁ = Prod.swap '' A₁ := by
        ext ⟨x, y⟩; simp [Set.mem_image]
      dsimp only [A₁']
      rw [this]
      exact hA₁_compact.image continuous_swap
    have hA₁'_diam : ∀ p ∈ A₁', ∀ q ∈ A₁', (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1 := by
      intro p hp q hq
      have h := hA₁_diam p.swap hp q.swap hq
      dsimp only [Prod.swap] at h
      linarith
    set A₂' : Set (ℝ × ℝ) := steinerY A₁'
    have hA₂'_compact : IsCompact A₂' := steinerY_isCompact hA₁'_compact hA₁'_diam
    have hA₂'_diam : ∀ p ∈ A₂', ∀ q ∈ A₂', (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1 :=
      steinerY_diam hA₁'_diam
    have hvol_12' : volume A₁' ≤ volume A₂' := volume_le_steinerY hA₁'_compact hA₁'_diam
    set A₂ : Set (ℝ × ℝ) := Prod.swap ⁻¹' A₂'
    have hA₂_meas : MeasurableSet A₂ := hA₂'_compact.measurableSet.preimage measurable_swap
    have hswap_mp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume :=
      Measure.measurePreserving_swap
    have hvol_1_1' : volume A₁' = volume A₁ :=
      hswap_mp.measure_preimage hA₁_compact.measurableSet.nullMeasurableSet
    have hvol_2_2' : volume A₂ = volume A₂' :=
      hswap_mp.measure_preimage hA₂'_compact.measurableSet.nullMeasurableSet
    have hA₂_diam : ∀ p ∈ A₂, ∀ q ∈ A₂, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ 1 := by
      intro p hp q hq
      have h := hA₂'_diam p.swap hp q.swap hq
      dsimp only [Prod.swap] at h
      linarith
    have hA₂_neg : ∀ x y : ℝ, (x, y) ∈ A₂ → (-x, -y) ∈ A₂ := by
      intro x y hxy
      rcases hxy with ⟨x₁, x₂, h1, h2, hx⟩
      have h1' : (x₁, -y) ∈ A₁ := steinerY_symm h1
      have h2' : (x₂, -y) ∈ A₁ := steinerY_symm h2
      refine ⟨x₁, x₂, h1', h2', ?_⟩
      simpa [abs_neg] using hx
    have hsub_ball : f ⁻¹' A₂ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
      intro P hP
      have hneg : (-P 0, -P 1) ∈ A₂ := hA₂_neg (P 0) (P 1) hP
      have hd2 := hA₂_diam (P 0, P 1) hP (-P 0, -P 1) hneg
      have hsq : P 0 ^ 2 + P 1 ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hsq' : Real.sqrt (‖P 0‖ ^ 2 + ‖P 1‖ ^ 2) ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) := by
        apply Real.sqrt_le_sqrt
        simpa [Real.norm_eq_abs, sq_abs] using hsq
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hsq'
    have hvol_le : volume R ≤ ENNReal.ofReal (Real.pi / 4) := by
      calc volume R
          ≤ volume K := measure_mono subset_closure
        _ = volume A₀ := hvol_K_A₀
        _ ≤ volume A₁ := hvol_01
        _ = volume A₁' := hvol_1_1'.symm
        _ ≤ volume A₂' := hvol_12'
        _ = volume A₂ := hvol_2_2'.symm
        _ = volume (f ⁻¹' A₂) := (hf_mp.measure_preimage hA₂_meas.nullMeasurableSet).symm
        _ ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := measure_mono hsub_ball
        _ = ENNReal.ofReal (1 / 2 : ℝ) ^ 2 * ENNReal.ofReal Real.pi :=
            EuclideanSpace.volume_closedBall_fin_two 0 (1 / 2)
        _ = ENNReal.ofReal (Real.pi / 4) := by
            rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal
  · rw [Set.not_nonempty_iff_eq_empty.mp hR, measure_empty, ENNReal.toReal_zero]
    positivity
