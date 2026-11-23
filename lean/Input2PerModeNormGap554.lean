import Input2ProfileNorm499
import Input2HtypeLiteral521

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal

namespace Input2PerModeNormGap554

/-- The `L²` norm squared is the real part of the lintegral of the squared extended norm. -/
theorem lp_two_norm_sq {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    (f : Lp E 2 μ) : ‖f‖ ^ 2 = (∫⁻ n, ‖f n‖ₑ ^ 2 ∂μ).toReal := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2, ENNReal.rpow_two]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

/-- For an a.e. strongly measurable square norm, the lintegral of `‖v‖ₑ²` has real part the
Bochner integral of `‖v‖²` (no finiteness needed: both sides vanish together otherwise). -/
theorem lintegral_sq_toReal {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (v : α → E) (hmeas : AEStronglyMeasurable (fun b => ‖v b‖ ^ 2) μ) :
    (∫⁻ b, ‖v b‖ₑ ^ 2 ∂μ).toReal = ∫ b, ‖v b‖ ^ 2 ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hmeas]
  have hint : ∫⁻ b, ‖v b‖ₑ ^ 2 ∂μ = ∫⁻ b, ENNReal.ofReal (‖v b‖ ^ 2) ∂μ :=
    lintegral_congr fun b => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  rw [hint]

/-- The literal chart `(b, θ) ↦ (√(1-b²) cos θ, √(1-b²) sin θ, b)` is continuous. -/
theorem chart_continuous : Continuous (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]) := by
  apply (PiLp.continuous_equiv_symm 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

/-- The twisted chart field `p ↦ phase k p.2 • W (-p.2) (Xt (Q p))` is strongly measurable for a
continuous `Q`, continuous `W` and strongly measurable `Xt`. -/
theorem twisted_stronglyMeasurable
    (W : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 8 × Fin 3)) (hWc : Continuous W) (k : ℤ)
    (Xt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 8 × Fin 3)) (hXt : StronglyMeasurable Xt)
    (Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hQc : Continuous Q) :
    StronglyMeasurable (fun p : ℝ × ℝ => CirclePairing1416.phase k p.2 • W (-p.2) (Xt (Q p))) := by
  have hph : Continuous (fun s : ℝ => CirclePairing1416.phase k s) := by
    show Continuous (fun s : ℝ => Complex.exp ((k : ℂ) * (s : ℂ) * Complex.I))
    exact Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hF : Continuous (fun q : ℝ × EuclideanSpace ℂ (Fin 8 × Fin 3) => CirclePairing1416.phase k q.1 • W (-q.1) q.2) :=
    (hph.comp continuous_fst).smul
      ((hWc.comp (continuous_neg.comp continuous_fst)).clm_apply continuous_snd)
  have hXQ : StronglyMeasurable (fun p : ℝ × ℝ => Xt (Q p)) := hXt.comp_measurable hQc.measurable
  have hpair : StronglyMeasurable (fun p : ℝ × ℝ => (p.2, Xt (Q p))) :=
    continuous_snd.stronglyMeasurable.prodMk hXQ
  have h := hF.comp_stronglyMeasurable hpair
  exact h

/-- One class: a pointwise twisted chart profile `v` of the ambient representative gives
`‖x‖² = 2π ∫_{(0,1)} ‖v‖²` (from `profile_norm_lintegral` and `rec_of_pointwise`). -/
theorem norm_sq_eq_profile
    (hmap : Measure.map (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) =
    Measure.map (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (W : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hWc : Continuous W)
    (hWn : ∀ (s : ℝ) (z : EuclideanSpace ℂ (Fin 8 × Fin 3)), ‖W s z‖ = ‖z‖)
    (k : ℤ)
    (x : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (Xt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hXt : StronglyMeasurable Xt)
    (hXtx : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Xt (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}] ⇑x)
    (v : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hv : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      CirclePairing1416.phase k θ • W (-θ) (Xt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) = v b) :
    ‖x‖ ^ 2 = 2 * Real.pi * ∫ b in Set.Ioo (0 : ℝ) 1, ‖v b‖ ^ 2 := by
  have hHm0 := twisted_stronglyMeasurable W hWc k Xt hXt _ chart_continuous
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ × ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3), H = fun p =>
      CirclePairing1416.phase k p.2 • W (-p.2) (Xt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])) :=
    ⟨_, rfl⟩
  have hHm : StronglyMeasurable H := by
    rw [hHdef]
    exact hHm0
  have hH : ∀ p : ℝ × ℝ, H p = CirclePairing1416.phase k p.2 • W (-p.2)
      (Xt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])) :=
    fun p => by subst hHdef; rfl
  have hpt : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ, H (b, θ) = v b := fun b hb θ => by
    rw [hH]; exact hv b hb θ
  have hlin := Input2ProfileNorm499.profile_norm_lintegral hmap W hWn k x Xt hXt hXtx H hHm hH v
    (Input2HtypeLiteral521.rec_of_pointwise H v hpt)
  have hg : StronglyMeasurable (fun b : ℝ => H (b, 0)) :=
    hHm.comp_measurable (measurable_id.prodMk measurable_const)
  have hae : (fun b : ℝ => ‖v b‖ ^ 2) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)]
      (fun b : ℝ => ‖H (b, 0)‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with b hb
    rw [hpt b hb 0]
  have hmeas : AEStronglyMeasurable (fun b : ℝ => ‖v b‖ ^ 2)
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) :=
    (hg.norm.measurable.pow_const 2).aestronglyMeasurable.congr hae.symm
  rw [lp_two_norm_sq, hlin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    lintegral_sq_toReal v hmeas]

theorem profile_norm_gap
    (hmap : Measure.map (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) =
    Measure.map (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (W : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hWc : Continuous W)
    (hWn : ∀ (s : ℝ) (z : EuclideanSpace ℂ (Fin 8 × Fin 3)), ‖W s z‖ = ‖z‖)
    (k : ℤ)
    (x y : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (Xt Yt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hXt : StronglyMeasurable Xt) (hYt : StronglyMeasurable Yt)
    (hXtx : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Xt (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}] ⇑x)
    (hYty : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Yt (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}] ⇑y)
    (v Lv : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hv : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      CirclePairing1416.phase k θ • W (-θ) (Xt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) = v b)
    (hLv : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      CirclePairing1416.phase k θ • W (-θ) (Yt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) = Lv b)
    (hPM : (9 / 16 : ℝ) * (∫ b in Set.Ioo (0 : ℝ) 1, ‖v b‖ ^ 2) ≤
      ∫ b in Set.Ioo (0 : ℝ) 1, ‖Lv b‖ ^ 2) :
    (3 / 4 : ℝ) * ‖x‖ ≤ ‖y‖ := by
  have hx := norm_sq_eq_profile hmap W hWc hWn k x Xt hXt hXtx v hv
  have hy := norm_sq_eq_profile hmap W hWc hWn k y Yt hYt hYty Lv hLv
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h2 := mul_le_mul_of_nonneg_left hPM hpi
  have hsq : ((3 / 4 : ℝ) * ‖x‖) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [mul_pow, hx, hy]
    nlinarith [h2]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg y)).1 hsq

end Input2PerModeNormGap554
