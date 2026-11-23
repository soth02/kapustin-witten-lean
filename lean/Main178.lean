import Cutoff178

/-! # Job 178: `CutoffS1 ρ` (Core170:21-25, unchanged) proved for every ρ ≥ 0, hence `Primary170`

w = C⁻¹ • (χ · v), C² = M = (1+6L²)(2ρ+2)² + 2, L = sup ‖Dχ‖.  Pointwise on U:
|w|² + |∇w|² ≤ C⁻²((1+6L²)|v|² + 2|∇v|²) ≤ C⁻² M (|v/z₂|² + |∇v|²) = spatialDensity v, using 0 < z₂ < 2ρ+2. -/

set_option autoImplicit false
noncomputable section
namespace KWEnergyCutoff178

open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy KWCSliceJets
open KWRegularityImports KWE3JetCarrier121 KWE3RestrictK147 KWE3RestrictK147Rev KWEnergyRestrict170
open MeasureTheory Set Filter Metric

/-- Per-slot pointwise algebra. -/
theorem slot_bound (c χ f h z2 R L : ℝ) (d g : Fin 3 → ℝ) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (hg : ∀ a, |g a| ≤ L) (hf : f = h * z2) (hz : 0 < z2) (hzR : z2 < R)
    (hc1 : c ^ 2 * ((1 + 6 * L ^ 2) * R ^ 2) ≤ 1) (hc2 : 2 * c ^ 2 ≤ 1) :
    (c * (χ * f)) ^ 2 + ∑ a, (c * (χ * d a + f * g a)) ^ 2 ≤ h ^ 2 + ∑ a, d a ^ 2 := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hg 0)
  have hχ2 : χ ^ 2 ≤ 1 := by nlinarith
  have hg2 : ∀ a, g a ^ 2 ≤ L ^ 2 := fun a => by
    have h1 := hg a
    have h2 : g a ^ 2 = |g a| ^ 2 := (sq_abs _).symm
    rw [h2]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hf2 : f ^ 2 ≤ R ^ 2 * h ^ 2 := by
    rw [hf]
    have : z2 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hz.le hzR.le 2
    nlinarith [sq_nonneg h]
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hterm : ∀ a, (χ * d a + f * g a) ^ 2 ≤ 2 * d a ^ 2 + 2 * L ^ 2 * f ^ 2 := fun a => by
    have e1 : (χ * d a) ^ 2 ≤ d a ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (d a)]
    have e2 : (f * g a) ^ 2 ≤ L ^ 2 * f ^ 2 := by
      rw [mul_pow]; nlinarith [hg2 a, sq_nonneg f]
    nlinarith [sq_nonneg (χ * d a - f * g a)]
  have hsum : ∑ a, (c * (χ * d a + f * g a)) ^ 2 ≤ ∑ a, c ^ 2 * (2 * d a ^ 2 + 2 * L ^ 2 * f ^ 2) :=
    Finset.sum_le_sum fun a _ => by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hterm a) hc0
  have h1 : (c * (χ * f)) ^ 2 ≤ c ^ 2 * f ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg f]) hc0
  have t1 : c ^ 2 * (1 + 6 * L ^ 2) * f ^ 2 ≤ c ^ 2 * (1 + 6 * L ^ 2) * (R ^ 2 * h ^ 2) :=
    mul_le_mul_of_nonneg_left hf2 (by positivity)
  have t2 : c ^ 2 * ((1 + 6 * L ^ 2) * R ^ 2) * h ^ 2 ≤ h ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg h) hc1
  have t3 : ∀ a, 2 * c ^ 2 * d a ^ 2 ≤ d a ^ 2 := fun a => mul_le_of_le_one_left (sq_nonneg _) hc2
  simp only [Fin.sum_univ_three] at hsum ⊢
  nlinarith [t3 0, t3 1, t3 2]

theorem spatialCoordinateVector_norm_le (a : Fin 3) : ‖spatialCoordinateVector a‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    by_cases h : j = a
    · subst h; simp [spatialCoordinateVector]
    · simp [spatialCoordinateVector, Pi.single_apply, h]

/-- `spatialDensity` as Hardy part plus gradient part, through the literal 96-coefficient jet. -/
theorem spatialDensity_split (v : SliceCorrection) (z : SpatialPoint) :
    spatialDensity v z = ∑ i : Slot, (sliceCoefficient v z i / z 2) ^ 2 +
      ∑ a : Fin 3, ∑ i : Slot, (spatialCoordDeriv (fun q => sliceCoefficient v q i) z a) ^ 2 := by
  rw [← sliceEnergyJet_norm_sq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [sliceEnergyJet_hardy, sliceEnergyJet_derivative]

theorem density_integrable (v : SliceCorrection) (hv : SliceCore v) :
    Integrable (fun z => spatialDensity v z) spatialMeasure := by
  have h := (Lp.memLp (coreElement v hv : SliceJetL2)).norm.integrable_sq
  refine h.congr ?_
  filter_upwards [coreElement_represents v hv] with z hz
  simp only [hz, sliceEnergyJet_norm_sq]

theorem Uset_measurable (ρ : ℝ) : MeasurableSet (Uset ρ) :=
  (measurableSet_lt (Continuous.measurable (by fun_prop)) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_pi_apply 2))

/-- The cutoff field for fixed constants. -/
def cutField (ρ C : ℝ) (v : SliceCorrection) (z : SpatialPoint) : SlotValue :=
  (WithLp.equiv 2 (Slot → ℝ)).symm (fun i => C⁻¹ * (cutoff ρ z * sliceCoefficient v z i))

theorem cutField_apply (ρ C : ℝ) (v : SliceCorrection) (z : SpatialPoint) (i : Slot) :
    cutField ρ C v z i = C⁻¹ * (cutoff ρ z * sliceCoefficient v z i) := rfl

theorem cutoffS1_of_const (ρ : ℝ) (hρ : 0 ≤ ρ) (L : ℝ) (hL : ∀ z, ‖fderiv ℝ (cutoff ρ) z‖ ≤ L)
    (C : ℝ) (hC : 0 < C) (hCM : C ^ 2 = (1 + 6 * L ^ 2) * (2 * ρ + 2) ^ 2 + 2)
    (v : SliceCorrection) (hv : SliceCore v) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutField ρ C v) ∧ HasCompactSupport (cutField ρ C v) ∧
    tsupport (cutField ρ C v) ⊆ Uset ρ ∧
    h1EnergyOn (Uset ρ) (cutField ρ C v) ≤ ‖coreElement v hv‖ ^ 2 ∧
    ∀ z ∈ KsetE ρ ∩ spatialH, C • cutField ρ C v z = slotField v z := by
  have hfc := fun i => sliceCoefficient_core v hv i
  have hwc : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q => C⁻¹ * (cutoff ρ q * sliceCoefficient v q i)) :=
    fun i => contDiff_const.mul ((contDiff_cutoff ρ).mul (hfc i).1)
  have hsuppχ : Function.support (cutField ρ C v) ⊆ Function.support (cutoff ρ) := by
    intro z hz h0
    apply hz
    ext i
    simp [cutField_apply, h0]
  have hsuppf : Function.support (cutField ρ C v) ⊆
      ⋃ i : Slot, tsupport (fun q => sliceCoefficient v q i) := by
    intro z hz
    by_contra hn
    apply hz
    ext i
    have : sliceCoefficient v z i = 0 := by
      by_contra hi
      exact hn (mem_iUnion.2 ⟨i, subset_tsupport _ hi⟩)
    simp [cutField_apply, this]
  refine ⟨(contDiff_piLp 2).2 (fun i => hwc i), (hasCompactSupport_cutoff ρ hρ).mono hsuppχ, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨tsupport_cutoff_sub ρ hρ (closure_mono hsuppχ hz), ?_⟩
    have h := closure_minimal hsuppf (isClosed_iUnion_of_finite fun i => isClosed_tsupport _) hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact (hfc i).2.2 hi
  · -- energy
    have hM2 : 2 ≤ C ^ 2 := by rw [hCM]; nlinarith [sq_nonneg L, sq_nonneg (2 * ρ + 2)]
    have hMR : (1 + 6 * L ^ 2) * (2 * ρ + 2) ^ 2 ≤ C ^ 2 := by rw [hCM]; linarith
    have hc2M : C⁻¹ ^ 2 * C ^ 2 = 1 := by
      rw [inv_pow]; exact inv_mul_cancel₀ (pow_ne_zero 2 hC.ne')
    have hc1 : C⁻¹ ^ 2 * ((1 + 6 * L ^ 2) * (2 * ρ + 2) ^ 2) ≤ 1 := by
      calc C⁻¹ ^ 2 * ((1 + 6 * L ^ 2) * (2 * ρ + 2) ^ 2) ≤ C⁻¹ ^ 2 * C ^ 2 :=
            mul_le_mul_of_nonneg_left hMR (sq_nonneg _)
        _ = 1 := hc2M
    have hc2 : 2 * C⁻¹ ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hM2 (sq_nonneg C⁻¹); linarith
    rw [coreElement_norm_sq]
    unfold h1EnergyOn
    have hD := density_integrable v hv
    have hpt : ∀ z ∈ Uset ρ, (‖cutField ρ C v z‖ ^ 2 + ∑ a : Fin 3, ∑ i : Slot,
        (spatialCoordDeriv (fun q => cutField ρ C v q i) z a) ^ 2) ≤ spatialDensity v z := by
      intro z hz
      have hz2 : 0 < z 2 := hz.2
      have hzR : z 2 < 2 * ρ + 2 := by
        have h1 : sq3 z < (2 * ρ + 2) ^ 2 := (Real.sqrt_lt' (by linarith)).1 hz.1
        have h2 : z 2 ^ 2 ≤ sq3 z := by unfold sq3; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
        nlinarith
      have hderiv : ∀ (a : Fin 3) (i : Slot),
          spatialCoordDeriv (fun q => cutField ρ C v q i) z a =
            C⁻¹ * (cutoff ρ z * spatialCoordDeriv (fun q => sliceCoefficient v q i) z a +
              sliceCoefficient v z i * fderiv ℝ (cutoff ρ) z (spatialCoordinateVector a)) := by
        intro a i
        show spatialCoordDeriv (fun q => C⁻¹ * (cutoff ρ q * sliceCoefficient v q i)) z a = _
        rw [congrFun (spatial_coord_eq_fderiv _ (hwc i) a) z,
          congrFun (spatial_coord_eq_fderiv _ (hfc i).1 a) z]
        have hdχ : DifferentiableAt ℝ (cutoff ρ) z := (contDiff_cutoff ρ).differentiable (by simp) z
        have hdf : DifferentiableAt ℝ (fun q => sliceCoefficient v q i) z :=
          (hfc i).1.differentiable (by simp) z
        rw [fderiv_const_mul (hdχ.mul hdf), fderiv_mul hdχ hdf]
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
      have hg : ∀ a : Fin 3, |fderiv ℝ (cutoff ρ) z (spatialCoordinateVector a)| ≤ L := fun a => by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (spatialCoordinateVector_norm_le a)).trans (hL z))
      have hnorm : ‖cutField ρ C v z‖ ^ 2 = ∑ i : Slot, (C⁻¹ * (cutoff ρ z * sliceCoefficient v z i)) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
        simp only [Real.norm_eq_abs, sq_abs, cutField_apply]
      rw [hnorm, spatialDensity_split]
      simp only [hderiv]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))),
        Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))), ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      exact slot_bound C⁻¹ (cutoff ρ z) (sliceCoefficient v z i) (sliceCoefficient v z i / z 2) (z 2)
        (2 * ρ + 2) L (fun a => spatialCoordDeriv (fun q => sliceCoefficient v q i) z a)
        (fun a => fderiv ℝ (cutoff ρ) z (spatialCoordinateVector a))
        (cutoff_nonneg ρ z) (cutoff_le_one ρ z) hg (div_mul_cancel₀ _ hz2.ne').symm hz2 hzR hc1 hc2
    have hUH : Uset ρ ⊆ spatialH := inter_subset_right
    calc ∫ z in Uset ρ, (‖cutField ρ C v z‖ ^ 2 + ∑ a : Fin 3, ∑ i : Slot,
          (spatialCoordDeriv (fun q => cutField ρ C v q i) z a) ^ 2)
        ≤ ∫ z in Uset ρ, spatialDensity v z := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) ?_ ?_
          · exact hD.mono_measure (Measure.restrict_mono hUH le_rfl)
          · exact (ae_restrict_iff' (Uset_measurable ρ)).2 (Eventually.of_forall hpt)
      _ ≤ ∫ z in spatialH, spatialDensity v z := by
          refine setIntegral_mono_set hD ?_ (Eventually.of_forall hUH)
          refine (ae_restrict_iff' (measurableSet_lt measurable_const (measurable_pi_apply 2))).2
            (Eventually.of_forall fun z hz => ?_)
          rw [spatialDensity_split]; positivity
      _ = ∫ z, spatialDensity v z ∂spatialMeasure := rfl
  · intro z hz
    ext i
    rw [PiLp.smul_apply, cutField_apply, cutoff_eq_one ρ hρ z hz.1, one_mul]
    show C * (C⁻¹ * sliceCoefficient v z i) = sliceCoefficient v z i
    field_simp

/-- **Leaf**: the bridge `CutoffS1 ρ` of Core170:21-25 holds for every ρ ≥ 0. -/
theorem cutoffS1_holds (ρ : ℝ) (hρ : 0 ≤ ρ) : CutoffS1 ρ := by
  obtain ⟨L, hL0, hL⟩ := cutoff_fderiv_bound ρ hρ
  have hM : 0 < (1 + 6 * L ^ 2) * (2 * ρ + 2) ^ 2 + 2 := by positivity
  refine ⟨Real.sqrt ((1 + 6 * L ^ 2) * (2 * ρ + 2) ^ 2 + 2), Real.sqrt_pos.2 hM, fun v hv => ?_⟩
  exact ⟨_, cutoffS1_of_const ρ hρ L hL _ (Real.sqrt_pos.2 hM) (Real.sq_sqrt hM.le) v hv⟩

/-- **Card target** (Statement170 `Primary170`): compactness of `restrictKE ρ hρ` from `HRK ρ` alone. -/
theorem primary178 : Primary170 :=
  fun ρ hρ hRK => restrictKE_compact_of_bridge ρ hρ hRK (cutoffS1_holds ρ hρ)

end KWEnergyCutoff178

#print axioms KWEnergyCutoff178.slot_bound
#print axioms KWEnergyCutoff178.cutoffS1_of_const
#print axioms KWEnergyCutoff178.cutoffS1_holds
#print axioms KWEnergyCutoff178.primary178
