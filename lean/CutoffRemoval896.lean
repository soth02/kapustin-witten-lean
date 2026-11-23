import KerRealTypeICompactGreenCompletion893
import KerRealSeamA1A4743
import KerRealTraceEnergy776
set_option autoImplicit false
noncomputable section
namespace KerRealOriginalE3TypeIZero896
open KWJoinObjects796 KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open KerRealSeamA1A4743 KerRealTypeICompactGreenCompletion893 KerRealTraceEnergy776
open scoped ContDiff ENNReal Topology RealInnerProductSpace

theorem value_smooth (v : SliceCorrection)
    (hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (value v) spatialH := by
  exact (contDiffOn_piLp (2 : ENNReal)).mpr (coefficient_smooth v hv)

theorem decode_value (v : SliceCorrection) : decode (value v) = v := by
  apply Prod.ext <;> funext z i k <;> rfl

theorem proj0_norm_sq_le (x : FieldValue) : ‖projValue 0 x‖^2 ≤ ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  rintro ⟨t,i,k⟩ _
  rw [KerRealTypeIPreparation858.proj0_apply]
  split_ifs <;> simp [sq_nonneg]

theorem vertical_nonneg (f : Field) (z : SpatialPoint) : 0 ≤ verticalDensityI f z :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem vertical_smooth (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (verticalDensityI f) spatialH := by
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.pow
  apply CompactCurrentCalculus890.coord_smooth
  exact hf.inner ℝ contDiffOn_const

theorem vertical_le_density (v : SliceCorrection) (z : SpatialPoint) :
    verticalDensityI (value v) z ≤ 6 * KWA3SliceEnergy.spatialDensity v z := by
  have hb (i : KWRegularityImports.Slot) :
      (spatialCoordDeriv (fun q => value v q i) z 2)^2 ≤
        KWA3SliceEnergy.spatialDensity v z := by
    have h := slot_energy_le v z i 2
    change (spatialCoordDeriv (fun q => sliceCoefficient v q i) z 2)^2 ≤ _
    nlinarith only [h, sq_nonneg (sliceCoefficient v z i / z 2)]
  have hk (k : Fin 6) : (spatialCoordDeriv (co 0 k.val (value v)) z 2)^2 ≤
      KWA3SliceEnergy.spatialDensity v z := by
    rw [congrFun (co_table (value v)) k]
    fin_cases k
    · simpa only [Matrix.cons_val_zero] using hb (0,(0,0))
    · simpa only [Matrix.cons_val_succ,
        Matrix.cons_val_zero] using hb (0,(0,1))
    · simpa only [Matrix.cons_val_succ,
        Matrix.cons_val_zero] using hb (0,(0,2))
    · simpa only [Matrix.cons_val_succ,
        Matrix.cons_val_zero] using hb (1,(3,0))
    · simpa only [Matrix.cons_val_succ,
        Matrix.cons_val_zero] using hb (1,(3,1))
    · simpa only [Matrix.cons_val_succ,
        Matrix.cons_val_zero] using hb (1,(3,2))
  calc
    _ ≤ ∑ _k : Fin 6, KWA3SliceEnergy.spatialDensity v z :=
      Finset.sum_le_sum (fun k _ => hk k)
    _ = _ := by simp

theorem vertical_integrable (v : SliceCorrection)
    (hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH)
    (he : Integrable (fun z => KWA3SliceEnergy.spatialDensity v z) spatialMeasure) :
    Integrable (verticalDensityI (value v)) spatialMeasure := by
  apply (he.const_mul 6).mono'
  · exact (vertical_smooth _ (value_smooth v hv)).continuousOn.aestronglyMeasurable
      KerRealNestedOperatorCompletion880.spatialH_open.measurableSet
  · exact Eventually.of_forall (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (vertical_nonneg _ z)]
      exact vertical_le_density v z)

theorem canonical_full_error_integrable (X : E3) (n : ℕ) :
    Integrable (fun z => (∑ j : Fin 3, (spatialCoordDeriv (cutoff n) z j)^2) *
      ‖realize X z‖^2) spatialMeasure := by
  obtain ⟨M,hM⟩ := cutoff_multiplier_bound
  have hi := hardy_density_integrable X
  have hm := (cutoff_multiplier_continuous n).aestronglyMeasurable.mul hi.aestronglyMeasurable
  have hp : Integrable (fun z => cutoffMultiplier (cutoff n) z *
      ‖hardyPart (X : SliceJetL2) z‖^2) spatialMeasure := by
    apply (hi.const_mul M).mono' hm
    filter_upwards [ae_restrict_mem
      KerRealNestedOperatorCompletion880.spatialH_open.measurableSet] with z hz
    simpa only [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_pow, abs_norm] using
      mul_le_mul_of_nonneg_right (hM n z hz)
        (sq_nonneg ‖hardyPart (X : SliceJetL2) z‖)
  simpa only [cutoff_integrand_eq] using hp

theorem canonical_full_error_tendsto (X : E3) :
    Tendsto (fun n : ℕ => ∫ z,
      (∑ j : Fin 3, (spatialCoordDeriv (cutoff n) z j)^2) * ‖realize X z‖^2
      ∂spatialMeasure) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := cutoff_multiplier_bound
  apply cutoff_error_tendsto X cutoff M
  · intro n; exact (cutoff_multiplier_continuous n).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem
      KerRealNestedOperatorCompletion880.spatialH_open.measurableSet] with z hz
    exact hM n z hz
  · filter_upwards [ae_restrict_mem
      KerRealNestedOperatorCompletion880.spatialH_open.measurableSet] with z hz
    exact tendsto_const_nhds.congr'
      ((cutoff_multiplier_eventually_zero z hz).mono (fun _ h => h.symm))

theorem vertical_cutoff_tendsto (v : SliceCorrection)
    (hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH)
    (he : Integrable (fun z => KWA3SliceEnergy.spatialDensity v z) spatialMeasure) :
    Tendsto (fun n : ℕ => ∫ z, (cutoff n z)^2 * verticalDensityI (value v) z
      ∂spatialMeasure) atTop (𝓝 (∫ z, verticalDensityI (value v) z ∂spatialMeasure)) := by
  have hV := vertical_integrable v hv he
  apply tendsto_integral_of_dominated_convergence (verticalDensityI (value v))
  · intro n
    exact ((cutoff_smooth n).continuous.pow 2).aestronglyMeasurable.mul hV.aestronglyMeasurable
  · exact hV
  · intro n
    exact Eventually.of_forall (fun z => by
      have hb := cutoff_bounds n z
      have hsqr : (cutoff n z)^2 ≤ 1 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (vertical_nonneg _ z))]
      exact mul_le_of_le_one_left (vertical_nonneg _ z) hsqr)
  · filter_upwards [ae_restrict_mem
      KerRealNestedOperatorCompletion880.spatialH_open.measurableSet] with z hz
    simpa using ((cutoff_tendsto z hz).pow 2).mul_const (verticalDensityI (value v) z)

theorem projected_cutoff_comparison (X : E3) (v : SliceCorrection)
    (hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH)
    (hae : value v =ᵐ[spatialMeasure] realize X) (n : ℕ) :
    (∫ z, cutoffError (cutoff n) (value v) z ∂spatialMeasure) ≤
      ∫ z, (∑ j : Fin 3, (spatialCoordDeriv (cutoff n) z j)^2) *
        ‖realize X z‖^2 ∂spatialMeasure := by
  apply integral_mono_ae
    (cutoff_error_integrable _ (value_smooth v hv) _ (cutoff_smooth n)
      (cutoff_compact n) (cutoff_tsupport n))
    (canonical_full_error_integrable X n)
  filter_upwards [hae] with z hz
  change (∑ j : Fin 3, (spatialCoordDeriv (cutoff n) z j)^2) *
    ‖projValue 0 (value v z)‖^2 ≤ _
  rw [hz]
  exact mul_le_mul_of_nonneg_left (proj0_norm_sq_le _)
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Cutoff removal on the same smooth representative. No pointwise differentiation
of the a.e. representative equality occurs. -/
theorem vertical_zero_of_representative
    (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (X : E3) (v : SliceCorrection)
    (hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH)
    (hae : value v =ᵐ[spatialMeasure] realize X)
    (he : Integrable (fun z => KWA3SliceEnergy.spatialDensity v z) spatialMeasure)
    (hnull : ∀ z ∈ spatialH, Hpt d v z = 0) :
    verticalDensityI (value v) =ᵐ[spatialMeasure] 0 := by
  have hV := vertical_integrable v hv he
  have hupper (n : ℕ) :
      (∫ z, (cutoff n z)^2 * verticalDensityI (value v) z ∂spatialMeasure) ≤
        4 * ∫ z, (∑ j : Fin 3, (spatialCoordDeriv (cutoff n) z j)^2) *
          ‖realize X z‖^2 ∂spatialMeasure := by
    have hn : ∀ z ∈ spatialH, Hpt d (decode (value v)) z = 0 := by
      rw [decode_value]
      exact hnull
    exact (typeI_compact_green796 d hd hs (value v) (value_smooth v hv) hn (cutoff n)
      (cutoff_smooth n) (cutoff_compact n) (cutoff_tsupport n)).trans
      (mul_le_mul_of_nonneg_left (projected_cutoff_comparison X v hv hae n) (by norm_num))
  have hle : (∫ z, verticalDensityI (value v) z ∂spatialMeasure) ≤ 0 := by
    have hh := le_of_tendsto_of_tendsto (vertical_cutoff_tendsto v hv he)
      ((canonical_full_error_tendsto X).const_mul 4) (Eventually.of_forall hupper)
    simpa using hh
  apply (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (vertical_nonneg (value v))) hV).mp
  exact le_antisymm hle (integral_nonneg (vertical_nonneg _))

end KerRealOriginalE3TypeIZero896
