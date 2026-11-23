import Statement170

/-! # Job 170: 158 S2 + restriction + S3 glue, with 158 S1 (cutoff H¹ bound) as the explicit bridge `CutoffS1`

`CutoffS1 ρ` is the Lean form of 158 PROOF S1+S2 (cutoff χ, u = χv/C_T): NOT proved here (first failing step). -/

set_option autoImplicit false
noncomputable section
namespace KWEnergyRestrict170

open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy KWCSliceJets
open KWRegularityImports KWE3JetCarrier121 KWE3RestrictK147 KWE3RestrictK147Rev
open MeasureTheory Set Filter Metric

/-- The 24 literal slot coefficients of `v` as a `SlotValue` field (the right side of `restrictKE_spec`). -/
def slotField (v : SliceCorrection) (z : SpatialPoint) : SlotValue :=
  (WithLp.equiv 2 (Slot → ℝ)).symm (fun i => sliceCoefficient v z i)

/-- **Bridge (158 S1+S2)**: a constant `C > 0` and, for each core field, a C_c^∞(U) field `w = χv/C` with
`h1EnergyOn U w ≤ ‖coreElement v hv‖²` and `C • w = v` on `K ∩ X`.  Mentions only pinned objects. -/
def CutoffS1 (ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (v : SliceCorrection) (hv : SliceCore v), ∃ w : SpatialPoint → SlotValue,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w ∧ HasCompactSupport w ∧ tsupport w ⊆ Uset ρ ∧
    h1EnergyOn (Uset ρ) w ≤ ‖coreElement v hv‖ ^ 2 ∧
    ∀ z ∈ KsetE ρ ∩ spatialH, C • w z = slotField v z

theorem KsetE_inter_sub_Uset (ρ : ℝ) : KsetE ρ ∩ spatialH ⊆ Uset ρ := by
  rintro z ⟨hz, hH⟩
  exact ⟨show Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) < 2 * ρ + 2 from lt_of_le_of_lt hz (by linarith), hH⟩

theorem measure_le (ρ : ℝ) : spatialMeasure.restrict (KsetE ρ) ≤ volume.restrict (Uset ρ) := by
  rw [restrictKE_measure]
  exact Measure.restrict_mono (KsetE_inter_sub_Uset ρ) le_rfl

/-- Restriction `L²(U) → L²(K ∩ X)` (as a function). -/
def restrictU (ρ : ℝ) (f : Lp SlotValue 2 (volume.restrict (Uset ρ))) :
    Lp SlotValue 2 (spatialMeasure.restrict (KsetE ρ)) :=
  ((Lp.memLp f).mono_measure (measure_le ρ)).toLp f

theorem restrictU_ae (ρ : ℝ) (f : Lp SlotValue 2 (volume.restrict (Uset ρ))) :
    (restrictU ρ f : SpatialPoint → SlotValue) =ᵐ[spatialMeasure.restrict (KsetE ρ)] f :=
  ((Lp.memLp f).mono_measure (measure_le ρ)).coeFn_toLp

theorem restrictU_lipschitz (ρ : ℝ) : LipschitzWith 1 (restrictU ρ) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [NNReal.coe_one, one_mul, Lp.dist_def, Lp.dist_def]
  have he : (⇑(restrictU ρ f) - ⇑(restrictU ρ g)) =ᵐ[spatialMeasure.restrict (KsetE ρ)] (⇑f - ⇑g) := by
    filter_upwards [restrictU_ae ρ f, restrictU_ae ρ g] with z h1 h2
    simp [h1, h2]
  rw [eLpNorm_congr_ae he]
  have hfin : eLpNorm (⇑f - ⇑g) 2 (volume.restrict (Uset ρ)) ≠ ⊤ := by
    rw [← eLpNorm_congr_ae (Lp.coeFn_sub f g)]; exact Lp.eLpNorm_ne_top _
  exact ENNReal.toReal_mono hfin (eLpNorm_mono_measure _ (measure_le ρ))

/-- **Core step from the bridge** (158 S2 + restriction + scaling): `HRK ρ ∧ CutoffS1 ρ` ⇒ core image totally bounded. -/
theorem coreImage_totallyBounded (ρ : ℝ) (hρ : 0 ≤ ρ) (hRK : HRK ρ) (hS1 : CutoffS1 ρ) :
    TotallyBounded (coreImage ρ hρ) := by
  obtain ⟨C, hC, hS⟩ := hS1
  have huc : UniformContinuous (fun f => C • restrictU ρ f) :=
    (uniformContinuous_const_smul C).comp (restrictU_lipschitz ρ).uniformContinuous
  refine (hRK.image huc).subset ?_
  rintro _ ⟨X, ⟨hXb, ⟨⟨v, hv⟩, rfl⟩⟩, rfl⟩
  obtain ⟨w, hw, hcs, hts, hen, hK⟩ := hS v hv
  have hmem : MemLp w 2 (volume.restrict (Uset ρ)) := hw.continuous.memLp_of_hasCompactSupport hcs
  refine ⟨hmem.toLp w, ⟨w, hw, hcs, hts, ?_, hmem.coeFn_toLp⟩, ?_⟩
  · have : ‖coreElement v hv‖ < 1 := by simpa using hXb
    nlinarith [norm_nonneg (coreElement v hv)]
  · apply Lp.ext
    have hmeas : MeasurableSet (KsetE ρ ∩ spatialH) :=
      (KsetE_measurable ρ).inter (measurableSet_lt measurable_const (measurable_pi_apply 2))
    have hin : ∀ᵐ z ∂(spatialMeasure.restrict (KsetE ρ)), z ∈ KsetE ρ ∩ spatialH := by
      rw [restrictKE_measure]; exact ae_restrict_mem hmeas
    filter_upwards [Lp.coeFn_smul C (restrictU ρ (hmem.toLp w)), restrictU_ae ρ (hmem.toLp w),
      ae_mono (measure_le ρ) hmem.coeFn_toLp, (restrictKE_spec ρ hρ).1 v hv, hin]
      with z h1 h2 h3 h4 h5
    rw [h1, Pi.smul_apply, h2, h3, hK z h5]
    exact h4.symm

/-- **Conditional primary**: `HRK ρ` together with the bridge `CutoffS1 ρ` gives the compactness. -/
theorem restrictKE_compact_of_bridge (ρ : ℝ) (hρ : 0 ≤ ρ) (hRK : HRK ρ) (hS1 : CutoffS1 ρ) :
    IsCompactOperator (restrictKE ρ hρ) :=
  compact_of_coreImage_totallyBounded ρ hρ (coreImage_totallyBounded ρ hρ hRK hS1)

end KWEnergyRestrict170

#print axioms KWEnergyRestrict170.restrictU_lipschitz
#print axioms KWEnergyRestrict170.coreImage_totallyBounded
#print axioms KWEnergyRestrict170.restrictKE_compact_of_bridge
