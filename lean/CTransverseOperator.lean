import CSliceMultiplier
import StaticForwardOperator
import ActualScalarSchauder
import A3NormIntegrals

/-! # The bounded transverse forward operator on the slice carrier

The literal 060 `transverse d v z` is exhibited as a **bounded pointwise
coefficient map applied to the slice jet**, using the accepted 090 global
coefficient bound and the 096 proved scalar Schauder supplier.  It is then
extended to the carrier by the multiplier construction. -/

noncomputable section
namespace KWCTransverseOperator

open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWRegularityImports KWCSliceJets KWCSliceCarrier KWCSliceMultiplier
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWA3StaticTimeSplit KWA3OutputL2 KWA3NormIntegrals KWA3StaticCore
open KWA1JetCoefficients KWA1LocalRows KWStaticForwardCoefficients
open KWStaticKWAlgebra KWPrincipalSymbol MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

abbrev SliceOutputL2 := Lp OutputValue 2 spatialMeasure

/-! ## Embedding the 96 slice slots into the 120 four-dimensional slots -/

/-- Hardy slot to Hardy slot, spatial derivative `j` to four-dimensional axis
`j.succ`, and **zero in the time-derivative slot**. -/
def sliceToJet (x : SliceJetValue) : JetValue :=
  (WithLp.equiv 2 _).symm (fun i : Fin 5 × Slot =>
    Fin.cases (x (0, i.2))
      (fun a : Fin 4 => Fin.cases (0 : ℝ) (fun j : Fin 3 => x (j.succ, i.2)) a) i.1)

theorem sliceToJet_hardy (x : SliceJetValue) (s : Slot) : sliceToJet x (0, s) = x (0, s) := rfl

theorem sliceToJet_time (x : SliceJetValue) (s : Slot) :
    sliceToJet x ((0 : Fin 4).succ, s) = 0 := rfl

theorem sliceToJet_spatial (x : SliceJetValue) (s : Slot) (j : Fin 3) :
    sliceToJet x ((j.succ).succ, s) = x (j.succ, s) := rfl

def sliceToJetLinear : SliceJetValue →ₗ[ℝ] JetValue where
  toFun := sliceToJet
  map_add' x y := by
    ext i
    rcases i with ⟨a, s⟩
    refine Fin.cases ?_ (fun b => ?_) a
    · change sliceToJet (x + y) ((0 : Fin 5), s) = _
      rw [sliceToJet_hardy]
      rfl
    · refine Fin.cases ?_ (fun j => ?_) b
      · change sliceToJet (x + y) ((0 : Fin 4).succ, s) = _
        rw [sliceToJet_time]
        change (0 : ℝ) = sliceToJet x ((0 : Fin 4).succ, s) + sliceToJet y ((0 : Fin 4).succ, s)
        rw [sliceToJet_time, sliceToJet_time, add_zero]
      · change sliceToJet (x + y) ((j.succ).succ, s) = _
        rw [sliceToJet_spatial]
        rfl
  map_smul' c x := by
    ext i
    rcases i with ⟨a, s⟩
    refine Fin.cases ?_ (fun b => ?_) a
    · change sliceToJet (c • x) ((0 : Fin 5), s) = _
      rw [sliceToJet_hardy]
      rfl
    · refine Fin.cases ?_ (fun j => ?_) b
      · change sliceToJet (c • x) ((0 : Fin 4).succ, s) = _
        rw [sliceToJet_time]
        change (0 : ℝ) = c * sliceToJet x ((0 : Fin 4).succ, s)
        rw [sliceToJet_time, mul_zero]
      · change sliceToJet (c • x) ((j.succ).succ, s) = _
        rw [sliceToJet_spatial]
        rfl

def sliceToJetMap : SliceJetValue →L[ℝ] JetValue := sliceToJetLinear.toContinuousLinearMap

@[simp] theorem sliceToJetMap_apply (x : SliceJetValue) : sliceToJetMap x = sliceToJet x := rfl

/-! ## The literal factorisation of `transverse` -/

theorem slotDerivative_fst (v : SliceCorrection) (z : SpatialPoint) :
    slotDerivative (sliceToJet (sliceEnergyJet v z)) 0 = sliceJets v.1 z := by
  ext axis i k
  refine Fin.cases ?_ (fun j => ?_) axis
  · change sliceToJet (sliceEnergyJet v z) ((0 : Fin 4).succ, (0, i, k)) = _
    rw [sliceToJet_time]
    rfl
  · change sliceToJet (sliceEnergyJet v z) ((j.succ).succ, (0, i, k)) = _
    rw [sliceToJet_spatial, sliceEnergyJet_derivative]
    rfl

theorem slotDerivative_snd (v : SliceCorrection) (z : SpatialPoint) :
    slotDerivative (sliceToJet (sliceEnergyJet v z)) 1 = sliceJets v.2 z := by
  ext axis i k
  refine Fin.cases ?_ (fun j => ?_) axis
  · change sliceToJet (sliceEnergyJet v z) ((0 : Fin 4).succ, (1, i, k)) = _
    rw [sliceToJet_time]
    rfl
  · change sliceToJet (sliceEnergyJet v z) ((j.succ).succ, (1, i, k)) = _
    rw [sliceToJet_spatial, sliceEnergyJet_derivative]
    rfl

theorem slotValue_fst (v : SliceCorrection) (z : SpatialPoint) (hz : 0 < z 2) :
    slotValue (z 2) (sliceToJet (sliceEnergyJet v z)) 0 = v.1 z := by
  ext i k
  change z 2 * sliceToJet (sliceEnergyJet v z) (0, (0, i, k)) = _
  rw [sliceToJet_hardy, sliceEnergyJet_hardy]
  field_simp [sliceCoefficient]

theorem slotValue_snd (v : SliceCorrection) (z : SpatialPoint) (hz : 0 < z 2) :
    slotValue (z 2) (sliceToJet (sliceEnergyJet v z)) 1 = v.2 z := by
  ext i k
  change z 2 * sliceToJet (sliceEnergyJet v z) (0, (1, i, k)) = _
  rw [sliceToJet_hardy, sliceEnergyJet_hardy]
  field_simp [sliceCoefficient]

theorem insertTime_height (z : SpatialPoint) : insertTime 0 z 3 = z 2 := rfl

theorem insertTime_mem_halfSpace (z : SpatialPoint) (hz : z ∈ spatialH) :
    insertTime 0 z ∈ halfSpace := hz

/-- **The transverse expression is the static coefficient map applied to the
literal slice jet**, with the time slot deleted. -/
theorem staticCoefficients_slice (d : Data) (v : SliceCorrection) (z : SpatialPoint)
    (hz : 0 < z 2) :
    staticCoefficients d (insertTime 0 z) (sliceToJet (sliceEnergyJet v z)) =
      orderedRows ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z)
        (v.1 z) (v.2 z) (sliceJets v.1 z) (sliceJets v.2 z) := by
  change rowsMap (correctionValue (staticBackground d) (insertTime 0 z))
    (referenceData (insertTime 0 z 3) (sliceToJet (sliceEnergyJet v z))) = _
  rw [insertTime_height]
  have hr : referenceData (z 2) (sliceToJet (sliceEnergyJet v z)) =
      ((v.1 z, v.2 z), (sliceJets v.1 z, sliceJets v.2 z)) := by
    apply Prod.ext <;> apply Prod.ext
    · exact slotValue_fst v z hz
    · exact slotValue_snd v z hz
    · exact slotDerivative_fst v z
    · exact slotDerivative_snd v z
  rw [hr]
  rfl

/-- The packed transverse value, as a bounded coefficient map of the slice jet. -/
def transverseCoefficient (d : Data) (z : SpatialPoint) : SliceJetValue →L[ℝ] OutputValue :=
  normalizedMap.comp (packMap.comp ((staticCoefficients d (insertTime 0 z)).comp sliceToJetMap))

theorem transverseCoefficient_apply (d : Data) (v : SliceCorrection) (z : SpatialPoint)
    (hz : 0 < z 2) :
    transverseCoefficient d z (sliceEnergyJet v z) = pack (transverse d v z) := by
  change normalizedMap (packMap (staticCoefficients d (insertTime 0 z)
    (sliceToJet (sliceEnergyJet v z)))) = _
  rw [staticCoefficients_slice d v z hz, packMap_apply, normalizedMap_pack]
  rfl

/-! ## Boundedness and measurability -/

theorem spatialH_mapsTo : MapsTo (insertTime 0) spatialH halfSpace := fun z hz => hz

theorem transverseCoefficient_continuousOn (d : Data) (hs : ScalarSmooth d) :
    ContinuousOn (transverseCoefficient d) spatialH := by
  have hb : ContinuousOn (fun z : SpatialPoint => staticCoefficients d (insertTime 0 z))
      spatialH :=
    (static_coefficients_continuous d hs).comp
      (KWA3SliceCore.insertTime_smooth 0).continuous.continuousOn spatialH_mapsTo
  have hPhi : Continuous (fun S : JetValue →L[ℝ] KWAlignedAugmentedSource.Value =>
      normalizedMap.comp (packMap.comp (S.comp sliceToJetMap))) :=
    continuous_const.clm_comp
      (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  exact hPhi.comp_continuousOn hb

theorem spatialH_measurable : MeasurableSet (spatialH : Set SpatialPoint) :=
  (isOpen_lt continuous_const (continuous_apply 2)).measurableSet

/-- The uniform coefficient bound on the whole open half-space, from the
accepted 090 bound and the 096 proved scalar Schauder supplier. -/
theorem transverseCoefficient_bound (d : Data) (hs : ScalarSmooth d)
    (hS1 : S1 d) (hS2 : S2 d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ spatialH, ‖transverseCoefficient d z‖ ≤ M := by
  obtain ⟨C, hC, hbound⟩ := global_static_coefficients d hs hS1 hS2
    KWActualScalarSchauder.actual_classical_scalar_schauder
  refine ⟨‖normalizedMap‖ * (‖packMap‖ * (C * ‖sliceToJetMap‖)), by positivity, ?_⟩
  intro z hz
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (hbound _ (insertTime_mem_halfSpace z hz)) (norm_nonneg _)

/-! ## The forward operator on the carrier -/

/-- **Bounded transverse forward operator.**  Consumed hypotheses:
`ScalarSmooth d`, `S1 d`, `S2 d`.  The scalar Schauder input is discharged by
096.  The conclusion records the literal 062 transverse energy of every
compact slice core field. -/
theorem transverse_forward_operator (d : Data) (hs : ScalarSmooth d)
    (hS1 : S1 d) (hS2 : S2 d) :
    ∃ T : SliceCarrier →L[ℝ] SliceOutputL2,
      (∀ X : SliceCarrier, (fun z => T X z) =ᵐ[spatialMeasure]
        (fun z => transverseCoefficient d z (X.val z))) ∧
      ∀ (v : SliceCorrection) (hv : SliceCore v),
        ‖T (sliceCoreElement v hv)‖ ^ 2 =
          ∫ z, KWAlignedAugmentedSource.density (transverse d v z) ∂spatialMeasure := by
  obtain ⟨M, hM, hb0⟩ := transverseCoefficient_bound d hs hS1 hS2
  have hA : AEStronglyMeasurable (transverseCoefficient d) spatialMeasure :=
    (transverseCoefficient_continuousOn d hs).aestronglyMeasurable spatialH_measurable
  have hb : ∀ᵐ z ∂spatialMeasure, ‖transverseCoefficient d z‖ ≤ M := by
    filter_upwards [ae_restrict_mem spatialH_measurable] with z hz
    exact hb0 z hz
  refine ⟨(multiplier (transverseCoefficient d) hA M hM hb).comp carrierInclusion, ?_, ?_⟩
  · intro X
    exact multiplier_represents (transverseCoefficient d) hA M hM hb X.val
  · intro v hv
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [multiplier_represents (transverseCoefficient d) hA M hM hb
        (sliceCoreElement v hv).val, sliceRepresentative_represents v hv,
      ae_restrict_mem spatialH_measurable] with z h1 h2 hz
    have h4 : ((multiplier (transverseCoefficient d) hA M hM hb).comp carrierInclusion
        (sliceCoreElement v hv) : SpatialPoint → OutputValue) z
        = pack (transverse d v z) := by
      have h3 : ((multiplier (transverseCoefficient d) hA M hM hb).comp carrierInclusion)
          (sliceCoreElement v hv)
          = multiplier (transverseCoefficient d) hA M hM hb ((sliceCoreElement v hv).val) := rfl
      rw [h3, h1, sliceCoreElement_val, h2, transverseCoefficient_apply d v z hz]
    rw [h4, real_inner_self_eq_norm_sq, pack_norm_sq]

end KWCTransverseOperator

#print axioms KWCTransverseOperator.staticCoefficients_slice
#print axioms KWCTransverseOperator.transverse_forward_operator
