import StaticForwardCoefficients
import A3L2Multiplier
import A3StaticGraph

/-! A bounded forward operator on the original completed energy space.
The input is actual scalar data and retained Schauder, not INV or C/S. -/
set_option autoImplicit false
noncomputable section
namespace KWStaticForwardOperator
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWRegularityImports KWCoreEnergyFinite KWA2CoreSobolev KWA3EnergyCarrier
open KWA3OutputL2 KWA3L2Multiplier KWA3StaticCore KWA1JetCoefficients KWA1IntegralWeight
open KWStaticForwardCoefficients MeasureTheory Set Filter

def outputCoefficient (d : Data) (p : Point) : JetValue→L[ℝ]OutputValue :=
  packMap.comp (staticCoefficients d p)

theorem static_forward_operator (d : Data) (hs : ScalarSmooth d)
    (hS1 : S1 d) (hS2 : S2 d)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder) :
    ∃ T : EnergyCarrier 0 →L[ℝ]OutputL2,
      (∀u : Correction,∀hu : Core u,T (coreElement 0 u hu)=staticCoreOutput d hs 0 u hu) ∧
      (∀X : EnergyCarrier 0,(fun p=>T X p)=ᵐ[halfSpaceMeasure]
        (fun p=>outputCoefficient d p (X.val p))) := by
  obtain ⟨C,hC,hbound⟩ := global_static_coefficients d hs hS1 hS2 hSch
  have hH : MeasurableSet (halfSpace : Set Point) :=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  have hA : AEStronglyMeasurable (outputCoefficient d) halfSpaceMeasure := by
    exact (continuous_const.clm_comp continuous_id).comp_aestronglyMeasurable
      ((static_coefficients_continuous d hs).aestronglyMeasurable hH)
  have hb : ∀ᵐp∂halfSpaceMeasure,‖outputCoefficient d p‖≤5*C := by
    filter_upwards [ae_restrict_mem hH] with p hp
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul packMap_bound (hbound p hp) (norm_nonneg _) (by norm_num))
  let L : JetL2 →L[ℝ]OutputL2 := multiplier (outputCoefficient d) hA (5*C) (by positivity) hb
  let T : EnergyCarrier 0 →L[ℝ]OutputL2 := L.comp (carrierInclusion 0)
  refine ⟨T,?_,?_⟩
  · intro u hu
    apply Lp.ext
    filter_upwards [multiplier_represents (outputCoefficient d) hA (5*C) (by positivity) hb
        (coreRepresentative 0 u hu),coreRepresentative_represents 0 u hu,
        staticCoreOutput_represents d hs 0 u hu,ae_restrict_mem hH] with p ht hj ho hp
    change L (coreRepresentative 0 u hu) p=staticCoreOutput d hs 0 u hu p
    rw [ht,hj,ho,weighted_static_expansion d 0 u hu p hp]
    change pack (staticCoefficients d p (energyJet 0 u p))=
      pack (conjugatedCoefficients 0 (staticCoefficients d) p (energyJet 0 u p))
    simp [conjugatedCoefficients,jetShear]
  · intro X
    exact multiplier_represents (outputCoefficient d) hA (5*C) (by positivity) hb X.val

end KWStaticForwardOperator
