import KWResidualStability
import A3PhysicalResidual
import A3AlignedPullbackSmooth

noncomputable section
open Set Filter MeasureTheory KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWA1JetCoefficients
open KWQuadraticEnergy
open KWRegularityImports KWAlignedAugmentedSource KWWeightedAugmentedSource KWA1Operator
open KWA3OutputL2 KWA3ActualCarrier KWA3ActualCarrierLinear KWA3PhysicalRoundtrip
open KWA3AlignedPullbackSmooth KWA3FieldFaithfulness
open scoped ENNReal
namespace KWNonlinearStability

def physicalOutput (d : Data) (s : Amplitude) (v : Correction) : Output :=
  coordinatePullback (alignment d s) (augmentedSource (approximation d s) v)

theorem output_eq (d : Data) (s : Amplitude) (hg : ValidGeometry d s) (v : Correction) :
    residual d 0 s (alignedCorrection d s v) = physicalOutput d s v := by
  change weightedOutput 0 (coordinatePullback _ (augmentedSource _ (inverseCorrection d s _))) = _
  rw [inverse_after_aligned d s hg v,KWA3NormIntegrals.weightedOutput_zero]
  rfl

/-- The exact augmented physical equations, pulled back in the fixed coordinates
used by the target energy. All constants precede both the bend and the competitors. -/
theorem physical (d : Data) (hd : ValidData d) (hs : ScalarData d) :
    ∃ L : ℝ, 0 < L ∧ ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ, 0 < ρ ∧
    ∀ s : Amplitude, amplitudeSize s < ρ → ValidGeometry d s ∧
    ∀ u v : Correction, SmoothCorrection u → SmoothCorrection v →
    energy (alignedCorrection d s u) ≤ ENNReal.ofReal r →
    energy (alignedCorrection d s v) ≤ ENNReal.ofReal r →
    let δ := fun p => physicalOutput d s u p - physicalOutput d s v p
    sourceNorm δ < ⊤ ∧
      (energy (alignedCorrection d s u - alignedCorrection d s v)).toReal ≤ L*(sourceNorm δ).toReal ∧
      (EqOn (augmentedSource (approximation d s) u) (augmentedSource (approximation d s) v) halfSpace →
        AgreeOnHalfSpace u v) := by
  obtain ⟨L,hL,r,hr,ρ,hρ,st⟩ := aligned d hd hs
  refine ⟨L,hL,r,hr,ρ,hρ,fun s h => ?_⟩
  obtain ⟨hg,hst⟩ := st s h
  refine ⟨hg,fun u v hu hv eu ev => ?_⟩
  let a := alignedCorrection d s u
  let b := alignedCorrection d s v
  have ha := aligned_smooth d s hg u hu
  have hb := aligned_smooth d s hg v hv
  obtain ⟨F,hF,hbound⟩ := hst a b ha hb eu ev
  rw [show a = alignedCorrection d s u from rfl,show b = alignedCorrection d s v from rfl,
    output_eq d s hg u,output_eq d s hg v] at hF
  let δ := fun p => physicalOutput d s u p - physicalOutput d s v p
  have hn : ‖F‖ₑ = sourceNorm δ := representative_enorm _ F hF
  have hrn : (sourceNorm δ).toReal = ‖F‖ := by
    rw [← hn]
    simp only [enorm_eq_nnnorm,ENNReal.coe_toReal,coe_nnnorm]
  refine ⟨hn ▸ enorm_lt_top,hrn ▸ hbound,?_⟩
  intro same
  have hz : F=0 := by
    apply Lp.ext
    filter_upwards [hF,ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet,
      Lp.coeFn_zero OutputValue 2 halfSpaceMeasure] with p hf hp hzero
    have hp' : alignment d s p ∈ halfSpace := by
      simpa only [halfSpace,mem_setOf_eq,alignment_height] using hp
    change F p = (0 : OutputL2) p
    rw [hzero,hf]
    change pack (outputMap _ (augmentedSource _ u (alignment d s p)) -
       outputMap _ (augmentedSource _ v (alignment d s p))) = 0
    rw [same hp',sub_self]
    rfl
  have fu := eu.trans_lt ENNReal.ofReal_lt_top
  have fv := ev.trans_lt ENNReal.ofReal_lt_top
  have heq : actualCarrier a ha fu = actualCarrier b hb fv := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    rw [← actualCarrier_sub,actualCarrier_norm]
    simpa only [hz,norm_zero,mul_zero] using hbound
  exact aligned_agreement_implies_physical d s hg u v
    (represented_fields_of_equal_carriers 0 a b _ _ (actualCarrier_represents a ha fu)
      (actualCarrier_represents b hb fv) heq ha hb)

end KWNonlinearStability
