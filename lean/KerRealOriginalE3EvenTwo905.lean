import KerRealTypeIIKernelLifts897
import KerRealOriginalE3TypeIZero896
import KerRealEvenTwoExclusionConsumer901
import KerRealStep5RowA6S2Weight776
import Vertical747
import KerRealSeamA1A4743
import KerRealA1Completion875
import KerRealTypeIINormSplit804
import E3JetCarrier121
import E3HExt146
import Typed161
import KerRealJoinObjects796
import ImportShapes713
import AnalyticShapes713
import KerRealA1InteriorRegularityImport759

set_option autoImplicit false
noncomputable section
namespace KerRealOriginalE3EvenTwo905
open KWJoinObjects796 KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open KerRealProjectionAlgebra800
open scoped ContDiff ENNReal Topology RealInnerProductSpace

/-- The original Hardy slot gives inverse-height membership, without kernel or
regularity hypotheses. Cancellation takes place only at positive height. -/
theorem inverse_height_realize_memLp (X : E3) :
    MemLp (fun z => (z 2)⁻¹ • realize X z) 2 spatialMeasure := by
  have hm : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH :=
    ae_restrict_mem openH.measurableSet
  refine MemLp.ae_eq ?_ (Lp.memLp (hardyPart (X : SliceJetL2)))
  filter_upwards [hm] with z hz
  change 0 < z 2 at hz
  simp only [realize, smul_smul, inv_mul_cancel₀ (ne_of_gt hz), one_smul]

/-- Bounded projection and a.e. equality transfer exactly the field-side Hardy
premise of accepted901, on the same original completed element. -/
theorem projected_hardy_memLp (X : E3) (f : Field)
    (he : f =ᵐ[spatialMeasure] realize X) :
    MemLp (fun z => (z 2)⁻¹ • proj 1 f z) 2 spatialMeasure := by
  have hh := (projCLM 1).comp_memLp' (inverse_height_realize_memLp X)
  refine MemLp.ae_eq ?_ hh
  filter_upwards [he] with z hz
  change projCLM 1 ((z 2)⁻¹ • realize X z) = (z 2)⁻¹ • projCLM 1 (f z)
  rw [hz, map_smul]

/-- The exact original guarded E3 even-two exclusion. All data, the completed
element and its representative stay fixed throughout the supplier chain. -/
theorem original_even_two_zero
    (hReg : KerRealA1InteriorRegularityImport759.InteriorRegularity)
    (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d)
    (C : Real)
    (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C)
    (X : KWE3JetCarrier121.E3)
    (hnull : KWCoreLowerBoundTyped161.Hact d C hB X = 0) :
    KWJoinObjects796.proj (1 : Fin 5) (KWE3JetCarrier121.realize X)
      =ᵐ[KWA3SliceMeasure.spatialMeasure] 0 := by
  have hr := KerRealA1Completion875.smoothRepresentative_of_interiorRegularity hReg
  obtain ⟨v, hv, he, _hj, _hi, _hn, hH⟩ := hr d hd hs C hB X hnull
  have hf := KerRealTypeIIKernelLifts897.value_smoothOn v hv
  have hI := KerRealOriginalE3TypeIZero896.typeI_zero796 hr
    KerRealSeamA1A4743.cutoffEnergy d hd hs C hB X hnull
  have hIa : proj 0 (value v) =ᵐ[spatialMeasure] 0 := by
    filter_upwards [he, hI] with z hez hIz
    exact (congrArg (projValue 0) hez).trans hIz
  have hIp : ∀ z ∈ spatialH, proj 0 (value v) z = 0 :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq (μ := volume) hIa openH
      ((projCLM 0).contDiff.comp_contDiffOn hf).continuousOn continuousOn_const
  have hsplit := KerRealTypeIINormSplit804.typeII_norm_split796 d (value v) hf hIp
  have hproj : ∀ z ∈ spatialH, Hpt d (decode (proj 1 (value v))) z = 0 := by
    intro z hz
    have hz0 : hnorm d (value v) z = 0 := by
      simp [hnorm, KerRealProjectionFibre776.decode_value, hH z hz]
    have ha := hsplit z hz
    have hn : ∀ t : Fin 5, 0 ≤ hnorm d (proj t (value v)) z := fun t => sq_nonneg _
    have heq : hnorm d (proj 1 (value v)) z = 0 := by
      linarith [hn 1, hn 2, hn 3, hn 4]
    apply norm_eq_zero.mp
    have hnn := norm_nonneg (Hpt d (decode (proj 1 (value v))) z)
    unfold hnorm at heq
    nlinarith
  obtain ⟨M, hW⟩ := KerRealStep5RowA6S2Weight776.s2Weight d hs.1 hs.2.2.1
  have hzero := KerRealEvenTwoExclusionConsumer901.transport_then_zero
    KerRealInfinityRows747.verticalExclusion d hs M hW (value v) hf hproj
      (projected_hardy_memLp X (value v) he)
  filter_upwards [he, hzero] with z hez hzz
  exact (congrArg (projValue 1) hez).symm.trans hzz

end KerRealOriginalE3EvenTwo905
