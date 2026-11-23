import KerRealJoinObjects796
import KerRealStep5RowA3BottomTrace776
import KerRealStep5RowA3PrimitiveFubini776
import KerRealStep5RowA3ZeroVerticalConstant779
import KerRealSeamACompositionInstantiated1200
import KerRealSeamBSectionPair1189
import KerRealSeamBRowsFromHker1186
import KerRealSeamBWeakFormEps1198
import KerRealSeamBWeakFormCheckControls1207
import KerRealSeamBSectionContinuity1204
import KerRealSeamBComplexTests1186
import KerRealSeamBSliceSmooth1186
import KerRealSeamBBackTransfer1186
import KerRealSeamBU5Producer1219

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology
namespace KerRealLiteralPrimitiveSmoothAssembly1223
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWE3HExt146 KWTargetApproximation

/- The following ascriptions check the exact supplier slots. No contract U-leaf proof is used. -/
theorem supplied_u0 : KerRealSeamBPort1183.U0_stmt :=
  KerRealSeamBSectionPair1189.seamB_sectionPair1189
theorem supplied_u1a : KerRealSeamBPort1183.U1a_stmt :=
  KerRealSeamBRowsFromHker1186.seamB_rows1518_of_hker1186
theorem supplied_u1d : KerRealSeamBPort1183.U1d_stmt :=
  KerRealSeamBWeakFormEps1198.seamB_weakFormEps1198
theorem supplied_u1e : KerRealSeamBPort1183.U1e_stmt :=
  KerRealSeamBWeakFormCheck1204.contract_holds1204
theorem supplied_u2 : KerRealSeamBPort1183.U2_stmt :=
  KerRealSeamBSectionContinuity1204.seamB_sectionContinuous1204
theorem supplied_u3 : KerRealSeamBPort1183.U3_stmt :=
  KerRealSeamBComplexTests1186.seamB_complexTests1186
theorem supplied_u4a : KerRealSeamBPort1183.U4a_stmt :=
  KerRealSeamBSliceSmooth1186.seamB_sliceSmooth1186
theorem supplied_u4b : KerRealSeamBPort1183.U4b_stmt :=
  KerRealSeamBBackTransfer1186.seamB_backTransfer1186
theorem supplied_u5 : KerRealSeamBPort1183.U5_stmt :=
  KerRealSeamBU5Producer1219.seamB_u5_stmt1219

theorem bound_match1223 (f : Field) :
    KerRealSeamACompositionInstantiated1200.Bound1172i f ↔ KerRealSeamBPort1183.Bound1172i f := Iff.rfl
theorem fibre_match1223 (f : Field) :
    KerRealSeamACompositionInstantiated1200.Fibre1172ii f ↔ KerRealSeamBPort1183.Fibre1172ii f := Iff.rfl
theorem hardy_match1223 (f : Field) :
    KerRealSeamACompositionInstantiated1200.Hardy1172 f ↔ KerRealSeamBPort1183.Hardy1172 f := Iff.rfl

/-- The literal J10 first conjunct, with the original compatibility binders retained. -/
theorem literal_phi_smooth1223
    (hb : BottomTrace) (hp : PrimitiveFubini) (hz : ZeroVerticalConstant)
    (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 2 f)) z = 0) :
    PairSmooth (phi f) := by
  obtain ⟨hB, hF, hH⟩ :=
    KerRealSeamACompositionInstantiated1200.seamA_instantiated1200 d hd hs f hf hE hker
  exact (KerRealSeamBPort1183.seamB_composition1183
    supplied_u0 supplied_u1a supplied_u1d supplied_u1e supplied_u2
    supplied_u3 supplied_u4a supplied_u4b supplied_u5 d f hf hker
    ((bound_match1223 f).mp hB) ((fibre_match1223 f).mp hF) ((hardy_match1223 f).mp hH)).2

end KerRealLiteralPrimitiveSmoothAssembly1223
