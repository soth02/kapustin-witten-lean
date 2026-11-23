/-
Packet 035 parent integration of lane A: the `σplus`-a.e. equator hypothesis of the weighted
scalar pairing is DISCHARGED here from the accepted review-021 fact
`KWAngularCoreSymmetry.ae_pos_height` (`σplus`-a.e. direction has positive height).

What remains retained in `weighted_scalar_tangential_ibp_ae` are exactly the four integrability
side conditions `hI1 … hI4`.  They are NOT dischargeable from the accepted review-032 continuity
route, because `1/h` is unbounded at the equator; closing them needs the per-core angular collar
(review 024 `exists_delta_valueOutput_hardyPart_eq_zero`) upgraded to the derivative blocks.
That is the packet's stated remaining gap; nothing here assumes it.
-/
import WeightedScalarIBP

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSingular035W

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035A KWSingular035A2
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- `σplus` gives no mass to the equator: accepted review-021 `ae_pos_height`. -/
theorem ae_height_ne_zero : ∀ᵐ (u : sphere (0 : E3) 1) ∂σplus, (u : E3) 2 ≠ 0 :=
  KWAngularCoreSymmetry.ae_pos_height.mono fun _ hu => ne_of_gt hu

/-- **The weighted scalar tangential pairing with the equator hypothesis discharged.** -/
theorem weighted_scalar_tangential_ibp_ae {v w : SliceCorrection} (hv : SliceCore v)
    (hw : SliceCore w) (c0 cX cY : ℝ) (a b : Slot) (j : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hI1 : Integrable (fun u : sphere (0 : E3) 1 => Pw c0 cX cY j u
      * (slotFun v a (polarR r u) * slotFun w b (polarR s u))) σplus)
    (hI2 : Integrable (fun u : sphere (0 : E3) 1 => cc c0 cX cY u / (u : E3) 2
      * (angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u))) σplus)
    (hI3 : Integrable (fun u : sphere (0 : E3) 1 => cc c0 cX cY u / (u : E3) 2
      * (slotFun v a (polarR r u) * angularDeriv (slotFun w b) u s j)) σplus)
    (hI4 : Integrable (fun u : sphere (0 : E3) 1 => (u : E3) j * (cc c0 cX cY u / (u : E3) 2
      * (slotFun v a (polarR r u) * slotFun w b (polarR s u)))) σplus) :
    (∫ u, cc c0 cX cY u / (u : E3) 2
        * (angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u)
          + slotFun v a (polarR r u) * angularDeriv (slotFun w b) u s j) ∂σplus)
      = ∫ u, (cc c0 cX cY u * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
          + ((u : E3) j * cc c0 cX cY u - Dcc c0 cX cY j u) / (u : E3) 2)
          * (slotFun v a (polarR r u) * slotFun w b (polarR s u)) ∂σplus :=
  weighted_scalar_tangential_ibp hv hw c0 cX cY a b j hr hs ae_height_ne_zero hI1 hI2 hI3 hI4

end KWSingular035W
