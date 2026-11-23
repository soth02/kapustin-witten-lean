/-
Packet 036 lane A, step 1: the four integrability premises `hI1 … hI4` of
`KWSingular035W.weighted_scalar_tangential_ibp_ae` are DISCHARGED from core-field data alone.

The route never analyses `1/h` directly.  Instead the weight is absorbed into one of the two
cores by the accepted review-035 `heightMul`, whose `heightMul_core` says the weighted core is
again a `SliceCore`.  The accepted review-032 continuity route then gives integrability of the
weighted products, and the accepted value/derivative bridges
`KWSingular035A2.slotFun_heightMul_polarR'` / `angularDeriv_heightMul'` rewrite those integrands
into exactly the four literal premise shapes.  Only `hI1` needs the a.e. equator fact
`KWSingular035W.ae_height_ne_zero`, and there the unknown term is obtained by SUBTRACTING an
already-integrable term from an integrable sum (never by splitting a sum blindly).
-/
import WeightedPairing035

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSingular036A

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035
open KWSingular035A KWSingular035A2 KWSingular035W
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- Premise `hI2`: the weight times `(D_j F) · G` is integrable.  The weight is put on `w` at
radius `s`, so the two radii stay independent. -/
theorem integrable_I2 {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (c0 cX cY : ℝ) (a b : Slot) (j : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun u : sphere (0 : E3) 1 => cc c0 cX cY u / (u : E3) 2
      * (angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u))) σplus := by
  have hD := KWScalarIBP032.integrable_angularDeriv_mul hv
    (KWSingular035A.heightMul_core hw c0 cX cY) a b j r s
  refine hD.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [KWSingular035A2.slotFun_heightMul_polarR' c0 cX cY w b hs u]
  ring

/-- Premise `hI3`: the weight times `F · (D_j G)` is integrable. -/
theorem integrable_I3 {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (c0 cX cY : ℝ) (a b : Slot) (j : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun u : sphere (0 : E3) 1 => cc c0 cX cY u / (u : E3) 2
      * (slotFun v a (polarR r u) * angularDeriv (slotFun w b) u s j)) σplus := by
  have hD := KWScalarIBP032.integrable_mul_angularDeriv
    (KWSingular035A.heightMul_core hv c0 cX cY) hw a b j r s
  refine hD.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [KWSingular035A2.slotFun_heightMul_polarR' c0 cX cY v a hr u]
  ring

/-- Premise `hI4`: the coordinate `n_j` times the weighted product is integrable. -/
theorem integrable_I4 {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (c0 cX cY : ℝ) (a b : Slot) (j : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun u : sphere (0 : E3) 1 => (u : E3) j * (cc c0 cX cY u / (u : E3) 2
      * (slotFun v a (polarR r u) * slotFun w b (polarR s u)))) σplus := by
  have hD := KWScalarIBP032.integrable_coord_mul_mul
    (KWSingular035A.heightMul_core hv c0 cX cY) hw a b j r s
  refine hD.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [KWSingular035A2.slotFun_heightMul_polarR' c0 cX cY v a hr u]
  ring

/-- Premise `hI1`: the tangential derivative `P` of the weight times the product is integrable.

This is the only premise needing the a.e. equator fact.  `angularDeriv_heightMul'` exhibits the
integrable derivative of the weighted core as the SUM of the wanted term and the already-known
integrable term of `integrable_I2`; subtracting the latter isolates the former. -/
theorem integrable_I1 {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (c0 cX cY : ℝ) (a b : Slot) (j : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun u : sphere (0 : E3) 1 => Pw c0 cX cY j u
      * (slotFun v a (polarR r u) * slotFun w b (polarR s u))) σplus := by
  have hD := KWScalarIBP032.integrable_angularDeriv_mul
    (KWSingular035A.heightMul_core hv c0 cX cY) hw a b j r s
  have hsum : Integrable (fun u : sphere (0 : E3) 1 =>
      Pw c0 cX cY j u * (slotFun v a (polarR r u) * slotFun w b (polarR s u))
        + cc c0 cX cY u / (u : E3) 2
            * (angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u))) σplus := by
    refine hD.congr ?_
    filter_upwards [KWSingular035W.ae_height_ne_zero] with u hu
    simp only [KWSingular035A2.angularDeriv_heightMul' hv c0 cX cY a j hr u hu]
    ring
  have h2 := integrable_I2 hv hw c0 cX cY a b j hr hs
  refine (hsum.sub h2).congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.sub_apply]
  ring

#print axioms integrable_I2
#print axioms integrable_I3
#print axioms integrable_I4
#print axioms integrable_I1

end KWSingular036A
