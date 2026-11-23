/-
Packet 042, part 11: the **actual-core full-energy inequality**

    (1/4)·ES v r − (3/2)·E0 v r ≤ EB v r      for every actual `SliceCore v` and every `r > 0`.

Route.  Pointwise on the upper hemisphere, `norm_sq_bFiber_actual` turns the `EB` integrand into
`‖Γ(u)(S + R042 u x) + x‖²` with the value offset retained; `KWRBound042.rBound042` gives
`‖R042 u x‖ ≤ ‖x‖` at unit direction; `KWYoung042.youngRemainder042` is the conditional finite
Young step for a norm-preserving additive `γ`, instantiated at `γ = gammaFiber (u : E3)` (additive
by `gammaFiber_add`, norm-preserving on the sphere by `gammaFiber_norm_sphere`).  Integration uses
`integral_mono` with the three accepted actual-core integrability suppliers.
-/
import RBound042
import YoungRemainder042
import FullOperator042

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWFull042

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

variable {v : SliceCorrection} {r : ℝ}

/-- Pointwise form of part 11 at one direction of the upper hemisphere. -/
theorem pointwise_full_energy (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    (1/4 : ℝ) * ‖S v r u‖ ^ 2 - (3/2 : ℝ) * ‖valueOutput v r u‖ ^ 2
      ≤ ‖bFiber ((u : E3)) (valueOutput v r u) (angularOutput v r u)‖ ^ 2 := by
  rw [norm_sq_bFiber_actual]
  have hn : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hq : ‖R042 ((u : E3)) (valueOutput v r u)‖ ≤ ‖valueOutput v r u‖ :=
    KWRBound042.rBound042 ((u : E3)) hn (valueOutput v r u)
  have hy := KWYoung042.youngRemainder042
    (γ := fun z : ValueVec => gammaFiber ((u : E3)) z)
    (fun a b => KWAngularOperator.gammaFiber_add ((u : E3)) a b)
    (fun a => KWAngularOperator.gammaFiber_norm_sphere u a)
    (S v r u) (R042 ((u : E3)) (valueOutput v r u)) (valueOutput v r u) hq
  linarith [hy]

/-- **Target 3 / part 11.**  The full-operator energy dominates a quarter of the accepted singular
energy, up to `(3/2)·E0`, on every actual core at every positive sampling radius. -/
theorem fullEnergy042 (hv : SliceCore v) (hr : 0 < r) :
    (1/4 : ℝ) * KWSingular035.ES v r - (3/2 : ℝ) * KWReverseCore.E0 v r
      ≤ KWReverseCore.EB v r := by
  have hIS := integrable_norm_sq_S hv hr
  have hI0 := integrable_norm_sq_value042 hv r
  have hIB := integrable_norm_sq_bFiber042 hv hr
  have hmono := integral_mono (μ := σplus)
    ((hIS.const_mul (1/4 : ℝ)).sub (hI0.const_mul (3/2 : ℝ))) hIB
    (fun u => pointwise_full_energy v r u)
  simp only [Pi.sub_apply] at hmono
  rw [integral_sub ((hIS.const_mul (1/4 : ℝ))) ((hI0.const_mul (3/2 : ℝ))),
    integral_const_mul, integral_const_mul] at hmono
  exact hmono

end KWFull042

#print axioms KWFull042.pointwise_full_energy
#print axioms KWFull042.fullEnergy042
