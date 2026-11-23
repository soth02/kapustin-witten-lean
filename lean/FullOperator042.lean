/-
Packet 042, part 9 (continued): the **full signed operator formula on the actual sampled core**,
the squared-norm bridge to `KWReverseCore.EB`, and the actual-core integrability the energy step
consumes.

* `bFiber_actual`: on the actual sampled data `(n, x, y) = ((u : E3), valueOutput v r u,
  angularOutput v r u)` the frozen `B₁` is exactly `-(Γ(u) (S v r u + R042 u x)) - x`.
  The minus sign and the `- x` value offset are *retained*: this is an identity of vectors, not of
  squared norms.  The only input is the accepted Hardy-slot identity
  `hardyPart (angularOutput v r u) = h⁻¹ • valueOutput v r u` together with `M`-homogeneity.
* `norm_sq_bFiber_actual`: the squared norm therefore equals `‖Γ(u)(S + R) + x‖²` (sign flip only).
* `integrable_norm_sq_S`: the `ES` integrand is actual-core integrable, assembled from the accepted
  review-036 splits exactly as `KWSingular036P.singular_split` does.

No bound is proved here.
-/
import RInterface042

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

/-! ## 1. The full signed operator on the actual sampled core -/

/-- The tangential + potential block of the frozen `B₁`, on actual sampled data, is the accepted
singular sum `S` plus the bounded remainder `R042`. -/
theorem inner_block_actual (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    tangentialTerm (angularOutput v r u)
        + potentialTerm ((u : E3)) (valueOutput v r u) (angularOutput v r u)
      = S v r u + R042 ((u : E3)) (valueOutput v r u) := by
  rw [potentialTerm_split, KWPotentialSymmetry.hardyPart_angularOutput_eq,
    KWSingular037.M_smul, S_def]
  abel

/-- **Target 1.**  The actual fiber operator, with its minus sign and its `- x` value offset. -/
theorem bFiber_actual (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    bFiber ((u : E3)) (valueOutput v r u) (angularOutput v r u)
      = -(gammaFiber ((u : E3)) (S v r u + R042 ((u : E3)) (valueOutput v r u)))
          - valueOutput v r u := by
  show -(gammaFiber ((u : E3)) (tangentialTerm (angularOutput v r u)
      + potentialTerm ((u : E3)) (valueOutput v r u) (angularOutput v r u)))
      - valueOutput v r u = _
  rw [inner_block_actual]

/-- **Target 1, squared form.**  The `EB` integrand is `‖Γ(u)(S + R) + x‖²`. -/
theorem norm_sq_bFiber_actual (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    ‖bFiber ((u : E3)) (valueOutput v r u) (angularOutput v r u)‖ ^ 2
      = ‖gammaFiber ((u : E3)) (S v r u + R042 ((u : E3)) (valueOutput v r u))
          + valueOutput v r u‖ ^ 2 := by
  rw [bFiber_actual,
    show -(gammaFiber ((u : E3)) (S v r u + R042 ((u : E3)) (valueOutput v r u)))
        - valueOutput v r u
      = -(gammaFiber ((u : E3)) (S v r u + R042 ((u : E3)) (valueOutput v r u))
          + valueOutput v r u) from by abel,
    norm_neg]

/-! ## 2. Actual-core integrability of the three energy integrands -/

variable {v : SliceCorrection} {r : ℝ}

/-- The `ES` integrand is integrable on an actual core at positive radius, by the same three
accepted review-036 pieces the accepted `singular_split` uses. -/
theorem integrable_norm_sq_S (hv : SliceCore v) (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 => ‖S v r u‖ ^ 2) σplus := by
  have hT := KWSingular036P.integrable_norm_sq_tangential (v := v) hv r
  have hX := KWSingular036P.integrable_cross (v := v) hv hr
  have hMsq := KWSingular036P.integrable_norm_sq_M (v := v) hv hr
  refine ((hT.add hX).add hMsq).congr (Filter.Eventually.of_forall fun u => ?_)
  exact (KWSingular035I.norm_S_sq v r u).symm

/-- The `E0` integrand (accepted review-034 supplier, re-exported for this packet). -/
theorem integrable_norm_sq_value042 (hv : SliceCore v) (r : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 => ‖valueOutput v r u‖ ^ 2) σplus :=
  KWPrincipal034.integrable_norm_sq_value hv r

/-- The `EB` integrand (accepted review-022 supplier, re-exported for this packet). -/
theorem integrable_norm_sq_bFiber042 (hv : SliceCore v) (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ‖bFiber ((u : E3)) (valueOutput v r u) (angularOutput v r u)‖ ^ 2) σplus :=
  KWAngularCoreEnergy.integrable_core_bFiber_sq hv hr

end KWFull042

#print axioms KWFull042.bFiber_actual
#print axioms KWFull042.norm_sq_bFiber_actual
#print axioms KWFull042.integrable_norm_sq_S
#print axioms KWFull042.integrable_norm_sq_bFiber042
