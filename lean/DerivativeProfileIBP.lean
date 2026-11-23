import AngularLiftCore

/-! # Packet 033, target 4 — the derivative-profile instance of the accepted scalar IBP

The accepted `KWScalarIBP032.scalar_tangential_ibp` moves one angular derivative between two
sampled core fields.  ANALYSIS 031 section 3(b) needs it with the **second** field replaced by a
derivative of a core field.  `AngularLiftCore` supplies exactly that: `angularLift k w` is again
an actual core, so every hypothesis of the accepted theorem is met with no new assumption, and
`slotFun_angularLift_polarR` rewrites the sampled value of the lifted field as
`angularDeriv (slotFun w b) u s k`.

The result keeps the second derivative in its literal unevaluated form
`angularDeriv (slotFun (angularLift k w) b) u s j` — no mixed-derivative identity, no
commutator, and no restriction `r = s` is used here.  Finite matrix summation over `(j,k)` and
the principal estimate itself remain later work. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWAngularLift033

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. Separate integrability of every split term, via the proved lifted core -/

/-- `D_j F · D_k G` — the left integrand. -/
theorem integrable_angularDeriv_mul_angularDeriv {v w : SliceCorrection} (hv : SliceCore v)
    (hw : SliceCore w) (a b : Slot) (j k : Fin 3) (r s : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      angularDeriv (slotFun v a) u r j * slotFun (angularLift k w) b (polarR s u)) σplus :=
  integrable_angularDeriv_mul hv (angularLift_core hw k) a b j r s

/-- `F · D_j D_k G` — the retained second-derivative integrand. -/
theorem integrable_mul_angularDeriv_lift {v w : SliceCorrection} (hv : SliceCore v)
    (hw : SliceCore w) (a b : Slot) (j k : Fin 3) (r s : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      slotFun v a (polarR r u) * angularDeriv (slotFun (angularLift k w) b) u s j) σplus :=
  integrable_mul_angularDeriv hv (angularLift_core hw k) a b j r s

/-- `n_j · F · D_k G` — the sphere-correction integrand. -/
theorem integrable_coord_mul_mul_lift {v w : SliceCorrection} (hv : SliceCore v)
    (hw : SliceCore w) (a b : Slot) (j k : Fin 3) (r s : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      (u : E3) j * slotFun v a (polarR r u) * slotFun (angularLift k w) b (polarR s u)) σplus :=
  integrable_coord_mul_mul hv (angularLift_core hw k) a b j r s

/-! ## 2. The section 3(b) scalar input -/

/-- **Target 4.**  The accepted tangential IBP, instantiated with the derivative profile
`angularLift k w` in the second argument, for independent positive radii `r s` and every
pair of indices `j k`. -/
theorem scalar_tangential_ibp_derivative {v w : SliceCorrection} (hv : SliceCore v)
    (hw : SliceCore w) (a b : Slot) (j k : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ u, angularDeriv (slotFun v a) u r j * angularDeriv (slotFun w b) u s k ∂σplus)
      = -(∫ u, slotFun v a (polarR r u) *
            angularDeriv (slotFun (angularLift k w) b) u s j ∂σplus)
        + 2 * ∫ u, (u : E3) j * slotFun v a (polarR r u) *
            angularDeriv (slotFun w b) u s k ∂σplus := by
  have hlift : SliceCore (angularLift k w) := angularLift_core hw k
  have hbase := scalar_tangential_ibp hv hlift a b j hr hs
  have hval : ∀ u : sphere (0 : E3) 1,
      slotFun (angularLift k w) b (polarR s u) = angularDeriv (slotFun w b) u s k :=
    fun u => slotFun_angularLift_polarR k w b hs u
  have h1 : (∫ u, angularDeriv (slotFun v a) u r j *
        slotFun (angularLift k w) b (polarR s u) ∂σplus)
      = ∫ u, angularDeriv (slotFun v a) u r j * angularDeriv (slotFun w b) u s k ∂σplus :=
    integral_congr_ae (Filter.Eventually.of_forall fun u =>
      congrArg (fun t : ℝ => angularDeriv (slotFun v a) u r j * t) (hval u))
  have h2 : (∫ u, (u : E3) j * slotFun v a (polarR r u) *
        slotFun (angularLift k w) b (polarR s u) ∂σplus)
      = ∫ u, (u : E3) j * slotFun v a (polarR r u) *
          angularDeriv (slotFun w b) u s k ∂σplus :=
    integral_congr_ae (Filter.Eventually.of_forall fun u =>
      congrArg (fun t : ℝ => (u : E3) j * slotFun v a (polarR r u) * t) (hval u))
  rw [h1, h2] at hbase
  exact hbase

/-- The same statement written as an explicit residual subtraction, so that no sign is
simplified away silently: the difference of the two sides is literally `0`. -/
theorem scalar_tangential_ibp_derivative_residual {v w : SliceCorrection} (hv : SliceCore v)
    (hw : SliceCore w) (a b : Slot) (j k : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ u, angularDeriv (slotFun v a) u r j * angularDeriv (slotFun w b) u s k ∂σplus)
      - (-(∫ u, slotFun v a (polarR r u) *
              angularDeriv (slotFun (angularLift k w) b) u s j ∂σplus)
          + 2 * ∫ u, (u : E3) j * slotFun v a (polarR r u) *
              angularDeriv (slotFun w b) u s k ∂σplus) = 0 := by
  rw [scalar_tangential_ibp_derivative hv hw a b j k hr hs]; ring

end KWAngularLift033

end

#print axioms KWAngularLift033.scalar_tangential_ibp_derivative
#print axioms KWAngularLift033.scalar_tangential_ibp_derivative_residual
#print axioms KWAngularLift033.integrable_mul_angularDeriv_lift
