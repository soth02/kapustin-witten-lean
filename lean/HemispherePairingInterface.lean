import ShellPointwiseBridge
import MatrixShellPairing
import ShellBilinearTransport

/-! # Packet 020 frozen interface: the typed tangential-slot profiles

Frozen before helper dispatch (plan `work/auto-kw-angular-review-019/NEXT-PLAN.md`, slot 4 of
`angular-017-026`).  Nothing here is proved about the hemisphere pairing; these are the shared typed
definitions and one finite fibre identity every lane uses.

* `tangentialSlotLp a t` is the frozen `Lp ℝ 2 σplus` profile: the finite sum over `k j : Fin 3`,
  `f : FormSlot` of `Mmat k j (formIdx (t.1, t.2.1)) (formIdx f) • dirMulLp k (derivSlot (f.1, f.2, t.2.2) j a)`,
  built only from the accepted review-009 multiplier `dirMulLp` and slot projection `derivSlot` (PI-010).
* `tangentialProfile v R t u = gammaFiber u (tangentialTerm (angularOutput v R u)) t` is the literal
  pointwise target on the sphere.
* `gammaFiber_tangential_slot` expands that slot through the frozen matrix table using the accepted
  019 identity `matrix_sum_eq_gamma_tangential_angularOutput` (tangent identity supplied, not assumed).

Nothing here changes `cV`, the measure `σplus`, or the 24-slot Euclidean pairing. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWShellAngularPairing

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- **Frozen typed profile** of output slot `t` of the gamma-tangential term, as an actual
`Lp ℝ 2 σplus` element built from the accepted `dirMulLp` and `derivSlot`. -/
noncomputable def tangentialSlotLp (a : AngularL2) (t : Slot) : Lp ℝ 2 σplus :=
  ∑ k : Fin 3, ∑ j : Fin 3, ∑ f : FormSlot,
    Mmat k j (formIdx (t.1, t.2.1)) (formIdx f) • dirMulLp k (derivSlot (f.1, f.2, t.2.2) j a)

/-- The literal pointwise target: slot `t` of `gammaFiber u (tangentialTerm (angularOutput v R u))`. -/
noncomputable def tangentialProfile (v : SliceCorrection) (R : ℝ) (t : Slot) : sphere (0 : E3) 1 → ℝ :=
  fun u => gammaFiber (u : E3) (tangentialTerm (angularOutput v R u)) t

@[simp] theorem tangentialProfile_apply (v : SliceCorrection) (R : ℝ) (t : Slot) (u : sphere (0 : E3) 1) :
    tangentialProfile v R t u = gammaFiber (u : E3) (tangentialTerm (angularOutput v R u)) t := rfl

/-- **Fibre identity** (finite algebra only): slot `t` of the gamma-tangential term of the literal
angular output is the triple matrix sum of `u_k · (∂-slot)`.  The tangent identity is supplied by the
accepted `matrix_sum_eq_gamma_tangential_angularOutput`. -/
theorem gammaFiber_tangential_slot (v : SliceCorrection) (R : ℝ) (u : sphere (0 : E3) 1) (t : Slot) :
    gammaFiber (u : E3) (tangentialTerm (angularOutput v R u)) t
      = ∑ k : Fin 3, ∑ j : Fin 3, ∑ f : FormSlot,
          Mmat k j (formIdx (t.1, t.2.1)) (formIdx f)
            * ((u : E3) k * angularOutput v R u (Sum.inl ((f.1, f.2, t.2.2), j))) := by
  rw [← matrix_sum_eq_gamma_tangential_angularOutput, sum_apply_slot]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_apply_slot]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.smul_apply, formAct_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [derivPart_apply]
  ring

/-- Real inner product on the fibre is the slot sum of products (restated publicly for the parent). -/
theorem inner_slot_sum' (y z : ValueVec) : ⟪y, z⟫_ℝ = ∑ t : Slot, y t * z t := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

end KWShellAngularPairing

#print axioms KWShellAngularPairing.gammaFiber_tangential_slot
#print axioms KWShellAngularPairing.inner_slot_sum'
