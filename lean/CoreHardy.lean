import ReverseCoreConditional

/-! # Packet 024: the projected Cartesian gradient behind the three derivative slots (contract clause H1)

Plan `work/auto-kw-angular-review-023/NEXT-PLAN.md`, slot 8 of `angular-017-026`.  Target `HardyBound 4` needs the
spherical weighted identity `∫|∇g|² = ∫|∇g − gW|² + ¼∫g²/h² + ¾∫g²`; its first Lean clause is that the three accepted
`derivPart` blocks of the actual `angularOutput` are the **projected Cartesian tangential derivatives** of the same slot
function.  This module proves exactly that, unconditionally on the actual core data:

* `derivPart_angularOutput_proj`: `derivPart (angularOutput v r u) j s = r·(∂ⱼf(ru) − uⱼ·⟨u,∇f(ru)⟩)` with
  `f = sliceCoefficient v · s` and the accepted `spatialCoordDeriv` partials (`fderiv_eq_sum`, review-004/opus-008);
* `sum_derivPart_sq_eq_proj`: `Σⱼ derivPartⱼ(s)² = r²·(|∇f|² − ⟨u,∇f⟩²)` (the squared projected gradient);
* `sum_coord_mul_derivPart_eq_zero`: `Σⱼ uⱼ·derivPartⱼ(s) = 0` (the derivative slots are tangential — the cross-term
  cancellation needed by the Cartesian shell route);
* `egrad_density_eq_proj` / `Egrad_eq_proj`: the `Egrad` integrand and `Egrad` itself in projected-gradient form.

Nothing here integrates by parts, changes measure, or supplies `HardyBound`.  No new energy definition. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWReverseCore

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWAngularCoreUnique KWCRadialInterface KWCRadialQuadratic KWCRadialEstimate
open KWAngularCoreSymmetry KWAngularCoreEnergy
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The Cartesian slot gradient -/

/-- The Cartesian partial derivatives of the actual slot function `q ↦ sliceCoefficient v q s`
(the accepted `spatialCoordDeriv`, the same partials that appear in `spatialCoordDeriv_coreShell`). -/
def slotGrad (v : SliceCorrection) (s : Slot) (q : SpatialPoint) (i : Fin 3) : ℝ :=
  spatialCoordDeriv (fun z => sliceCoefficient v z s) q i

/-- The radial component `⟨u, ∇f(r u)⟩` of the slot gradient at the sampled point. -/
def slotGradRadial (v : SliceCorrection) (s : Slot) (r : ℝ) (u : sphere (0 : E3) 1) : ℝ :=
  ∑ i : Fin 3, (u : E3) i * slotGrad v s (polarR r u) i

/-! ## 2. H1: the derivative slots are the projected Cartesian gradient -/

/-- **H1, componentwise.**  `derivPart (angularOutput v r u) j s = r·(∂ⱼf(ru) − uⱼ⟨u,∇f(ru)⟩)`. -/
theorem derivPart_angularOutput_proj {v : SliceCorrection} (hv : SliceCore v) (r : ℝ) (u : sphere (0 : E3) 1)
    (j : Fin 3) (s : Slot) :
    derivPart (angularOutput v r u) j s
      = r * (slotGrad v s (polarR r u) j - (u : E3) j * slotGradRadial v s r u) := by
  have hf : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => sliceCoefficient v z s) := (sliceCoefficient_core v hv s).1
  rw [derivPart_angularOutput]
  unfold angularDeriv
  rw [fderiv_eq_sum hf]
  unfold slotGradRadial slotGrad
  simp only [coords_apply, PiLp.smul_apply, smul_eq_mul, projTangent_single_apply]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases j <;> simp <;> ring

/-- **H1, squared and summed over the three directions:** `Σⱼ derivPartⱼ(s)² = r²(|∇f|² − ⟨u,∇f⟩²)`. -/
theorem sum_derivPart_sq_eq_proj {v : SliceCorrection} (hv : SliceCore v) (r : ℝ) (u : sphere (0 : E3) 1)
    (s : Slot) :
    ∑ j : Fin 3, (derivPart (angularOutput v r u) j s) ^ 2
      = r ^ 2 * ((∑ i : Fin 3, slotGrad v s (polarR r u) i ^ 2) - slotGradRadial v s r u ^ 2) := by
  have hs := sphere_sq_sum u
  simp only [derivPart_angularOutput_proj hv]
  unfold slotGradRadial
  rw [Fin.sum_univ_three] at hs
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  linear_combination (r ^ 2 * ((u : E3) 0 * slotGrad v s (polarR r u) 0 + (u : E3) 1 * slotGrad v s (polarR r u) 1
    + (u : E3) 2 * slotGrad v s (polarR r u) 2) ^ 2) * hs

/-- **Tangentiality of the derivative slots:** `Σⱼ uⱼ·derivPartⱼ(s) = 0` (the cross-term cancellation of the shell route). -/
theorem sum_coord_mul_derivPart_eq_zero {v : SliceCorrection} (hv : SliceCore v) (r : ℝ) (u : sphere (0 : E3) 1)
    (s : Slot) :
    ∑ j : Fin 3, (u : E3) j * derivPart (angularOutput v r u) j s = 0 := by
  have hs := sphere_sq_sum u
  simp only [derivPart_angularOutput_proj hv]
  unfold slotGradRadial
  rw [Fin.sum_univ_three] at hs
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  linear_combination (-(r * ((u : E3) 0 * slotGrad v s (polarR r u) 0 + (u : E3) 1 * slotGrad v s (polarR r u) 1
    + (u : E3) 2 * slotGrad v s (polarR r u) 2))) * hs

/-! ## 3. The `Egrad` integrand and `Egrad` in projected-gradient form -/

/-- The `Egrad` integrand (real `L²`-sum norm of each block) is the squared projected gradient summed over slots. -/
theorem egrad_density_eq_proj {v : SliceCorrection} (hv : SliceCore v) (r : ℝ) (u : sphere (0 : E3) 1) :
    ∑ j : Fin 3, ‖derivPart (angularOutput v r u) j‖ ^ 2
      = r ^ 2 * ∑ s : Slot, ((∑ i : Fin 3, slotGrad v s (polarR r u) i ^ 2) - slotGradRadial v s r u ^ 2) := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun s _ => sum_derivPart_sq_eq_proj hv r u s)

/-- `Egrad` as the `σplus` integral of the squared projected Cartesian gradient of the actual slot functions. -/
theorem Egrad_eq_proj {v : SliceCorrection} (hv : SliceCore v) (r : ℝ) :
    Egrad v r = ∫ u : sphere (0 : E3) 1,
      r ^ 2 * ∑ s : Slot, ((∑ i : Fin 3, slotGrad v s (polarR r u) i ^ 2) - slotGradRadial v s r u ^ 2) ∂σplus := by
  unfold Egrad
  exact integral_congr_ae (Filter.Eventually.of_forall (fun u => egrad_density_eq_proj hv r u))

end KWReverseCore

#print axioms KWReverseCore.derivPart_angularOutput_proj
#print axioms KWReverseCore.sum_derivPart_sq_eq_proj
#print axioms KWReverseCore.sum_coord_mul_derivPart_eq_zero
#print axioms KWReverseCore.Egrad_eq_proj
