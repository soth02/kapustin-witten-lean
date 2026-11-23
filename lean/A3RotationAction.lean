import A3RotationSmooth
import A3OrdinaryParametrix

noncomputable section
namespace KWA3RotationAction
open KWTargetPerturbation KWTargetApproximation KWSU2Coordinates KWA4FrameExtraction KWA1BackgroundInteraction
open KWA3RotationHolder KWA3RotationSmooth KWA3HolderSpace KWA3OrdinaryParametrix Set
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

/-- Homogeneous adjoint change on all24 correction coefficients. It acts
only on the Lie-algebra index, leaving physical covector indices fixed. -/
def rotateState (Q : Rot) (z : State) : State :=
  (fun i => Q.mulVec (z.1 i),fun i => Q.mulVec (z.2 i))

private def actionLinear : Rot →ₗ[ℝ] State →ₗ[ℝ] State :=
  LinearMap.mk₂ ℝ rotateState
    (by intro Q R z; ext i k <;> simp [rotateState,Matrix.add_mulVec])
    (by intro c Q z; ext i k <;> simp [rotateState,Matrix.smul_mulVec_assoc])
    (by intro Q z w; ext i k <;> simp [rotateState,Matrix.mulVec_add])
    (by intro c Q z; ext i k <;> simp [rotateState,Matrix.mulVec_smul])

def boundedStateAction : Rot →L[ℝ] State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (State →ₗ[ℝ] State) ≃ₗ[ℝ] (State →L[ℝ] State)).toLinearMap.comp
      actionLinear)

theorem boundedStateAction_apply (Q : Rot) (z : State) :
    boundedStateAction Q z=rotateState Q z := rfl

theorem rotateState_inverse (Q : Rot) (hQ : Q.transpose*Q=1) (z : State) :
    rotateState Q.transpose (rotateState Q z)=z := by
  apply Prod.ext <;> funext i
  all_goals change Q.transpose.mulVec (Q.mulVec _)=_
  all_goals rw [Matrix.mulVec_mulVec,hQ,Matrix.one_mulVec]

theorem rotateState_injective (Q : Rot) (hQ : Q.transpose*Q=1) :
    Function.Injective (rotateState Q) := by
  intro z w h
  have he := congrArg (rotateState Q.transpose) h
  simpa only [rotateState_inverse Q hQ] using he

theorem transpose_contDiffOn (U : Set BoundaryPoint) (Q : BoundaryPoint → Rot)
    (hQ : ContDiffOn ℝ 1 Q U) : ContDiffOn ℝ 1 (fun q => (Q q).transpose) U := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  exact contDiffOn_pi.mp (contDiffOn_pi.mp hQ j) i

theorem rotation_preserves_holder (U K : Set BoundaryPoint) (Q : BoundaryPoint → Rot)
    (hU : IsOpen U) (hK : IsCompact K) (hconv : Convex ℝ K) (hKU : K ⊆ U)
    (hQ : ContDiffOn ℝ 1 Q U) (a gamma : ℝ) (hg : 0 < gamma) (hg1 : gamma ≤ 1)
    (v : Point → State) (hv : WeightedHolderOn (boundaryCylinder K) a gamma v) :
    WeightedHolderOn (boundaryCylinder K) a gamma (fun p => rotateState (Q (boundaryPoint p)) (v p)) := by
  have hc := smooth_coefficient_holder U K Q hU hK hconv hKU hQ gamma hg hg1
  have h := weightedHolder_bilinear (cylinder_height K) boundedStateAction hc hv
  simpa only [zero_add,boundedStateAction_apply] using h

/-- Same weight and same field in both directions. The inverse rotation is
derived pointwise; no invertibility or regularity of a new representative is assumed. -/
theorem rotation_holder_iff (U K : Set BoundaryPoint) (Q : BoundaryPoint → Rot)
    (hU : IsOpen U) (hK : IsCompact K) (hconv : Convex ℝ K) (hKU : K ⊆ U)
    (hQ : ContDiffOn ℝ 1 Q U) (horth : ∀ q ∈ U, (Q q).transpose*Q q=1)
    (a gamma : ℝ) (hg : 0 < gamma) (hg1 : gamma ≤ 1) (v : Point → State) :
    WeightedHolderOn (boundaryCylinder K) a gamma v ↔
      WeightedHolderOn (boundaryCylinder K) a gamma
        (fun p => rotateState (Q (boundaryPoint p)) (v p)) := by
  constructor
  · exact rotation_preserves_holder U K Q hU hK hconv hKU hQ a gamma hg hg1 v
  · intro hv
    have h := rotation_preserves_holder U K (fun q => (Q q).transpose) hU hK hconv hKU
      (transpose_contDiffOn U Q hQ) a gamma hg hg1 _ hv
    apply weightedHolder_congrOn h
    intro p hp
    exact rotateState_inverse _ (horth _ (hKU hp.1)) _

end KWA3RotationAction
