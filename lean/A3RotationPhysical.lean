import A3RotationAction
import A4NahmTau

noncomputable section
namespace KWA3RotationPhysical
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWSU2Coordinates KWA4FrameExtraction KWA1BackgroundInteraction KWA4NahmRotation KWA4NahmTau
open KWA3RotationHolder KWA3RotationSmooth KWA3RotationAction KWA3HolderSpace Set
open scoped ContDiff
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

def inverseBoundary (d : Data) (s : Amplitude) (q : BoundaryPoint) : BoundaryPoint :=
  boundaryPoint (Function.invFun (collarMap d s) (extendPoint q 0))

def physicalOrdinary (d : Data) (s : Amplitude) : Set BoundaryPoint :=
  inverseBoundary d s ⁻¹' ordinaryBoundary d

def physicalRotation (d : Data) (s : Amplitude) (q : BoundaryPoint) : Rot :=
  nahmRotation d s (inverseBoundary d s q)

theorem boundaryPoint_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) boundaryPoint := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> exact contDiff_apply _ _ _

theorem extend_zero_smooth : ContDiff ℝ (∞ : WithTop ℕ∞)
    (fun q : BoundaryPoint => extendPoint q 0) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_apply _ _ _
  · exact contDiff_apply _ _ _
  · exact contDiff_apply _ _ _
  · exact contDiff_const

theorem inverseBoundary_smooth (d : Data) (s : Amplitude) (hg : ValidGeometry d s) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (inverseBoundary d s) :=
  boundaryPoint_smooth.comp (hg.2.2.2.1.comp extend_zero_smooth)

theorem physicalOrdinary_open (d : Data) (s : Amplitude) (hg : ValidGeometry d s) :
    IsOpen (physicalOrdinary d s) :=
  (ordinary_open d).preimage (inverseBoundary_smooth d s hg).continuous

theorem inverseBoundary_psi (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (q : BoundaryPoint) : inverseBoundary d s (psi d s q)=q := by
  have h := Function.leftInverse_invFun hg.1.injective (extendPoint q 0)
  have hc : collarMap d s (extendPoint q 0)=extendPoint (psi d s q) 0 := by
    rfl
  rw [hc] at h
  have hb := congrArg boundaryPoint h
  change inverseBoundary d s (psi d s q)=boundaryPoint (extendPoint q 0) at hb
  exact hb.trans (by ext i; fin_cases i <;> rfl)

theorem boundary_collarMap (d : Data) (s : Amplitude) (p : Point) :
    boundaryPoint (collarMap d s p)=psi d s (boundaryPoint p) := by
  ext i
  fin_cases i <;> rfl

theorem physical_rotation_at_image (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (p : Point) : physicalRotation d s (boundaryPoint (collarMap d s p))=
      nahmRotation d s (boundaryPoint p) := by
  rw [physicalRotation,boundary_collarMap,inverseBoundary_psi d s hg]

theorem inverseBoundary_at_physical_point (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) :
    inverseBoundary d s (boundaryPoint p)=boundaryPoint (Function.invFun (collarMap d s) p) := by
  have h := boundary_collarMap d s (Function.invFun (collarMap d s) p)
  rw [Function.rightInverse_invFun hg.1.surjective p] at h
  rw [h,inverseBoundary_psi d s hg]

theorem physical_rotation_smooth (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (hQ : ContDiff ℝ (∞ : WithTop ℕ∞) (frameMatrix3 d s)) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (physicalRotation d s) (physicalOrdinary d s) :=
  (nahmRotation_smooth d s hQ).comp (inverseBoundary_smooth d s hg).contDiffOn
    (fun _ hp => hp)

/-- The normalizing action is evaluated in actual physical boundary
coordinates, not at the untransformed chart point. All physical columns
are normalized and the Euclidean coordinate indices are unchanged. -/
theorem physical_normalized_tau (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (hp : boundaryPoint p ∈ physicalOrdinary d s) :
    (fun i => (physicalRotation d s (boundaryPoint p)).transpose.mulVec
      (physicalTau d s p i))=standardTriad := by
  have hi : boundaryPoint (Function.invFun (collarMap d s) p) ∈ ordinaryBoundary d := by
    rw [←inverseBoundary_at_physical_point d s hg p]
    exact hp
  have h := normalized_physical_tau d hd s hg (Function.invFun (collarMap d s) p) hi
  rw [Function.rightInverse_invFun hg.1.surjective p] at h
  rw [←inverseBoundary_at_physical_point d s hg p] at h
  exact h

/-- A single geometry radius supplies actual forward/inverse weighted
Holder transport on each compact convex physical ordinary window. Constants
may depend on that window and the fixed bend; no initial field estimate or
uniform amplitude rate is assumed to follow from this equivalence. -/
theorem small_physical_holder_iff (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ K : Set BoundaryPoint, IsCompact K → Convex ℝ K → K ⊆ physicalOrdinary d s →
      ∀ a gamma : ℝ, 0 < gamma → gamma ≤ 1 → ∀ v : Point → State,
        WeightedHolderOn (boundaryCylinder K) a gamma v ↔
          WeightedHolderOn (boundaryCylinder K) a gamma
            (fun p => rotateState (physicalRotation d s (boundaryPoint p)).transpose (v p)) := by
  obtain ⟨rho,hrho,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs K hK hconv hKU a gamma hga hga1 v
  have hgs := hg s hs
  apply rotation_holder_iff (physicalOrdinary d s) K (fun q => (physicalRotation d s q).transpose)
    (physicalOrdinary_open d s hgs.1) hK hconv hKU
    (transpose_contDiffOn _ _ ((physical_rotation_smooth d s hgs.1 hgs.2.1).of_le (by simp)))
    ?_ a gamma hga hga1 v
  intro q hq
  rw [Matrix.transpose_transpose]
  exact Matrix.mul_eq_one_comm.mp
    (nahmRotation_orthogonal d s (inverseBoundary d s q) hq (hgs.2.2 _).1)

end KWA3RotationPhysical
