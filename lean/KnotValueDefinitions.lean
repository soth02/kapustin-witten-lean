import ScalarUpgradePackage

/-! Literal scalar quantity used for the simple-knot barrier. Dividing the
nonvanishing polynomial factor here is a scalar identity, not a change of
the physical gauge or the signed root factor in the final model. -/
set_option autoImplicit false
noncomputable section
namespace KWKnotValue
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryBound

def reducedRemainder (d : Data) (j : Fin 2) (p : Point) : ℝ :=
  U d p - (Real.log (planarDistance d (Fin.rev j) (boundaryPoint p)) +
    Real.log (p 3*distance d j p))

def spatialPoint (p : KWCoordinateLaplacian.Point) : Point :=
  ![0,p.1,p.2.1,p.2.2]

def reducedSpatial (d : Data) (j : Fin 2) (p : KWCoordinateLaplacian.Point) : ℝ :=
  reducedRemainder d j (spatialPoint p)

def ReducedKnotValueBound (d : Data) : Prop :=
  ∀ j : Fin 2, ∃ r0 : ℝ, 0 < r0 ∧ r0 < d.a/4 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ p : Point, 0 < p 3 → distance d j p < r0 →
      |reducedRemainder d j p| ≤ C*(p 3)/r0

theorem reducedRemainder_spatial (d : Data) (j : Fin 2) (p : Point) :
    reducedRemainder d j p = reducedSpatial d j (p 1,p 2,p 3) := rfl

end KWKnotValue
