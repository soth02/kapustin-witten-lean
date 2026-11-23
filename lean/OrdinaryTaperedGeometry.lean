import OrdinaryScalarEquation
import OrdinaryScalarBound
import TaperedDomain

/-! The actual tapered disk lies in the nonsingular scalar collar.
This supplies geometry and coordinate identifications, not a PDE estimate. -/
noncomputable section
namespace KWTargetOrdinaryTaperedGeometry
open KWCoordinateLaplacian KWTargetApproximation KWTargetOrdinaryBound
open KWTargetOrdinaryScalar Set


def projection (p : Point) : BoundaryPoint := ![0,p.1,p.2.1]
def tapered (d : Data) (q0 : BoundaryPoint) (c : ℝ) : Set Point :=
  KWTaperedDomain.domain (rootDistance d q0/4) (q0 1) (q0 2) c

theorem mem_facts (d : Data) (q0 : BoundaryPoint) (c : ℝ)
    (hd : 0<rootDistance d q0) (_hc : 0<c) (hc1 : c≤1)
    (p : Point) (hp : p∈tapered d q0 c) :
    0<p.2.2 ∧ p.2.2≤rootDistance d (projection p) ∧ p∈collar d.a := by
  have hg := KWTaperedDomain.ell_geometry (rootDistance d q0/4) (q0 1) (q0 2) p
    (by positivity) hp.1
  have hyle : p.2.2≤rootDistance d q0/8 := by
    have hm := mul_le_mul_of_nonneg_right hc1 hp.1.le
    have hh := hp.2.2
    nlinarith
  have hball : ((projection p) 1-q0 1)^2+((projection p) 2-q0 2)^2<
      (rootDistance d q0/4)^2 := hg.1
  have hdist := disk_height_le_rootDistance d q0 (projection p) p.2.2 hd hball hyle
  have hn := (collar_nonvanishing d (projection p) p.2.2 hp.2.1 hdist).1
  refine ⟨hp.2.1,hdist,hp.2.1,?_,?_⟩
  · have hh := Real.sqrt_pos.mp (hn 0)
    simpa [planarDistance,projection,KWTargetApproximation.center,planarSquare] using hh
  · have hh := Real.sqrt_pos.mp (hn 1)
    simpa [planarDistance,projection,KWTargetApproximation.center,planarSquare] using hh

theorem remainder_identity (d : Data) (p : Point) (hp : p∈collar d.a) :
    remainder d p=ordinaryRemainder d (projection p) p.2.2 := by
  rw [remainder_eq_target d p hp]
  rfl
theorem center_mem (d : Data) (q0 : BoundaryPoint) (c y : ℝ)
    (hd : 0<rootDistance d q0) (hy : 0<y) (hyc : y<c*rootDistance d q0/8) :
    (q0 1,q0 2,y)∈tapered d q0 c := by
  change 0<KWTaperedDomain.ell _ _ _ _ ∧ 0<y ∧ y<c*KWTaperedDomain.ell _ _ _ _
  rw [KWTaperedDomain.center_height _ _ _ _ (by positivity)]
  refine ⟨by positivity,hy,?_⟩
  convert hyc using 1; ring

theorem projection_center_remainder (d : Data) (q0 : BoundaryPoint) (y : ℝ) :
    ordinaryRemainder d (projection (q0 1,q0 2,y)) y=ordinaryRemainder d q0 y := by
  unfold ordinaryRemainder U KWScalarCoordinateBridge.liftSpatial
  rfl

theorem center_remainder (d : Data) (q0 : BoundaryPoint) (y : ℝ)
    (hp : (q0 1,q0 2,y)∈collar d.a) :
    remainder d (q0 1,q0 2,y)=ordinaryRemainder d q0 y := by
  rw [remainder_identity d _ hp,projection_center_remainder]

end KWTargetOrdinaryTaperedGeometry
