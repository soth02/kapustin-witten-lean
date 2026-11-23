import KWMW43BG2Scalar293

set_option autoImplicit false
noncomputable section

namespace KWMW43BG2Explicit293
open KWA3StaticSlices KWStaticKWAlgebra KWStaticKWDerivatives
open KWStaticKWReconstruction KWEnergyStepC3H2Model315

/-- The contract289 value law, on the actual time-zero H2Model315 background.
The scalar definitions and calculus are imported unchanged from the accepted child. -/
theorem bg2_explicit (z : SpatialPoint) (hz : 0 < z 2) :
    (KWEnergyStepC3H2Model315.bg2).1 z = explicitA z ∧
    (KWEnergyStepC3H2Model315.bg2).2 z = explicitPhi z := by
  have hp : 0 < (insertTime 0 z) 3 := hz
  have hx := U2_coord_x (insertTime 0 z) hp
  have hw := U2_coord_w (insertTime 0 z) hp
  have hy := U2_coord_y (insertTime 0 z) hp
  have hh := U2_amplitude (insertTime 0 z) hp
  change coordDeriv U2 (insertTime 0 z) 1 = 2*z 0/Q z at hx
  change coordDeriv U2 (insertTime 0 z) 2 = 2*z 1/Q z at hw
  change coordDeriv U2 (insertTime 0 z) 3 =
    (z 0^2+z 1^2+4*z 2^2)/(z 2*Q z) at hy
  change Real.exp (-U2 (insertTime 0 z)) = 1/(z 2*Q z) at hh
  have hr : Pr2 (insertTime 0 z) = z 0^2-z 1^2 := rfl
  have hi : Pi2 (insertTime 0 z) = 2*z 0*z 1 := rfl
  constructor
  · change staticA (fun j => coordDeriv U2 (insertTime 0 z) j.succ) = explicitA z
    funext i k
    fin_cases i <;> fin_cases k <;>
      simp [staticA, explicitA, hx, hw] <;> ring
  · change staticPhi (Real.exp (-U2 (insertTime 0 z))) (Pr2 (insertTime 0 z))
      (Pi2 (insertTime 0 z)) (fun j => coordDeriv U2 (insertTime 0 z) j.succ) = explicitPhi z
    funext i k
    fin_cases i <;> fin_cases k <;>
      simp [staticPhi, explicitPhi, hy, hh, hr, hi] <;> ring

end KWMW43BG2Explicit293
