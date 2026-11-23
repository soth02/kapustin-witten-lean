import CalgBound332

/-! Pointwise A_E bound (084 E-I3 as stated): `‖(Hpt d v − H2 v) z‖ ≤ 2 (|δA(z)| + |δΦ(z)|) |v(z)|`. -/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.Calg332

open KWA3StaticSlices KWEnergyStepC3H2Model315

theorem AE_pointwise (d : KWTargetApproximation.Data) (v : SliceCorrection) (z : SpatialPoint) :
    ‖(KWE3HExt146.Hpt d v - H2 v) z‖ ≤ 2 * (fnorm (dA d z) + fnorm (dP d z)) * wnorm (v.1 z, v.2 z) := by
  have h := calgBound_two (dA d z) (dP d z) (v.1 z, v.2 z)
  rw [Pi.sub_apply, Hpt_sub_H2]
  exact h

end KWEnergyStepC3H2Model315.Calg332
