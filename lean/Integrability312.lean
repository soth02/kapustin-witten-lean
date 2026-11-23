import Export644R277
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ContDiff
namespace KWPair312
open MeasureTheory KWSzaHtail258 KWSeamm280 KWHx608 KWHx612
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol KWA3StaticTimeSplit

theorem qLinear_rep (v : testSpace) :
    (qLinear v : X3 → CValue) =ᵐ[muX] (v : X3 → CValue) :=
  q_rep v v.property

theorem left_integrable (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (v w : testSpace) :
    Integrable (fun x => ⟪action603 d v x, (w : X3 → CValue) x⟫_ℂ) muX := by
  apply (L2.integrable_inner (𝕜 := ℂ)
    (KWHx644.T_d d hs (KWHx644.testEquiv v)) (qLinear w)).congr
  filter_upwards [KWHx644.T_d_rep d hs v, qLinear_rep w] with x hv hw
  rw [hv, hw]

theorem right_integrable (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (v w : testSpace) :
    Integrable (fun x => ⟪(v : X3 → CValue) x, action603 d w x⟫_ℂ) muX := by
  apply (L2.integrable_inner (𝕜 := ℂ)
    (qLinear v) (KWHx644.T_d d hs (KWHx644.testEquiv w))).congr
  filter_upwards [qLinear_rep v, KWHx644.T_d_rep d hs w] with x hv hw
  rw [hv, hw]

theorem left_inner_rep (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (v w : testSpace) :
    ⟪KWHx644.T_d d hs (KWHx644.testEquiv v),
      (KWHx644.testEquiv w : Carrier muX)⟫_ℂ =
      ∫ x, ⟪action603 d v x, (w : X3 → CValue) x⟫_ℂ ∂muX := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [KWHx644.T_d_rep d hs v, qLinear_rep w] with x hv hw
  rw [hv]
  exact congrArg (fun z : CValue => ⟪action603 d v x, z⟫_ℂ) hw

theorem right_inner_rep (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (v w : testSpace) :
    ⟪(KWHx644.testEquiv v : Carrier muX),
      KWHx644.T_d d hs (KWHx644.testEquiv w)⟫_ℂ =
      ∫ x, ⟪(v : X3 → CValue) x, action603 d w x⟫_ℂ ∂muX := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [qLinear_rep v, KWHx644.T_d_rep d hs w] with x hv hw
  rw [hw]
  exact congrArg (fun z : CValue => ⟪z, action603 d w x⟫_ℂ) hv

end KWPair312
