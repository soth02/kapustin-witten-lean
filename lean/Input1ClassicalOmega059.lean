import Input1FirstOrderTesting059
import Input1CoreFundamental059
import Input1AreaPositive059
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1ClassicalOmega059

theorem classical_first_order (f0 : Sphere → V) (lambda : ℝ)
    (hweak : Input1IntegralWeak1540.WeakOmega f0 lambda)
    (xi : Core) (W : Set Sphere) (hW : IsOpen W) (hWu : W ⊆ upper)
    (hae : ∀ᵐ p ∂area, p ∈ W → f0 p = xi.val p) :
    ∀ p ∈ W, Omega xi p = lambda • xi.val p := by
  have hg : Continuous (fun p => Omega xi p - lambda • xi.val p) :=
    (Omega_continuous xi).sub ((core_continuous xi).const_smul lambda)
  have hz := Input1CoreFundamental059.eq_zero_of_core_testing
    Input1AreaPositive059.area_pos_of_isOpen
    (fun p => Omega xi p - lambda • xi.val p) hg W hW hWu
    (fun eta heta => Input1FirstOrderTesting059.local_first_order_testing
      f0 lambda hweak xi W hae eta heta)
  intro p hp
  exact sub_eq_zero.mp (hz p hp)

end Input1ClassicalOmega059
