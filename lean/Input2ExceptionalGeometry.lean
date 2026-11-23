import Input2AngularGauge
import Input2CorrectedAngular
import Input2ExceptionalChart

set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix
open Input2AngularForm Input2CorrectedAngular Input2AngularGauge Input2ExceptionalChart Input2IntervalPolynomial
namespace Input2ExceptionalGeometry

noncomputable def base (k b r s : ℝ) : M :=
  ![![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/16, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b],
 ![-s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/16, -s*(b^2+1)/b, -b*(2*k-1)/(2*r)],
 ![-(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/16, -s*r*(b^2+2)/b^2],
 ![-s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/16]]

theorem base_eq (k b r s : ℝ) : tabB k b r s = base k b r s := rfl

noncomputable def weight (s : ℝ) : Fin 4 → ℝ := ![1,s/2,1,s/2]

end Input2ExceptionalGeometry
