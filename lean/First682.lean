import Bound676
import Consumer677
set_option autoImplicit false
set_option pp.fullNames true
#print KWHBar677.L3sphere
#print KWHBarRoute659.L2
#print KWHBarRoute659.L3
#check KWHBar676.leaf2
#check KWHBar677.hbar_consumer
namespace KWHBar682
theorem sphere_margin (a M : ℝ) (ha : 0 < a) :
    (4*a*(M+Real.log 4+1)/(4*a)-3*a^2/(4*a)^2) - (M+Real.log 4) = 13/16 := by
  field_simp
  <;> ring
end KWHBar682
