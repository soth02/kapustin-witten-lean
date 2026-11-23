/- Packet 100, lane A -- **unconditional physical K2 sign.**

`physicalK2_nonneg100` says the ACTUAL derivative-defined physical mode-two
quadratic form `KWPhysK2096.physForm096` is nonnegative at every interior
height `0 < h < 1` and every coordinate vector `z : Fin 48 -> R`.

There is NO surviving premise beyond `0 < h` and `h < 1`: the two universal
coefficient correspondences that the finite-block consumer still assumed are
discharged here by the two accepted 098 lane results, not assumed.

  hR   `KWPhysicalBridge098.R096_eq_Rtab098_all`   (PhysicalMatrixEq098)
  hS   `KWSAll098.S096_eq_Stab097098`              (SAll098)

applied to the accepted finite-block consumer
`KWFinite006Probe.physical_nonneg_of_RS006` (Consumer006).
-/
import Consumer006
import PhysicalMatrixEq098
import SAll098

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPotential100

/-- **P100 lane A, unconditional.**  The actual physical mode-two form is
nonnegative at every interior height, for every coordinate vector. -/
theorem physicalK2_nonneg100 (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (z : Fin 48 → ℝ) : 0 ≤ KWPhysK2096.physForm096 h z :=
  KWFinite006Probe.physical_nonneg_of_RS006 h h0 h1
    (fun i j => KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1 i j)
    (fun i j => KWSAll098.S096_eq_Stab097098 h0 h1 i j) z

end KWPotential100
