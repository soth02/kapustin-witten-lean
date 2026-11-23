/-
Packet 041, parts 7/8/12 discharged: the unconditional singular derivative estimate.

`KWCBound041.cBound041` (this packet, part 7) supplies the universal fiber bound
`‖C n z‖ ≤ 18‖z‖`; feeding it to `KWCollar041.collarBound_of_cBound041` (part 8, conditional)
gives the collar estimate `-(18 · Ecollar) ≤ EC` with NO remaining hypothesis beyond `SliceCore v`
and `0 < r`; feeding that to `KWDerivative041.singularDerivative_of_collarBound` (part 12) gives

    `1/2 · Egrad v r ≤ ES v r + 14/3 · E0 v r + 18 · Ecollar v r`

on the actual core at any positive sampling radius, with `9/2 + 1/6 = 14/3`.

What this is NOT.  It is an estimate for the SINGULAR sum `S = tangentialTerm + h⁻¹ M(n) x`,
not for the full operator `R`; it is not positivity, not the graph bound
`KWReverseCore.CoreReverseBound`, not an inverse, and not KW existence.  In particular
`KWReverseCore.DerivativeLowerBound` is stated with `EB` (the full operator energy) and is
therefore NOT discharged here.
-/
import CBound041
import CollarBound041
import SingularDerivative041

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace KWFinal041

open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWValueCarrier KWReverseCore KWSingular035

/-- **Part 8, unconditional.**  The collar estimate on the actual core, with `cBound041`
discharged inside. -/
theorem collarBound041 {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    -(18 * KWReverseCore.Ecollar v r) ≤ KWSingular035.EC v r :=
  KWCollar041.collarBound_of_cBound041 KWCBound041.cBound041 hv hr

/-- **Part 12, unconditional: the singular derivative estimate.**  Only `SliceCore v` and
`0 < r` remain; no cBound, integrability, spectral, derivative or energy-inequality premise
survives. -/
theorem singularDerivative041 {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    (1/2 : ℝ) * KWReverseCore.Egrad v r
      ≤ KWSingular035.ES v r + (14/3 : ℝ) * KWReverseCore.E0 v r
          + 18 * KWReverseCore.Ecollar v r :=
  KWDerivative041.singularDerivative_of_collarBound
    (fun {_} hv' {_} hr' => collarBound041 hv' hr') hv hr

end KWFinal041

#print axioms KWFinal041.collarBound041
#print axioms KWFinal041.singularDerivative041
