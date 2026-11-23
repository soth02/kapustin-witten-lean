import Transfer707
import Comparison707
set_option autoImplicit false
namespace KWHBar707
open KWCoordinateLaplacian KWTargetApproximation KWMinimumTarget KWScalarEnd124
open KWHBarL1b680

theorem l1 : KWHBarRoute659.L1 := by
  intro d C hd ha hC
  have hc := KWHBarCont686.l1a_cont d.a C
  refine ⟨hc.1, hc.2, ?_⟩
  intro p hy hr
  have hr0 : 0 < rad p.1 p.2.1 p.2.2 := by linarith
  have hU := scalarSmooth_sliceRegular d hd.1 p hy
  have hv := KWHBarASM702.l1a_vr d.a C p hy hr0
  have hS : scalarResidual (q d) d.scalar p = 0 := hd.2.1 p hy
  have hsign := residual_signs d C ha hC p hy hr.le
  constructor
  · intro h
    exact compare_plus hU hv.1 (q_nonneg d p) hS hsign.1 h
  · intro h
    exact compare_minus hU hv.2 (q_nonneg d p) hS hsign.2 h

example : KWHBarRoute659.L1 := l1
#print axioms l1
end KWHBar707
