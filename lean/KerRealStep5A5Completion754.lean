import AnalyticShapes713
import Assembly754

/-! Statement skeleton for KERNEL-ROOT-KERREAL-STEP5-A5-COMPLETION-THEN-A9-754-Lean. Both Props are closed definitions of 713, used by name, unchanged. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open KWA3StaticSlices KWA3SliceMeasure KWSequential713
namespace KerRealStep5A5Completion754

/-- A5 (713 IMPORT-NEEDS row A5; HardyPrimitive, squared constants 4/9 and 4), on arbitrary sources. -/
theorem hardyPrimitive : KWSequential713.HardyPrimitive := by
  intro n E
  constructor
  · intro hE
    simpa [hardyConstant, show (2 / 3 : ℝ)^2 = 4 / 9 by norm_num] using
      spatial_hardy (1 : Fin 2) E hE
  · intro hE
    have hzero : heightDivide 0 E = E := by funext z; simp [heightDivide]
    have h0 : MemLp (heightDivide 0 E) 2 spatialMeasure := by rwa [hzero]
    have hh := spatial_hardy (0 : Fin 2) E h0
    simpa [hardyConstant, hzero, show (2 : ℝ)^2 = 4 by norm_num] using hh

/-- A9 (713 IMPORT-NEEDS row A9; PrimitiveFlux), from hardyPrimitive's first membership and the accepted
`KerRealStep5HardyPrimitiveFlux751.primitiveFlux_of_memLp`. -/
theorem primitiveFlux : KWSequential713.PrimitiveFlux := by
  intro d n E V J hE hV hJ hdom
  exact KerRealStep5HardyPrimitiveFlux751.primitiveFlux_of_memLp d n E V J
    ((hardyPrimitive n E).1 hE).1 hV hJ hdom

end KerRealStep5A5Completion754
