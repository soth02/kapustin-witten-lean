import HardyCore751
import PrimitiveFlux751

/-! Partial delivery for the unchanged 713 A5 and A9 targets.

`hardy_core` proves the two one-dimensional vector Hardy estimates for
continuous sources vanishing below a positive height. It does not prove the
arbitrary-L2 three-dimensional proposition `KWSequential713.HardyPrimitive`.

`primitiveFlux_of_memLp` proves the exact original A9 conclusion when the
weighted L2 membership of the actual primitive is supplied. No closed A-row
is a hypothesis of any exported theorem. The two requested closed theorem
names are intentionally not declared: neither target is proved by this module.
-/
set_option autoImplicit false
