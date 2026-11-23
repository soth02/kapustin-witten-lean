/-
Packet 099 -- **P099**, the frozen primary event, unconditional.

All four suppliers are now discharged:
  * lane A  `KWCoupB099.S_row_abs_le` / `S_col_abs_le`  (ACTUAL `S096` bounds)
  * lane B  `KWSchur099.quad_abs_le`                    (generic finite estimate)
  * lane C  `KWModeDiff099.physFormN_sub`               (exact family difference)
  * parent  `KWUniform099.comparison_of_S_bounds`       (the assembly)

No coupling estimate, antisymmetry, coefficient equality, block positivity or
other structural premise survives in the statement below.  The base is the
unchanged actual `KWPhysK2096.physForm096`, not an independently defined table
form, and the norm is the explicit Euclidean sum of 48 squares.
-/
import UniformBridge099
import CouplingBounds099

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWUniform099

open Finset

/-- **P099.**  For every real `n ≥ 2`, every interior height `0 < h < 1` and
every real 48-vector `z`, raising the winding parameter from 2 to `n` increases
the physical quadratic form by at least `(n-2)^2 / p` times the Euclidean square. -/
theorem physical_mode_comparison099
    (n h : Real) (hn : 2 ≤ n) (h0 : 0 < h) (h1 : h < 1)
    (z : Fin 48 → Real) :
    (n - 2)^2 / KWPhysK2096.p096 h * (∑ a : Fin 48, (z a)^2)
      ≤ KWUniform099.physFormN099 n h z - KWPhysK2096.physForm096 h z :=
  comparison_of_S_bounds hn h0 h1 z
    (fun i => KWCoupB099.S_row_abs_le h0 h1 i)
    (fun j => KWCoupB099.S_col_abs_le h0 h1 j)

end KWUniform099
