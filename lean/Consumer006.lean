/-
Branch finite-block-sparse-006 -- ACTUAL consumer probe.

`physicalK2_nonneg097_of_ABC` is applied with the four branch suppliers in the
`hcross`, `hhard`, `hpair`, `hquart` positions.  What remains are EXACTLY its
two original universal coefficient assumptions `hR`, `hS` and `h0`, `h1`, `z`.
This checks the interface; it is NOT unconditional physical positivity.
-/
import FiniteInterface006
import PhysicalCapstone097
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace KWFinite006Probe
open KWPhysK2096 KWCoords096 KWMatrix062 KWJoin097

theorem physical_nonneg_of_RS006 (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hR : ∀ i j : Fin 24, R096 h i j = KWSparse097.Rtab097 h i j)
    (hS : ∀ i j : Fin 24, S096 h i j = KWSparse097.Stab097 h i j)
    (z : Fin 48 → ℝ) :
    0 ≤ physForm096 h z :=
  KWSigns097.physicalK2_nonneg097_of_ABC h h0 h1 hR hS
    (KWFinite006.cross_all006 h h0 h1)
    (KWFinite006.hard_all006 h h0 h1)
    (KWFinite006.pair_all006 h h0 h1)
    (KWFinite006.quartet_all006 h h0 h1) z

end KWFinite006Probe
