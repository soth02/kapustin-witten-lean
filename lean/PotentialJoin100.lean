/-
Packet 100 -- parent join, HYPOTHESIS-FIRST.

This module proves the frozen scalar bound from three named supplier facts and
the ACCEPTED 099 comparison, with nothing else.  The three hypotheses are
exactly the lane outputs:

  hbase  lane A  `0 ≤ physForm096 h (pack100 u v)`
  hmass  lane C  `∑ a, (pack100 u v a)^2 = mass100 u v`
  hform  lane C  `potential100 n h u v = physFormN099 n h (pack100 u v)`

No integrability, endpoint, Gram or positivity premise is introduced here.
-/
import PotentialData100
import UniformFinal099

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPotential100

open Finset

/-- The frozen scalar lower bound, reduced to the three supplier facts. -/
theorem potential_lower_of_suppliers
    (n h : ℝ) (hn : 2 ≤ n) (h0 : 0 < h) (h1 : h < 1) (u v : Fin 24 → ℝ)
    (hbase : 0 ≤ KWPhysK2096.physForm096 h (pack100 u v))
    (hmass : (∑ a : Fin 48, (pack100 u v a) ^ 2) = mass100 u v)
    (hform : potential100 n h u v
      = KWUniform099.physFormN099 n h (pack100 u v)) :
    (n - 2) ^ 2 / KWPhysK2096.p096 h * mass100 u v
      ≤ potential100 n h u v := by
  have hc := KWUniform099.physical_mode_comparison099 n h hn h0 h1 (pack100 u v)
  rw [hmass] at hc
  rw [hform]
  linarith

end KWPotential100
