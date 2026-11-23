/-
Packet 074 -- the unconditional physical meridian density identity.

The three lane row families close the last supplier hypothesis `DMap073`, so the
accepted 073 square-root consumer `meridian_density073_of_DMap` is instantiated with
NO assumed coefficient, density, integrability or positivity premise.
-/
import RowsInterface074
import DRowsFirst074
import DRowsMiddle074
import DRowsLast074
import MeridianDensity073

set_option autoImplicit false

namespace KWMeridian074

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWRows074
open KWLaneA074 KWLaneB074 KWLaneC074
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- Every flat coordinate of the exact `D` clause, from the three disjoint row families. -/
theorem dRowAll074 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hs2 : s ^ 2 = 1 - h ^ 2)
    (x : Fin 24 → ℝ) (j : Fin 24) : DRow074 h s x j := by
  rcases lt_or_ge j.val 8 with hj | hj
  · exact dRowsFirst074 h s hh hs hs2 x j hj
  · rcases lt_or_ge j.val 16 with hj2 | hj2
    · exact dRowsMiddle074 h s hh hs hs2 x j hj hj2
    · exact dRowsLast074 h s hh hs hs2 x j hj2

/-- **The missing fourth coefficient translation.**  The profile map `D055` is the
physical operator `s⁻¹ K₁ J + h⁻¹ M(n) + R(n)` at the meridian point `n = (s,0,h)`. -/
theorem D055_physical074 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hs2 : s ^ 2 = 1 - h ^ 2) :
    KWMeridian073.DMap073 h s := by
  intro x
  rw [lift073_eq_iff]
  intro j
  exact dRowAll074 hh hs hs2 x j

/-- **The frozen 074 target.**  The profile density equals the actual Hilbert meridian
density for every admissible height and every algebraic jet, unconditionally. -/
theorem meridian_density074 {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (u v ud vd : Fin 24 → ℝ) :
    KWDensity055.density055 h (Real.sqrt (1 - h ^ 2)) u v ud vd =
      KWInterface073.meridian073 h (Real.sqrt (1 - h ^ 2)) u v ud vd :=
  KWMeridian073.meridian_density073_of_DMap hh0 hh1
    (fun s hs hs2 => D055_physical074 hh0 hs hs2) u v ud vd

end KWMeridian074
