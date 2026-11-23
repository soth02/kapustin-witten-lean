/-
Packet 073 -- assembly of the meridian density identity.

Consumes the compiled lane B maps (A055 / Cphi055 / Gamma055) and, when available,
the lane A map (D055).  The remaining hypothesis is stated explicitly and named
`hD`; every other ingredient is a compiled theorem of this packet.
-/
import DensityJoin073
import PhysicalAGC073

set_option autoImplicit false

namespace KWMeridian073

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWJoin073
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- The lane A statement, isolated as the ONLY remaining supplier hypothesis. -/
def DMap073 (h s : ℝ) : Prop :=
  ∀ x : Fin 24 → ℝ, lift073 (D055 h s x)
    = s⁻¹ • formAct (K 1) (lift073 (J065 x))
      + h⁻¹ • KWSingular035.M (n073 h s) (lift073 x)
      + KWFull042.R042 (n073 h s) (lift073 x)

/-- Lane B supplies three of the four maps unconditionally. -/
theorem suppliers_of_DMap073 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hs2 : s ^ 2 = 1 - h ^ 2)
    (hD : DMap073 h s) : Suppliers073 h s :=
  { hA := fun x => KWLaneB073.A055_physical073 h s hh hs hs2 x
    hD := hD
    hC := fun x => KWLaneB073.Cphi055_physical073 h s hh hs hs2 x
    hG := fun x => KWLaneB073.Gamma055_physical073 h s hh hs hs2 x }

/-- The meridian density identity for a general admissible `(h, s)`, with the single
remaining lane A hypothesis. -/
theorem meridian_density_general073 {h s : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hs2 : s ^ 2 = 1 - h ^ 2) (hD : DMap073 h s) (u v ud vd : Fin 24 → ℝ) :
    density055 h s u v ud vd = meridian073 h s u v ud vd :=
  density_join073 (suppliers_of_DMap073 hh hs hs2 hD) u v ud vd

/-- The square-root specialization demanded by the frozen target, with the single
remaining lane A hypothesis. -/
theorem meridian_density073_of_DMap {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hD : ∀ s : ℝ, 0 < s → s ^ 2 = 1 - h ^ 2 → DMap073 h s)
    (u v ud vd : Fin 24 → ℝ) :
    density055 h (Real.sqrt (1 - h ^ 2)) u v ud vd
      = meridian073 h (Real.sqrt (1 - h ^ 2)) u v ud vd := by
  have h1 : (0 : ℝ) < 1 - h ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.mpr h1
  have hs2 : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt h1.le
  exact meridian_density_general073 hh0 hs hs2 (hD _ hs hs2) u v ud vd

end KWMeridian073
