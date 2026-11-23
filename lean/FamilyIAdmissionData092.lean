/-
Packet 092 frozen DATA module.

ONLY the literal selector definitions frozen in the packet-092 plan
(`work/auto-kw-angular-review-091/NEXT-PLAN.md`, "Exact mathematical objects").

For a real 24-profile `z : ℝ → Fin 24 → ℝ` (zero-based slot indices):

  selectA(z)(h) = ( z(h)[18], (z(h)[4]+z(h)[8])/2,  (-z(h)[10]+z(h)[14])/2 )
  selectB(z)(h) = ( -z(h)[15], (z(h)[5]-z(h)[7])/2, (-z(h)[11]-z(h)[13])/2 )

These are COORDINATE COEFFICIENTS against the signed basis columns
`(e18, e4+e8, -e10+e14)` and `(-e15, e5-e7, -e11-e13)`, each with Gram `(1,2,2)`.
The halves are part of the frozen data and are never dropped or renormalised.

The four actual profiles are the two selectors applied to the accepted actual
meridian coefficient families `uMer086 p r` and `vMer086 p r`.

No regularity, bound, limit, integrability, sign or correspondence statement
appears here and nothing is concluded.
-/
import IntegerDerivativeData086

set_option autoImplicit false

noncomputable section

namespace KWAdmission092

open KWData086 KWInteger084

/-- The frozen family-A signed selector. -/
noncomputable def familyA092 (z : ℝ → Fin 24 → ℝ) : ℝ → (Fin 3 → ℝ) :=
  fun h => ![z h 18, (z h 4 + z h 8) / 2, (-z h 10 + z h 14) / 2]

/-- The frozen family-B signed selector. -/
noncomputable def familyB092 (z : ℝ → Fin 24 → ℝ) : ℝ → (Fin 3 → ℝ) :=
  fun h => ![-z h 15, (z h 5 - z h 7) / 2, (-z h 11 - z h 13) / 2]

/-! ### Coordinate projections (definitional; they fix the frozen halves/signs). -/

theorem familyA092_zero (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    familyA092 z h 0 = z h 18 := rfl
theorem familyA092_one (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    familyA092 z h 1 = (z h 4 + z h 8) / 2 := rfl
theorem familyA092_two (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    familyA092 z h 2 = (-z h 10 + z h 14) / 2 := rfl
theorem familyB092_zero (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    familyB092 z h 0 = -z h 15 := rfl
theorem familyB092_one (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    familyB092 z h 1 = (z h 5 - z h 7) / 2 := rfl
theorem familyB092_two (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    familyB092 z h 2 = (-z h 11 - z h 13) / 2 := rfl

/-! ### The four named ACTUAL profiles. -/

/-- Family-A selection of the actual REAL meridian coefficients. -/
noncomputable def uA092 (p : Pair084) (r : ℝ) : ℝ → (Fin 3 → ℝ) :=
  familyA092 (uMer086 p r)
/-- Family-B selection of the actual REAL meridian coefficients. -/
noncomputable def uB092 (p : Pair084) (r : ℝ) : ℝ → (Fin 3 → ℝ) :=
  familyB092 (uMer086 p r)
/-- Family-A selection of the actual IMAGINARY meridian coefficients. -/
noncomputable def vA092 (p : Pair084) (r : ℝ) : ℝ → (Fin 3 → ℝ) :=
  familyA092 (vMer086 p r)
/-- Family-B selection of the actual IMAGINARY meridian coefficients. -/
noncomputable def vB092 (p : Pair084) (r : ℝ) : ℝ → (Fin 3 → ℝ) :=
  familyB092 (vMer086 p r)

end KWAdmission092
