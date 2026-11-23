/-
Packet 090, frozen literal data module.

This module contains DEFINITIONS ONLY.  It introduces the winding-`m` signed
profile density of the frozen 090 plan, written with the accepted literal
coefficient maps `A055`, `D055`, `Cphi055`, `Gamma055` and the accepted literal
meridian data `uMer086`, `vMer086`, `du086`, `dv086`.

The integer `m` enters ONLY the scalar azimuth coefficient in front of `Cphi055`.
The frame itself is NOT re-indexed by `m`.  Sums are genuine `Finset.univ`
sums over `Fin 24`, never a squared Pi supremum norm.  The signed `Gamma055`
orientation of the accepted mode-one density is kept exactly.

Nothing here asserts that this density equals the physical sphere energy: that is
the obligation of `ProfileJoin090` / `ProfileFinal090`.
-/
import IntegerDerivativeData086
import ModeOneData055

set_option autoImplicit false

namespace KWProfileData090

open KWDensity055 KWData086 KWInteger084

/-- The winding-`m` first density vector: `A ud + D u - m * Cphi v`. -/
noncomputable def aVec090 (m : ℤ) (h s : ℝ) (u v ud : Fin 24 → ℝ) : Fin 24 → ℝ :=
  fun i => A055 h s ud i + D055 h s u i - (m : ℝ) * Cphi055 h s v i

/-- The winding-`m` second density vector: `A vd + D v + m * Cphi u`. -/
noncomputable def bVec090 (m : ℤ) (h s : ℝ) (u v vd : Fin 24 → ℝ) : Fin 24 → ℝ :=
  fun i => A055 h s vd i + D055 h s v i + (m : ℝ) * Cphi055 h s u i

/-- The winding-`m` signed density, with both `Gamma055` cross terms retained. -/
noncomputable def density090 (m : ℤ) (h s : ℝ) (u v ud vd : Fin 24 → ℝ) : ℝ :=
  (∑ i : Fin 24, (aVec090 m h s u v ud i) ^ 2)
  + (∑ i : Fin 24, (bVec090 m h s u v vd i) ^ 2)
  + pair24055 u (Gamma055 h s (aVec090 m h s u v ud))
  + pair24055 v (Gamma055 h s (bVec090 m h s u v vd))

/-- The literal winding-`m` profile density of an actual core pair at the fixed
physical sampling radius `r`, as a function of the interior height `h`. -/
noncomputable def profileDensity090 (m : ℤ) (p : Pair084) (r : ℝ) (h : ℝ) : ℝ :=
  density090 m h (Real.sqrt (1 - h ^ 2))
    (uMer086 p r h) (vMer086 p r h) (du086 p r h) (dv086 p r h)

/-! ### Frozen convention checks (definitional, no mathematical content) -/

/-- `m = 1` reduces the first vector to the accepted `aVec055`. -/
theorem aVec090_one (h s : ℝ) (u v ud : Fin 24 → ℝ) :
    aVec090 1 h s u v ud = aVec055 h s u v ud := by
  funext i; simp [aVec090, aVec055]

/-- `m = 1` reduces the second vector to the accepted `bVec055`. -/
theorem bVec090_one (h s : ℝ) (u v vd : Fin 24 → ℝ) :
    bVec090 1 h s u v vd = bVec055 h s u v vd := by
  funext i; simp [bVec090, bVec055]

/-- **Frozen control (m = 1).**  The winding-one specialization is LITERALLY the
accepted mode-one density `density055`. -/
theorem density090_one (h s : ℝ) (u v ud vd : Fin 24 → ℝ) :
    density090 1 h s u v ud vd = density055 h s u v ud vd := by
  simp only [density090, density055, aVec090_one, bVec090_one]

/-- **Frozen control (m = 0).**  The winding-zero specialization splits into the
two REAL invariant densities: the scalar azimuth term disappears, while the frame
maps `A055`, `D055`, `Gamma055` are untouched. -/
theorem density090_zero (h s : ℝ) (u v ud vd : Fin 24 → ℝ) :
    density090 0 h s u v ud vd
      = ((∑ i : Fin 24, (A055 h s ud i + D055 h s u i) ^ 2)
          + pair24055 u (Gamma055 h s (fun i => A055 h s ud i + D055 h s u i)))
        + ((∑ i : Fin 24, (A055 h s vd i + D055 h s v i) ^ 2)
          + pair24055 v (Gamma055 h s (fun i => A055 h s vd i + D055 h s v i))) := by
  have ha : aVec090 0 h s u v ud = fun i => A055 h s ud i + D055 h s u i := by
    funext i; simp [aVec090]
  have hb : bVec090 0 h s u v vd = fun i => A055 h s vd i + D055 h s v i := by
    funext i; simp [bVec090]
  simp only [density090, ha, hb]
  ring

end KWProfileData090
