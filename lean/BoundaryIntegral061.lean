/-
Packet 061, lane B.  Same-curve derivative transport for the concatenation, the
actual derivative of the boundary form T along the curve (accepted056), and the
FTC step ∫ F = T b - T a under an explicit integrability premise that lane A
supplies at integration time.  No assumed derivative of T, no assumed identity.
-/
import CompactData061
import BoundaryActual056

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWCompact061

open KWDensity055 KWDensity056 MeasureTheory intervalIntegral

/-- Coordinatewise derivative of the concatenated curve, same `wd = cat055 ud vd`. -/
theorem cat_hasDerivAt061 {u v ud vd : ℝ → Fin 24 → ℝ} {t : ℝ}
    (hdu : ∀ i, HasDerivAt (fun r => u r i) (ud t i) t)
    (hdv : ∀ i, HasDerivAt (fun r => v r i) (vd t i) t) :
    ∀ i : Fin 48, HasDerivAt (fun r => cat055 (u r) (v r) i) (cat055 (ud t) (vd t) i) t := by
  intro i
  fin_cases i <;> first | exact hdu _ | exact hdv _

/-- The actual derivative of `T061` at an interior point, from accepted056. -/
theorem hasDerivAt_T061 {u v ud vd : ℝ → Fin 24 → ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hdu : ∀ i, HasDerivAt (fun r => u r i) (ud t i) t)
    (hdv : ∀ i, HasDerivAt (fun r => v r i) (vd t i) t) :
    HasDerivAt (T061 u v) (F061 u v ud vd t) t :=
  boundary_derivative_actual056 t h0 h1 (wCurve061 u v) (wCurve061 ud vd)
    (cat_hasDerivAt061 hdu hdv)

/-- FTC for the boundary term on the compact interval, given integrability of F. -/
theorem boundary_integral061_of_integrable {a b : ℝ} {u v ud vd : ℝ → Fin 24 → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hdu : ∀ i, ∀ t ∈ Set.Icc a b, HasDerivAt (fun r => u r i) (ud t i) t)
    (hdv : ∀ i, ∀ t ∈ Set.Icc a b, HasDerivAt (fun r => v r i) (vd t i) t)
    (hF : IntervalIntegrable (F061 u v ud vd) volume a b) :
    ∫ t in a..b, F061 u v ud vd t = T061 u v b - T061 u v a := by
  refine integral_eq_sub_of_hasDerivAt (fun t ht => ?_) hF
  rw [Set.uIcc_of_le hab] at ht
  obtain ⟨h0, h1⟩ := mem_Icc_pos ha hb ht
  exact hasDerivAt_T061 h0 h1 (fun i => hdu i t ht) (fun i => hdv i t ht)

end KWCompact061

#print axioms KWCompact061.cat_hasDerivAt061
#print axioms KWCompact061.hasDerivAt_T061
#print axioms KWCompact061.boundary_integral061_of_integrable
