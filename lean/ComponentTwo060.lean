/-
Packet 060 -- Helper A (block C2): ASSEMBLY of `component2_density060` from the
four separately compiled normalizations, exactly as accepted059 `ComponentOne059`.
`c2Relation060` is the ONLY place the circle relation is used (unfold + inlined
exact cofactor from the frozen generator); `component2_density060` cancels the
proved nonzero multiplier `D058_ne_zero`.
-/
import C2Squares060
import C2Gamma060
import C2Quadratic060
import C2Pairing060

set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace KWBlocks060

open KWDensity055 KWDensity056 KWDensity057 KWDensity058

theorem c2Relation060 (h s : ℝ) (hsq : s ^ 2 = 1 - h ^ 2) (u v ud vd : Fin 24 → ℝ) :
    squaresPolyC2060 h s u v ud vd + gammaPolyC2060 h s u v ud vd
      = quadraticPolyC2060 h s u v ud vd + pairingPolyC2060 h s u v ud vd := by
  unfold squaresPolyC2060 gammaPolyC2060 quadraticPolyC2060 pairingPolyC2060
  linear_combination (((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 1 * u 1 + ((4 : ℝ) * h * s ^ 2) * u 1 * u 9 + ((2 : ℝ) * h * s) * u 1 * u 17 + ((2 : ℝ) * s ^ 2 + (2 : ℝ) * h ^ 2 * s ^ 2) * u 1 * u 23 + (h ^ 3 * s ^ 2) * u 1 * ud 1 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 1 * ud 9 + ((-2 : ℝ) * h ^ 2 * s) * u 1 * ud 19 + ((2 : ℝ) * h ^ 3 * s ^ 2) * u 1 * ud 23 + ((2 : ℝ) * h ^ 2 * s) * u 1 * vd 16 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * u 3 * u 3 + (h ^ 3 * s ^ 2) * u 3 * ud 3 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 3 * ud 17 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 3 * ud 19 + ((-2 : ℝ) * h ^ 2 * s) * u 3 * vd 12 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * u 9 * u 9 + ((4 : ℝ) * h * s ^ 2) * u 9 * u 23 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 9 * ud 1 + ((2 : ℝ) * h ^ 2 * s) * u 9 * ud 3 + (h ^ 3 * s ^ 2) * u 9 * ud 9 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 9 * ud 23 + ((2 : ℝ) * h ^ 2 * s) * u 9 * vd 6 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 17 * u 17 + ((-2 : ℝ) * s ^ 2 + (2 : ℝ) * h ^ 2 * s ^ 2) * u 17 * u 19 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 17 * ud 3 + (h ^ 3 * s ^ 2) * u 17 * ud 17 + ((2 : ℝ) * h ^ 3 * s ^ 2) * u 17 * ud 19 + ((-2 : ℝ) * h ^ 2 * s) * u 17 * vd 2 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 19 * u 19 + ((-2 : ℝ) * h * s) * u 19 * u 23 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 19 * ud 3 + ((2 : ℝ) * h ^ 3 * s ^ 2) * u 19 * ud 17 + (h ^ 3 * s ^ 2) * u 19 * ud 19 + ((-2 : ℝ) * h ^ 2 * s) * u 19 * vd 22 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 23 * u 23 + ((2 : ℝ) * h ^ 3 * s ^ 2) * u 23 * ud 1 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 23 * ud 9 + ((2 : ℝ) * h ^ 2 * s) * u 23 * ud 17 + (h ^ 3 * s ^ 2) * u 23 * ud 23 + ((2 : ℝ) * h ^ 2 * s) * u 23 * vd 20 + (h ^ 4 * s ^ 2) * ud 1 * ud 1 + ((2 : ℝ) * h ^ 2 * s) * ud 1 * v 16 + (h ^ 4 * s ^ 2) * ud 3 * ud 3 + ((-2 : ℝ) * h ^ 2 * s) * ud 3 * v 12 + (h ^ 4 * s ^ 2) * ud 9 * ud 9 + ((2 : ℝ) * h ^ 2 * s) * ud 9 * v 6 + (h ^ 4 * s ^ 2) * ud 17 * ud 17 + ((-2 : ℝ) * h ^ 2 * s) * ud 17 * v 2 + (h ^ 4 * s ^ 2) * ud 19 * ud 19 + ((-2 : ℝ) * h ^ 2 * s) * ud 19 * v 22 + (h ^ 4 * s ^ 2) * ud 23 * ud 23 + ((2 : ℝ) * h ^ 2 * s) * ud 23 * v 20 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 2 * v 2 + ((-4 : ℝ) * h * s ^ 2) * v 2 * v 12 + ((-2 : ℝ) * h * s) * v 2 * v 16 + ((-2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2 * s ^ 2) * v 2 * v 22 + (h ^ 3 * s ^ 2) * v 2 * vd 2 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 2 * vd 12 + ((-2 : ℝ) * h ^ 2 * s) * v 2 * vd 20 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * v 2 * vd 22 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * v 6 * v 6 + (h ^ 3 * s ^ 2) * v 6 * vd 6 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 6 * vd 16 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 6 * vd 20 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * v 12 * v 12 + ((4 : ℝ) * h * s ^ 2) * v 12 * v 22 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 12 * vd 2 + ((-2 : ℝ) * h ^ 2 * s) * v 12 * vd 6 + (h ^ 3 * s ^ 2) * v 12 * vd 12 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 12 * vd 22 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 16 * v 16 + ((2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2 * s ^ 2) * v 16 * v 20 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 16 * vd 6 + (h ^ 3 * s ^ 2) * v 16 * vd 16 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * v 16 * vd 20 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 20 * v 20 + ((2 : ℝ) * h * s) * v 20 * v 22 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 20 * vd 6 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * v 20 * vd 16 + (h ^ 3 * s ^ 2) * v 20 * vd 20 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 22 * v 22 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * v 22 * vd 2 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 22 * vd 12 + ((2 : ℝ) * h ^ 2 * s) * v 22 * vd 16 + (h ^ 3 * s ^ 2) * v 22 * vd 22 + (h ^ 4 * s ^ 2) * vd 2 * vd 2 + (h ^ 4 * s ^ 2) * vd 6 * vd 6 + (h ^ 4 * s ^ 2) * vd 12 * vd 12 + (h ^ 4 * s ^ 2) * vd 16 * vd 16 + (h ^ 4 * s ^ 2) * vd 20 * vd 20 + (h ^ 4 * s ^ 2) * vd 22 * vd 22) * hsq

theorem densitySplitC2060 (h s : ℝ) (u v ud vd : Fin 24 → ℝ) :
    h ^ 2 * s ^ 2 * density055 h s (maskU2060 u) (maskV2060 v) (maskU2060 ud) (maskV2060 vd)
      = h ^ 2 * s ^ 2 * ((∑ i : Fin 24, (aVec055 h s (maskU2060 u) (maskV2060 v) (maskU2060 ud) i) ^ 2)
          + (∑ i : Fin 24, (bVec055 h s (maskU2060 u) (maskV2060 v) (maskV2060 vd) i) ^ 2))
        + h ^ 2 * s ^ 2 * (pair24055 (maskU2060 u) (Gamma055 h s (aVec055 h s (maskU2060 u) (maskV2060 v) (maskU2060 ud)))
          + pair24055 (maskV2060 v) (Gamma055 h s (bVec055 h s (maskU2060 u) (maskV2060 v) (maskV2060 vd)))) := by
  simp only [density055]
  ring

/-- The frozen block C2 density identity (plan 060 displayed expression). -/
theorem component2_density060 (h s : ℝ) (hh : 0 < h) (hh1 : h < 1) (hs : 0 < s)
    (hsq : s ^ 2 = 1 - h ^ 2) (u v ud vd : Fin 24 → ℝ) :
    density055 h s (maskU2060 u) (maskV2060 v) (maskU2060 ud) (maskV2060 vd)
      = p055 h * KWProjector054.sqNorm054 (cat055 (maskU2060 ud) (maskV2060 vd))
        + quad055 (V1055 h s) (cat055 (maskU2060 u) (maskV2060 v))
        + quad055 (Td1055 h s) (cat055 (maskU2060 u) (maskV2060 v))
        + 2 * pair055 (cat055 (maskU2060 ud) (maskV2060 vd))
              (T1055 h s (cat055 (maskU2060 u) (maskV2060 v))) := by
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hs0 : s ≠ 0 := ne_of_gt hs
  refine mul_left_cancel₀ (D058_ne_zero h s hh hs) ?_
  have hrhs : h ^ 2 * s ^ 2 * (p055 h * KWProjector054.sqNorm054 (cat055 (maskU2060 ud) (maskV2060 vd))
        + quad055 (V1055 h s) (cat055 (maskU2060 u) (maskV2060 v))
        + quad055 (Td1055 h s) (cat055 (maskU2060 u) (maskV2060 v))
        + 2 * pair055 (cat055 (maskU2060 ud) (maskV2060 vd))
              (T1055 h s (cat055 (maskU2060 u) (maskV2060 v))))
      = h ^ 2 * s ^ 2 * (p055 h * KWProjector054.sqNorm054 (cat055 (maskU2060 ud) (maskV2060 vd))
          + quad055 (V1055 h s) (cat055 (maskU2060 u) (maskV2060 v))
          + quad055 (Td1055 h s) (cat055 (maskU2060 u) (maskV2060 v)))
        + h ^ 2 * s ^ 2 * (2 * pair055 (cat055 (maskU2060 ud) (maskV2060 vd))
            (T1055 h s (cat055 (maskU2060 u) (maskV2060 v)))) := by
    ring
  rw [densitySplitC2060 h s u v ud vd, hrhs,
      c2Squares060 h s hh0 hs0 u v ud vd, c2Gamma060 h s hh0 hs0 u v ud vd,
      c2Quadratic060 h s hh0 hs0 u v ud vd, c2Pairing060 h s hh0 hs0 u v ud vd]
  exact c2Relation060 h s hsq u v ud vd

end KWBlocks060
