/-
Packet 060 -- Helper B (block C3): ASSEMBLY of `component3_density060` from the
four separately compiled normalizations (`c3Squares060`, `c3Gamma060`,
`c3Quadratic060`, `c3Pairing060`), mirroring accepted059 `ComponentOne059`.

  `c3Relation060`         : squaresPolyC3060 + gammaPolyC3060
                            = quadraticPolyC3060 + pairingPolyC3060 under
                            `s ^ 2 = 1 - h ^ 2` (the ONLY use of the circle
                            relation; `unfold` + an inlined exact cofactor).
  `densitySplitC3060`     : the original density splits into the two left groups.
  `component3_density060` : the unscaled frozen target, recovered by the proved
                            nonzero multiplier `D058_ne_zero`.
-/
import C3Squares060
import C3Gamma060
import C3Quadratic060
import C3Pairing060

set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace KWBlocks060

open KWDensity055 KWDensity056 KWDensity057 KWDensity058

theorem c3Relation060 (h s : ℝ) (hsq : s ^ 2 = 1 - h ^ 2) (u v ud vd : Fin 24 → ℝ) :
    squaresPolyC3060 h s u v ud vd + gammaPolyC3060 h s u v ud vd
      = quadraticPolyC3060 h s u v ud vd + pairingPolyC3060 h s u v ud vd := by
  unfold squaresPolyC3060 gammaPolyC3060 quadraticPolyC3060 pairingPolyC3060
  linear_combination (((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 2 * u 2 + ((-4 : ℝ) * h * s ^ 2) * u 2 * u 12 + ((-2 : ℝ) * h * s) * u 2 * u 16 + ((-2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2 * s ^ 2) * u 2 * u 22 + (h ^ 3 * s ^ 2) * u 2 * ud 2 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 2 * ud 12 + ((-2 : ℝ) * h ^ 2 * s) * u 2 * ud 20 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 2 * ud 22 + ((2 : ℝ) * h ^ 2 * s) * u 2 * vd 17 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * u 6 * u 6 + (h ^ 3 * s ^ 2) * u 6 * ud 6 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 6 * ud 16 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 6 * ud 20 + ((-2 : ℝ) * h ^ 2 * s) * u 6 * vd 9 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * u 12 * u 12 + ((4 : ℝ) * h * s ^ 2) * u 12 * u 22 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 12 * ud 2 + ((-2 : ℝ) * h ^ 2 * s) * u 12 * ud 6 + (h ^ 3 * s ^ 2) * u 12 * ud 12 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 12 * ud 22 + ((2 : ℝ) * h ^ 2 * s) * u 12 * vd 3 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 16 * u 16 + ((2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2 * s ^ 2) * u 16 * u 20 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 16 * ud 6 + (h ^ 3 * s ^ 2) * u 16 * ud 16 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 16 * ud 20 + ((-2 : ℝ) * h ^ 2 * s) * u 16 * vd 1 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 20 * u 20 + ((2 : ℝ) * h * s) * u 20 * u 22 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 20 * ud 6 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 20 * ud 16 + (h ^ 3 * s ^ 2) * u 20 * ud 20 + ((-2 : ℝ) * h ^ 2 * s) * u 20 * vd 23 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 22 * u 22 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 22 * ud 2 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 22 * ud 12 + ((2 : ℝ) * h ^ 2 * s) * u 22 * ud 16 + (h ^ 3 * s ^ 2) * u 22 * ud 22 + ((2 : ℝ) * h ^ 2 * s) * u 22 * vd 19 + (h ^ 4 * s ^ 2) * ud 2 * ud 2 + ((2 : ℝ) * h ^ 2 * s) * ud 2 * v 17 + (h ^ 4 * s ^ 2) * ud 6 * ud 6 + ((-2 : ℝ) * h ^ 2 * s) * ud 6 * v 9 + (h ^ 4 * s ^ 2) * ud 12 * ud 12 + ((2 : ℝ) * h ^ 2 * s) * ud 12 * v 3 + (h ^ 4 * s ^ 2) * ud 16 * ud 16 + ((-2 : ℝ) * h ^ 2 * s) * ud 16 * v 1 + (h ^ 4 * s ^ 2) * ud 20 * ud 20 + ((-2 : ℝ) * h ^ 2 * s) * ud 20 * v 23 + (h ^ 4 * s ^ 2) * ud 22 * ud 22 + ((2 : ℝ) * h ^ 2 * s) * ud 22 * v 19 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 1 * v 1 + ((4 : ℝ) * h * s ^ 2) * v 1 * v 9 + ((2 : ℝ) * h * s) * v 1 * v 17 + ((2 : ℝ) * s ^ 2 + (2 : ℝ) * h ^ 2 * s ^ 2) * v 1 * v 23 + (h ^ 3 * s ^ 2) * v 1 * vd 1 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 1 * vd 9 + ((-2 : ℝ) * h ^ 2 * s) * v 1 * vd 19 + ((2 : ℝ) * h ^ 3 * s ^ 2) * v 1 * vd 23 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * v 3 * v 3 + (h ^ 3 * s ^ 2) * v 3 * vd 3 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 3 * vd 17 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 3 * vd 19 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * v 9 * v 9 + ((4 : ℝ) * h * s ^ 2) * v 9 * v 23 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 9 * vd 1 + ((2 : ℝ) * h ^ 2 * s) * v 9 * vd 3 + (h ^ 3 * s ^ 2) * v 9 * vd 9 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 9 * vd 23 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 17 * v 17 + ((-2 : ℝ) * s ^ 2 + (2 : ℝ) * h ^ 2 * s ^ 2) * v 17 * v 19 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 17 * vd 3 + (h ^ 3 * s ^ 2) * v 17 * vd 17 + ((2 : ℝ) * h ^ 3 * s ^ 2) * v 17 * vd 19 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 19 * v 19 + ((-2 : ℝ) * h * s) * v 19 * v 23 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 19 * vd 3 + ((2 : ℝ) * h ^ 3 * s ^ 2) * v 19 * vd 17 + (h ^ 3 * s ^ 2) * v 19 * vd 19 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 23 * v 23 + ((2 : ℝ) * h ^ 3 * s ^ 2) * v 23 * vd 1 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 23 * vd 9 + ((2 : ℝ) * h ^ 2 * s) * v 23 * vd 17 + (h ^ 3 * s ^ 2) * v 23 * vd 23 + (h ^ 4 * s ^ 2) * vd 1 * vd 1 + (h ^ 4 * s ^ 2) * vd 3 * vd 3 + (h ^ 4 * s ^ 2) * vd 9 * vd 9 + (h ^ 4 * s ^ 2) * vd 17 * vd 17 + (h ^ 4 * s ^ 2) * vd 19 * vd 19 + (h ^ 4 * s ^ 2) * vd 23 * vd 23) * hsq

theorem densitySplitC3060 (h s : ℝ) (u v ud vd : Fin 24 → ℝ) :
    h ^ 2 * s ^ 2 * density055 h s (maskU3060 u) (maskV3060 v) (maskU3060 ud) (maskV3060 vd)
      = h ^ 2 * s ^ 2 * ((∑ i : Fin 24, (aVec055 h s (maskU3060 u) (maskV3060 v) (maskU3060 ud) i) ^ 2)
          + (∑ i : Fin 24, (bVec055 h s (maskU3060 u) (maskV3060 v) (maskV3060 vd) i) ^ 2))
        + h ^ 2 * s ^ 2 * (pair24055 (maskU3060 u) (Gamma055 h s (aVec055 h s (maskU3060 u) (maskV3060 v) (maskU3060 ud)))
          + pair24055 (maskV3060 v) (Gamma055 h s (bVec055 h s (maskU3060 u) (maskV3060 v) (maskV3060 vd)))) := by
  simp only [density055]
  ring

theorem component3_density060 (h s : ℝ) (hh : 0 < h) (hh1 : h < 1) (hs : 0 < s)
    (hsq : s ^ 2 = 1 - h ^ 2) (u v ud vd : Fin 24 → ℝ) :
    density055 h s (maskU3060 u) (maskV3060 v) (maskU3060 ud) (maskV3060 vd)
      = p055 h * KWProjector054.sqNorm054 (cat055 (maskU3060 ud) (maskV3060 vd))
        + quad055 (V1055 h s) (cat055 (maskU3060 u) (maskV3060 v))
        + quad055 (Td1055 h s) (cat055 (maskU3060 u) (maskV3060 v))
        + 2 * pair055 (cat055 (maskU3060 ud) (maskV3060 vd))
              (T1055 h s (cat055 (maskU3060 u) (maskV3060 v))) := by
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hs0 : s ≠ 0 := ne_of_gt hs
  refine mul_left_cancel₀ (D058_ne_zero h s hh hs) ?_
  have hrhs : h ^ 2 * s ^ 2 * (p055 h * KWProjector054.sqNorm054 (cat055 (maskU3060 ud) (maskV3060 vd))
        + quad055 (V1055 h s) (cat055 (maskU3060 u) (maskV3060 v))
        + quad055 (Td1055 h s) (cat055 (maskU3060 u) (maskV3060 v))
        + 2 * pair055 (cat055 (maskU3060 ud) (maskV3060 vd))
              (T1055 h s (cat055 (maskU3060 u) (maskV3060 v))))
      = h ^ 2 * s ^ 2 * (p055 h * KWProjector054.sqNorm054 (cat055 (maskU3060 ud) (maskV3060 vd))
          + quad055 (V1055 h s) (cat055 (maskU3060 u) (maskV3060 v))
          + quad055 (Td1055 h s) (cat055 (maskU3060 u) (maskV3060 v)))
        + h ^ 2 * s ^ 2 * (2 * pair055 (cat055 (maskU3060 ud) (maskV3060 vd))
            (T1055 h s (cat055 (maskU3060 u) (maskV3060 v)))) := by
    ring
  rw [densitySplitC3060 h s u v ud vd, hrhs,
      c3Squares060 h s hh0 hs0 u v ud vd, c3Gamma060 h s hh0 hs0 u v ud vd,
      c3Quadratic060 h s hh0 hs0 u v ud vd, c3Pairing060 h s hh0 hs0 u v ud vd]
  exact c3Relation060 h s hsq u v ud vd

end KWBlocks060
