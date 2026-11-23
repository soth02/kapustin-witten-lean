/-
Packet 060 -- Helper C: ASSEMBLY of the block-C4 density identity from the four
separately compiled normalizations `c4Squares060`, `c4Gamma060`,
`c4Quadratic060`, `c4Pairing060` (each `D = h ^ 2 * s ^ 2` times an ORIGINAL
group equals an explicit polynomial).

  `c4Relation060`         : squaresPolyC4060 + gammaPolyC4060
                            = quadraticPolyC4060 + pairingPolyC4060 under
                            `s ^ 2 = 1 - h ^ 2` -- the ONLY place the circle
                            relation is used; proved by `unfold` of the four
                            generated definitions and an explicit inlined
                            cofactor Q with  LHS - RHS = Q * (s^2 + h^2 - 1)
                            (accepted059 route; Q from slotpoly060.block(4)).
  `component4_density060` : the unscaled target, recovered from the scaled
                            identity by the proved nonzero multiplier
                            `D058_ne_zero`.
-/
import C4Squares060
import C4Gamma060
import C4Quadratic060
import C4Pairing060

set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace KWBlocks060

open KWDensity055 KWDensity056 KWDensity057 KWDensity058

/-- The polynomial relation between the four normalized groups (block C4). -/
theorem c4Relation060 (h s : ℝ) (hsq : s ^ 2 = 1 - h ^ 2) (u v ud vd : Fin 24 → ℝ) :
    squaresPolyC4060 h s u v ud vd + gammaPolyC4060 h s u v ud vd
      = quadraticPolyC4060 h s u v ud vd + pairingPolyC4060 h s u v ud vd := by
  unfold squaresPolyC4060 gammaPolyC4060 quadraticPolyC4060 pairingPolyC4060
  linear_combination (((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 5 * u 5 + ((-2 : ℝ) * s ^ 2 + (2 : ℝ) * h ^ 2 * s ^ 2) * u 5 * u 7 + ((-2 : ℝ) * h * s + (-4 : ℝ) * h ^ 3 * s) * u 5 * u 13 + (h ^ 3 * s ^ 2) * u 5 * ud 5 + ((2 : ℝ) * h ^ 3 * s ^ 2) * u 5 * ud 7 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 5 * ud 15 + ((-2 : ℝ) * h ^ 2 * s) * u 5 * vd 14 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 7 * u 7 + ((2 : ℝ) * h * s + (4 : ℝ) * h ^ 3 * s) * u 7 * u 11 + ((2 : ℝ) * h ^ 3 * s ^ 2) * u 7 * ud 5 + (h ^ 3 * s ^ 2) * u 7 * ud 7 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 7 * ud 15 + ((-2 : ℝ) * h ^ 2 * s) * u 7 * vd 10 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 11 * u 11 + ((2 : ℝ) * s ^ 2 + (2 : ℝ) * h ^ 2 * s ^ 2) * u 11 * u 13 + ((-4 : ℝ) * h * s ^ 2) * u 11 * u 21 + ((2 : ℝ) * h ^ 2 * s) * u 11 * ud 5 + (h ^ 3 * s ^ 2) * u 11 * ud 11 + ((2 : ℝ) * h ^ 3 * s ^ 2) * u 11 * ud 13 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 11 * ud 21 + ((2 : ℝ) * h ^ 2 * s) * u 11 * vd 8 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 13 * u 13 + ((-4 : ℝ) * h * s ^ 2) * u 13 * u 21 + ((-2 : ℝ) * h ^ 2 * s) * u 13 * ud 7 + ((2 : ℝ) * h ^ 3 * s ^ 2) * u 13 * ud 11 + (h ^ 3 * s ^ 2) * u 13 * ud 13 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 13 * ud 21 + ((2 : ℝ) * h ^ 2 * s) * u 13 * vd 4 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * u 15 * u 15 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 15 * ud 5 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 15 * ud 7 + (h ^ 3 * s ^ 2) * u 15 * ud 15 + ((-2 : ℝ) * h ^ 2 * s) * u 15 * vd 0 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * u 21 * u 21 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 21 * ud 11 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 21 * ud 13 + ((2 : ℝ) * h ^ 2 * s) * u 21 * ud 15 + (h ^ 3 * s ^ 2) * u 21 * ud 21 + ((2 : ℝ) * h ^ 2 * s) * u 21 * vd 18 + (h ^ 4 * s ^ 2) * ud 5 * ud 5 + ((-2 : ℝ) * h ^ 2 * s) * ud 5 * v 14 + (h ^ 4 * s ^ 2) * ud 7 * ud 7 + ((-2 : ℝ) * h ^ 2 * s) * ud 7 * v 10 + (h ^ 4 * s ^ 2) * ud 11 * ud 11 + ((2 : ℝ) * h ^ 2 * s) * ud 11 * v 8 + (h ^ 4 * s ^ 2) * ud 13 * ud 13 + ((2 : ℝ) * h ^ 2 * s) * ud 13 * v 4 + (h ^ 4 * s ^ 2) * ud 15 * ud 15 + ((-2 : ℝ) * h ^ 2 * s) * ud 15 * v 0 + (h ^ 4 * s ^ 2) * ud 21 * ud 21 + ((2 : ℝ) * h ^ 2 * s) * ud 21 * v 18 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * v 0 * v 0 + ((-4 : ℝ) * h * s ^ 2) * v 0 * v 10 + ((4 : ℝ) * h * s ^ 2) * v 0 * v 14 + (h ^ 3 * s ^ 2) * v 0 * vd 0 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 0 * vd 10 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 0 * vd 14 + ((-2 : ℝ) * h ^ 2 * s) * v 0 * vd 18 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 4 * v 4 + ((2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2 * s ^ 2) * v 4 * v 8 + ((2 : ℝ) * h * s + (4 : ℝ) * h ^ 3 * s) * v 4 * v 14 + (h ^ 3 * s ^ 2) * v 4 * vd 4 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * v 4 * vd 8 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 4 * vd 18 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 8 * v 8 + ((-2 : ℝ) * h * s + (-4 : ℝ) * h ^ 3 * s) * v 8 * v 10 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * v 8 * vd 4 + (h ^ 3 * s ^ 2) * v 8 * vd 8 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 8 * vd 18 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 10 * v 10 + ((-2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2 * s ^ 2) * v 10 * v 14 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 10 * vd 0 + ((2 : ℝ) * h ^ 2 * s) * v 10 * vd 4 + (h ^ 3 * s ^ 2) * v 10 * vd 10 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * v 10 * vd 14 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 14 * v 14 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 14 * vd 0 + ((-2 : ℝ) * h ^ 2 * s) * v 14 * vd 8 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * v 14 * vd 10 + (h ^ 3 * s ^ 2) * v 14 * vd 14 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * v 18 * v 18 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 18 * vd 4 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 18 * vd 8 + (h ^ 3 * s ^ 2) * v 18 * vd 18 + (h ^ 4 * s ^ 2) * vd 0 * vd 0 + (h ^ 4 * s ^ 2) * vd 4 * vd 4 + (h ^ 4 * s ^ 2) * vd 8 * vd 8 + (h ^ 4 * s ^ 2) * vd 10 * vd 10 + (h ^ 4 * s ^ 2) * vd 14 * vd 14 + (h ^ 4 * s ^ 2) * vd 18 * vd 18) * hsq

/-- Splitting of the ORIGINAL density into the two left-hand groups. -/
theorem densitySplitC4060 (h s : ℝ) (u v ud vd : Fin 24 → ℝ) :
    h ^ 2 * s ^ 2 * density055 h s (maskU4060 u) (maskV4060 v) (maskU4060 ud) (maskV4060 vd)
      = h ^ 2 * s ^ 2 * ((∑ i : Fin 24, (aVec055 h s (maskU4060 u) (maskV4060 v) (maskU4060 ud) i) ^ 2)
        + (∑ i : Fin 24, (bVec055 h s (maskU4060 u) (maskV4060 v) (maskV4060 vd) i) ^ 2))
        + h ^ 2 * s ^ 2 * (pair24055 (maskU4060 u) (Gamma055 h s (aVec055 h s (maskU4060 u) (maskV4060 v) (maskU4060 ud)))
        + pair24055 (maskV4060 v) (Gamma055 h s (bVec055 h s (maskU4060 u) (maskV4060 v) (maskV4060 vd)))) := by
  simp only [density055]
  ring

/-- The block-C4 density identity (frozen statement, literal C4 masks). -/
theorem component4_density060 (h s : ℝ) (hh : 0 < h) (hh1 : h < 1) (hs : 0 < s)
    (hsq : s ^ 2 = 1 - h ^ 2) (u v ud vd : Fin 24 → ℝ) :
    density055 h s (maskU4060 u) (maskV4060 v) (maskU4060 ud) (maskV4060 vd)
      = p055 h * KWProjector054.sqNorm054 (cat055 (maskU4060 ud) (maskV4060 vd))
        + quad055 (V1055 h s) (cat055 (maskU4060 u) (maskV4060 v))
        + quad055 (Td1055 h s) (cat055 (maskU4060 u) (maskV4060 v))
        + 2 * pair055 (cat055 (maskU4060 ud) (maskV4060 vd))
              (T1055 h s (cat055 (maskU4060 u) (maskV4060 v))) := by
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hs0 : s ≠ 0 := ne_of_gt hs
  refine mul_left_cancel₀ (D058_ne_zero h s hh hs) ?_
  have hrhs : h ^ 2 * s ^ 2 * (p055 h * KWProjector054.sqNorm054 (cat055 (maskU4060 ud) (maskV4060 vd))
        + quad055 (V1055 h s) (cat055 (maskU4060 u) (maskV4060 v))
        + quad055 (Td1055 h s) (cat055 (maskU4060 u) (maskV4060 v))
        + 2 * pair055 (cat055 (maskU4060 ud) (maskV4060 vd))
              (T1055 h s (cat055 (maskU4060 u) (maskV4060 v))))
      = h ^ 2 * s ^ 2 * (p055 h * KWProjector054.sqNorm054 (cat055 (maskU4060 ud) (maskV4060 vd))
        + quad055 (V1055 h s) (cat055 (maskU4060 u) (maskV4060 v))
        + quad055 (Td1055 h s) (cat055 (maskU4060 u) (maskV4060 v)))
        + h ^ 2 * s ^ 2 * (2 * pair055 (cat055 (maskU4060 ud) (maskV4060 vd))
        (T1055 h s (cat055 (maskU4060 u) (maskV4060 v)))) := by
    ring
  rw [densitySplitC4060 h s u v ud vd, hrhs,
      c4Squares060 h s hh0 hs0 u v ud vd, c4Gamma060 h s hh0 hs0 u v ud vd,
      c4Quadratic060 h s hh0 hs0 u v ud vd, c4Pairing060 h s hh0 hs0 u v ud vd]
  exact c4Relation060 h s hsq u v ud vd

end KWBlocks060
