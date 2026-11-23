/-
Packet 060 -- Helper B (block C3): normalization 3, `c3Quadratic060`.

Block C3 masks: `U = maskU3060 u` (slots 2,6,12,16,20,22), `V = maskV3060 v`
(slots 1,3,9,17,19,23), likewise `Ud`, `Vd`; `D = h ^ 2 * s ^ 2`.
`quadraticPolyC3060` is an EXPLICIT polynomial in h, s and the literal profile slots,
generated from the ACCEPTED057 rows by the frozen `computation/slotpoly060.py`
(exact Fraction arithmetic).  Generated text is not evidence: the bridge below
is checked by the pinned Lean binary against the accepted rows and the frozen
`BlockMasks060` rfl rows.  Route mirrors accepted059 C1 exactly: `ring`
transport of `D` (no field_simp, no invertibility), accepted058 scaled twins,
literal mask/concatenation rows, `ring`.
-/
import ScaledSides058
import BlockMasks060

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace KWBlocks060

open KWDensity055 KWDensity056 KWDensity057 KWDensity058

noncomputable def quadraticPolyC3060 (h s : ℝ) (u v ud vd : Fin 24 → ℝ) : ℝ :=
  ((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-1 : ℝ) * h ^ 2 * s ^ 2 + (-2 : ℝ) * h ^ 4) * u 2 * u 2 + ((-2 : ℝ) * s ^ 3 + (-4 : ℝ) * h ^ 2 * s ^ 3) * u 2 * u 6 + ((4 : ℝ) * h ^ 3 * s ^ 2) * u 2 * u 12 + ((4 : ℝ) * h ^ 3 * s) * u 2 * u 16 + ((-1 : ℝ) * h ^ 3 * s) * u 2 * u 20 + ((-2 : ℝ) * s ^ 2 + (2 : ℝ) * h ^ 2 * s ^ 2) * u 2 * u 22 + ((-4 : ℝ) * h ^ 2 * s ^ 2) * u 2 * v 1 + ((2 : ℝ) * h ^ 3 * s) * u 2 * v 17 + ((4 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 2 * s ^ 2) * u 2 * v 23 + ((2 : ℝ) + (-3 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) * u 6 * u 6 + ((-1 : ℝ) * h ^ 3 * s) * u 6 * u 12 + ((2 : ℝ) * s ^ 3 + (4 : ℝ) * h ^ 2 * s ^ 3) * u 6 * u 22 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 6 * v 3 + ((-2 : ℝ) * h ^ 3 * s) * u 6 * v 9 + ((2 : ℝ) + (-2 : ℝ) * h ^ 2 + (-1 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4) * u 12 * u 12 + ((2 : ℝ) * s ^ 3) * u 12 * u 16 + ((2 : ℝ) * s ^ 3) * u 12 * u 20 + ((-4 : ℝ) * h ^ 3 * s ^ 2) * u 12 * u 22 + ((2 : ℝ) * h ^ 3 * s) * u 12 * v 3 + ((4 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 2 * s ^ 2) * u 12 * v 9 + ((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) * u 16 * u 16 + ((2 : ℝ) * s ^ 2 + (-6 : ℝ) * h ^ 2 * s ^ 2) * u 16 * u 20 + (h ^ 3 * s) * u 16 * u 22 + ((-2 : ℝ) * h ^ 3 * s) * u 16 * v 1 + ((4 : ℝ) * h ^ 2 * s ^ 2) * u 16 * v 17 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 16 * v 19 + ((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) * u 20 * u 20 + ((-4 : ℝ) * h ^ 3 * s) * u 20 * u 22 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 20 * v 17 + ((-4 : ℝ) * h ^ 2 * s ^ 2) * u 20 * v 19 + ((-2 : ℝ) * h ^ 3 * s) * u 20 * v 23 + ((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-1 : ℝ) * h ^ 2 * s ^ 2 + (-2 : ℝ) * h ^ 4) * u 22 * u 22 + ((-4 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 2 * s ^ 2) * u 22 * v 1 + ((2 : ℝ) * h ^ 3 * s) * u 22 * v 19 + ((4 : ℝ) * h ^ 2 * s ^ 2) * u 22 * v 23 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * ud 2 * ud 2 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * ud 6 * ud 6 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * ud 12 * ud 12 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * ud 16 * ud 16 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * ud 20 * ud 20 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * ud 22 * ud 22 + ((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-1 : ℝ) * h ^ 2 * s ^ 2 + (-2 : ℝ) * h ^ 4) * v 1 * v 1 + ((-2 : ℝ) * s ^ 3 + (-4 : ℝ) * h ^ 2 * s ^ 3) * v 1 * v 3 + ((-4 : ℝ) * h ^ 3 * s ^ 2) * v 1 * v 9 + ((-4 : ℝ) * h ^ 3 * s) * v 1 * v 17 + ((-1 : ℝ) * h ^ 3 * s) * v 1 * v 19 + ((2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2 * s ^ 2) * v 1 * v 23 + ((2 : ℝ) + (-3 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) * v 3 * v 3 + (h ^ 3 * s) * v 3 * v 9 + ((-2 : ℝ) * s ^ 3 + (-4 : ℝ) * h ^ 2 * s ^ 3) * v 3 * v 23 + ((2 : ℝ) + (-2 : ℝ) * h ^ 2 + (-1 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4) * v 9 * v 9 + ((2 : ℝ) * s ^ 3) * v 9 * v 17 + ((-2 : ℝ) * s ^ 3) * v 9 * v 19 + ((-4 : ℝ) * h ^ 3 * s ^ 2) * v 9 * v 23 + ((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) * v 17 * v 17 + ((-2 : ℝ) * s ^ 2 + (6 : ℝ) * h ^ 2 * s ^ 2) * v 17 * v 19 + (h ^ 3 * s) * v 17 * v 23 + ((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) * v 19 * v 19 + ((4 : ℝ) * h ^ 3 * s) * v 19 * v 23 + ((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-1 : ℝ) * h ^ 2 * s ^ 2 + (-2 : ℝ) * h ^ 4) * v 23 * v 23 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * vd 1 * vd 1 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * vd 3 * vd 3 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * vd 9 * vd 9 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * vd 17 * vd 17 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * vd 19 * vd 19 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * vd 23 * vd 23

theorem quadraticScaledC3060 (h s : ℝ) (u v ud vd : Fin 24 → ℝ) :
    h ^ 2 * s ^ 2 * (p055 h * KWProjector054.sqNorm054 (cat055 (maskU3060 ud) (maskV3060 vd))
        + quad055 (V1055 h s) (cat055 (maskU3060 u) (maskV3060 v))
        + quad055 (Td1055 h s) (cat055 (maskU3060 u) (maskV3060 v)))
      = h ^ 2 * s ^ 2 * p055 h * ((wC3060 ud vd 0) ^ 2 + (wC3060 ud vd 1) ^ 2 + (wC3060 ud vd 2) ^ 2 + (wC3060 ud vd 3) ^ 2 + (wC3060 ud vd 4) ^ 2 + (wC3060 ud vd 5) ^ 2 + (wC3060 ud vd 6) ^ 2 + (wC3060 ud vd 7) ^ 2 + (wC3060 ud vd 8) ^ 2 + (wC3060 ud vd 9) ^ 2 + (wC3060 ud vd 10) ^ 2 + (wC3060 ud vd 11) ^ 2 + (wC3060 ud vd 12) ^ 2 + (wC3060 ud vd 13) ^ 2 + (wC3060 ud vd 14) ^ 2 + (wC3060 ud vd 15) ^ 2 + (wC3060 ud vd 16) ^ 2 + (wC3060 ud vd 17) ^ 2 + (wC3060 ud vd 18) ^ 2 + (wC3060 ud vd 19) ^ 2 + (wC3060 ud vd 20) ^ 2 + (wC3060 ud vd 21) ^ 2 + (wC3060 ud vd 22) ^ 2 + (wC3060 ud vd 23) ^ 2 + (wC3060 ud vd 24) ^ 2 + (wC3060 ud vd 25) ^ 2 + (wC3060 ud vd 26) ^ 2 + (wC3060 ud vd 27) ^ 2 + (wC3060 ud vd 28) ^ 2 + (wC3060 ud vd 29) ^ 2 + (wC3060 ud vd 30) ^ 2 + (wC3060 ud vd 31) ^ 2 + (wC3060 ud vd 32) ^ 2 + (wC3060 ud vd 33) ^ 2 + (wC3060 ud vd 34) ^ 2 + (wC3060 ud vd 35) ^ 2 + (wC3060 ud vd 36) ^ 2 + (wC3060 ud vd 37) ^ 2 + (wC3060 ud vd 38) ^ 2 + (wC3060 ud vd 39) ^ 2 + (wC3060 ud vd 40) ^ 2 + (wC3060 ud vd 41) ^ 2 + (wC3060 ud vd 42) ^ 2 + (wC3060 ud vd 43) ^ 2 + (wC3060 ud vd 44) ^ 2 + (wC3060 ud vd 45) ^ 2 + (wC3060 ud vd 46) ^ 2 + (wC3060 ud vd 47) ^ 2)
        + (wC3060 u v 0 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 0) + wC3060 u v 1 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 1) + wC3060 u v 2 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 2) + wC3060 u v 3 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 3) + wC3060 u v 4 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 4) + wC3060 u v 5 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 5) + wC3060 u v 6 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 6) + wC3060 u v 7 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 7) + wC3060 u v 8 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 8) + wC3060 u v 9 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 9) + wC3060 u v 10 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 10) + wC3060 u v 11 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 11) + wC3060 u v 12 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 12) + wC3060 u v 13 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 13) + wC3060 u v 14 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 14) + wC3060 u v 15 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 15) + wC3060 u v 16 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 16) + wC3060 u v 17 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 17) + wC3060 u v 18 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 18) + wC3060 u v 19 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 19) + wC3060 u v 20 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 20) + wC3060 u v 21 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 21) + wC3060 u v 22 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 22) + wC3060 u v 23 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 23) + wC3060 u v 24 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 24) + wC3060 u v 25 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 25) + wC3060 u v 26 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 26) + wC3060 u v 27 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 27) + wC3060 u v 28 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 28) + wC3060 u v 29 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 29) + wC3060 u v 30 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 30) + wC3060 u v 31 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 31) + wC3060 u v 32 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 32) + wC3060 u v 33 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 33) + wC3060 u v 34 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 34) + wC3060 u v 35 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 35) + wC3060 u v 36 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 36) + wC3060 u v 37 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 37) + wC3060 u v 38 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 38) + wC3060 u v 39 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 39) + wC3060 u v 40 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 40) + wC3060 u v 41 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 41) + wC3060 u v 42 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 42) + wC3060 u v 43 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 43) + wC3060 u v 44 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 44) + wC3060 u v 45 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 45) + wC3060 u v 46 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 46) + wC3060 u v 47 * (h ^ 2 * s ^ 2 * V1055 h s (wC3060 u v) 47))
        + (wC3060 u v 0 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 0) + wC3060 u v 1 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 1) + wC3060 u v 2 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 2) + wC3060 u v 3 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 3) + wC3060 u v 4 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 4) + wC3060 u v 5 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 5) + wC3060 u v 6 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 6) + wC3060 u v 7 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 7) + wC3060 u v 8 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 8) + wC3060 u v 9 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 9) + wC3060 u v 10 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 10) + wC3060 u v 11 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 11) + wC3060 u v 12 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 12) + wC3060 u v 13 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 13) + wC3060 u v 14 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 14) + wC3060 u v 15 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 15) + wC3060 u v 16 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 16) + wC3060 u v 17 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 17) + wC3060 u v 18 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 18) + wC3060 u v 19 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 19) + wC3060 u v 20 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 20) + wC3060 u v 21 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 21) + wC3060 u v 22 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 22) + wC3060 u v 23 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 23) + wC3060 u v 24 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 24) + wC3060 u v 25 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 25) + wC3060 u v 26 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 26) + wC3060 u v 27 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 27) + wC3060 u v 28 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 28) + wC3060 u v 29 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 29) + wC3060 u v 30 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 30) + wC3060 u v 31 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 31) + wC3060 u v 32 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 32) + wC3060 u v 33 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 33) + wC3060 u v 34 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 34) + wC3060 u v 35 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 35) + wC3060 u v 36 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 36) + wC3060 u v 37 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 37) + wC3060 u v 38 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 38) + wC3060 u v 39 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 39) + wC3060 u v 40 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 40) + wC3060 u v 41 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 41) + wC3060 u v 42 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 42) + wC3060 u v 43 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 43) + wC3060 u v 44 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 44) + wC3060 u v 45 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 45) + wC3060 u v 46 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 46) + wC3060 u v 47 * (h ^ 2 * s ^ 2 * Td1055 h s (wC3060 u v) 47)) := by
  rw [cat_mask_wC3060 u v, cat_mask_wC3060 ud vd]
  simp only [p055, KWProjector054.sqNorm054, quad055, sum_univ_48_057]
  ring

theorem c3Quadratic060 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (u v ud vd : Fin 24 → ℝ) :
    h ^ 2 * s ^ 2 * (p055 h * KWProjector054.sqNorm054 (cat055 (maskU3060 ud) (maskV3060 vd))
        + quad055 (V1055 h s) (cat055 (maskU3060 u) (maskV3060 v))
        + quad055 (Td1055 h s) (cat055 (maskU3060 u) (maskV3060 v)))
      = quadraticPolyC3060 h s u v ud vd := by
  rw [quadraticScaledC3060 h s u v ud vd]
  simp only [vS058_0 h s hh0 hs0 (wC3060 u v),
    vS058_1 h s hh0 hs0 (wC3060 u v),
    vS058_2 h s hh0 hs0 (wC3060 u v),
    vS058_3 h s hh0 hs0 (wC3060 u v),
    vS058_4 h s hh0 hs0 (wC3060 u v),
    vS058_5 h s hh0 hs0 (wC3060 u v),
    vS058_6 h s hh0 hs0 (wC3060 u v),
    vS058_7 h s hh0 hs0 (wC3060 u v),
    vS058_8 h s hh0 hs0 (wC3060 u v),
    vS058_9 h s hh0 hs0 (wC3060 u v),
    vS058_10 h s hh0 hs0 (wC3060 u v),
    vS058_11 h s hh0 hs0 (wC3060 u v),
    vS058_12 h s hh0 hs0 (wC3060 u v),
    vS058_13 h s hh0 hs0 (wC3060 u v),
    vS058_14 h s hh0 hs0 (wC3060 u v),
    vS058_15 h s hh0 hs0 (wC3060 u v),
    vS058_16 h s hh0 hs0 (wC3060 u v),
    vS058_17 h s hh0 hs0 (wC3060 u v),
    vS058_18 h s hh0 hs0 (wC3060 u v),
    vS058_19 h s hh0 hs0 (wC3060 u v),
    vS058_20 h s hh0 hs0 (wC3060 u v),
    vS058_21 h s hh0 hs0 (wC3060 u v),
    vS058_22 h s hh0 hs0 (wC3060 u v),
    vS058_23 h s hh0 hs0 (wC3060 u v),
    vS058_24 h s hh0 hs0 (wC3060 u v),
    vS058_25 h s hh0 hs0 (wC3060 u v),
    vS058_26 h s hh0 hs0 (wC3060 u v),
    vS058_27 h s hh0 hs0 (wC3060 u v),
    vS058_28 h s hh0 hs0 (wC3060 u v),
    vS058_29 h s hh0 hs0 (wC3060 u v),
    vS058_30 h s hh0 hs0 (wC3060 u v),
    vS058_31 h s hh0 hs0 (wC3060 u v),
    vS058_32 h s hh0 hs0 (wC3060 u v),
    vS058_33 h s hh0 hs0 (wC3060 u v),
    vS058_34 h s hh0 hs0 (wC3060 u v),
    vS058_35 h s hh0 hs0 (wC3060 u v),
    vS058_36 h s hh0 hs0 (wC3060 u v),
    vS058_37 h s hh0 hs0 (wC3060 u v),
    vS058_38 h s hh0 hs0 (wC3060 u v),
    vS058_39 h s hh0 hs0 (wC3060 u v),
    vS058_40 h s hh0 hs0 (wC3060 u v),
    vS058_41 h s hh0 hs0 (wC3060 u v),
    vS058_42 h s hh0 hs0 (wC3060 u v),
    vS058_43 h s hh0 hs0 (wC3060 u v),
    vS058_44 h s hh0 hs0 (wC3060 u v),
    vS058_45 h s hh0 hs0 (wC3060 u v),
    vS058_46 h s hh0 hs0 (wC3060 u v),
    vS058_47 h s hh0 hs0 (wC3060 u v),
    tdS058_0 h s hh0 hs0 (wC3060 u v),
    tdS058_1 h s hh0 hs0 (wC3060 u v),
    tdS058_2 h s hh0 hs0 (wC3060 u v),
    tdS058_3 h s hh0 hs0 (wC3060 u v),
    tdS058_4 h s hh0 hs0 (wC3060 u v),
    tdS058_5 h s hh0 hs0 (wC3060 u v),
    tdS058_6 h s hh0 hs0 (wC3060 u v),
    tdS058_7 h s hh0 hs0 (wC3060 u v),
    tdS058_8 h s hh0 hs0 (wC3060 u v),
    tdS058_9 h s hh0 hs0 (wC3060 u v),
    tdS058_10 h s hh0 hs0 (wC3060 u v),
    tdS058_11 h s hh0 hs0 (wC3060 u v),
    tdS058_12 h s hh0 hs0 (wC3060 u v),
    tdS058_13 h s hh0 hs0 (wC3060 u v),
    tdS058_14 h s hh0 hs0 (wC3060 u v),
    tdS058_15 h s hh0 hs0 (wC3060 u v),
    tdS058_16 h s hh0 hs0 (wC3060 u v),
    tdS058_17 h s hh0 hs0 (wC3060 u v),
    tdS058_18 h s hh0 hs0 (wC3060 u v),
    tdS058_19 h s hh0 hs0 (wC3060 u v),
    tdS058_20 h s hh0 hs0 (wC3060 u v),
    tdS058_21 h s hh0 hs0 (wC3060 u v),
    tdS058_22 h s hh0 hs0 (wC3060 u v),
    tdS058_23 h s hh0 hs0 (wC3060 u v),
    tdS058_24 h s hh0 hs0 (wC3060 u v),
    tdS058_25 h s hh0 hs0 (wC3060 u v),
    tdS058_26 h s hh0 hs0 (wC3060 u v),
    tdS058_27 h s hh0 hs0 (wC3060 u v),
    tdS058_28 h s hh0 hs0 (wC3060 u v),
    tdS058_29 h s hh0 hs0 (wC3060 u v),
    tdS058_30 h s hh0 hs0 (wC3060 u v),
    tdS058_31 h s hh0 hs0 (wC3060 u v),
    tdS058_32 h s hh0 hs0 (wC3060 u v),
    tdS058_33 h s hh0 hs0 (wC3060 u v),
    tdS058_34 h s hh0 hs0 (wC3060 u v),
    tdS058_35 h s hh0 hs0 (wC3060 u v),
    tdS058_36 h s hh0 hs0 (wC3060 u v),
    tdS058_37 h s hh0 hs0 (wC3060 u v),
    tdS058_38 h s hh0 hs0 (wC3060 u v),
    tdS058_39 h s hh0 hs0 (wC3060 u v),
    tdS058_40 h s hh0 hs0 (wC3060 u v),
    tdS058_41 h s hh0 hs0 (wC3060 u v),
    tdS058_42 h s hh0 hs0 (wC3060 u v),
    tdS058_43 h s hh0 hs0 (wC3060 u v),
    tdS058_44 h s hh0 hs0 (wC3060 u v),
    tdS058_45 h s hh0 hs0 (wC3060 u v),
    tdS058_46 h s hh0 hs0 (wC3060 u v),
    tdS058_47 h s hh0 hs0 (wC3060 u v)]
  simp only [wc3_row060_0, wc3_row060_1, wc3_row060_2, wc3_row060_3, wc3_row060_4, wc3_row060_5, wc3_row060_6, wc3_row060_7, wc3_row060_8, wc3_row060_9, wc3_row060_10, wc3_row060_11, wc3_row060_12, wc3_row060_13, wc3_row060_14, wc3_row060_15, wc3_row060_16, wc3_row060_17, wc3_row060_18, wc3_row060_19, wc3_row060_20, wc3_row060_21, wc3_row060_22, wc3_row060_23, wc3_row060_24, wc3_row060_25, wc3_row060_26, wc3_row060_27, wc3_row060_28, wc3_row060_29, wc3_row060_30, wc3_row060_31, wc3_row060_32, wc3_row060_33, wc3_row060_34, wc3_row060_35, wc3_row060_36, wc3_row060_37, wc3_row060_38, wc3_row060_39, wc3_row060_40, wc3_row060_41, wc3_row060_42, wc3_row060_43, wc3_row060_44, wc3_row060_45, wc3_row060_46, wc3_row060_47]
  simp only [p055, quadraticPolyC3060]
  ring

end KWBlocks060
