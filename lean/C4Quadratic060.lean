/-
Packet 060 -- Helper C, block C4: normalization 3 of 4 (`c4Quadratic060`).

`quadraticPolyC4060` is an EXPLICIT polynomial in h, s and the literal original profile
slots, generated from the ACCEPTED057 row formulas by the frozen
`computation/slotpoly060.py` (`block(4)`, exact Fraction arithmetic).  Generated
text is not evidence: the bridge below is checked by the pinned Lean binary
against the accepted rows and the frozen060 literal masks.

Route (accepted059 C1 method, unchanged): transport `D = h ^ 2 * s ^ 2` through
the ORIGINAL expression by `ring` (no `field_simp`, no invertibility assumed),
then rewrite every action atom with the accepted058 scaled row twins (`simp
only`, never `rw`), then the literal C4 mask rows, then `ring`.
-/
import ScaledSides058
import BlockMasks060

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace KWBlocks060

open KWDensity055 KWDensity056 KWDensity057 KWDensity058

noncomputable def quadraticPolyC4060 (h s : ℝ) (u v ud vd : Fin 24 → ℝ) : ℝ :=
  ((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) * u 5 * u 5 + ((-2 : ℝ) * s ^ 2 + (2 : ℝ) * h ^ 2 * s ^ 2 + (-4 : ℝ) * h ^ 4 * s ^ 2) * u 5 * u 7 + (h ^ 3 * s) * u 5 * u 11 + ((4 : ℝ) * h ^ 5 * s) * u 5 * u 13 + ((2 : ℝ) * s ^ 3 + (4 : ℝ) * h ^ 2 * s ^ 3) * u 5 * u 21 + ((-4 : ℝ) * h ^ 2 * s ^ 2) * u 5 * v 4 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 5 * v 8 + ((-2 : ℝ) * h ^ 3 * s) * u 5 * v 14 + ((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) * u 7 * u 7 + ((-4 : ℝ) * h ^ 5 * s) * u 7 * u 11 + ((-1 : ℝ) * h ^ 3 * s) * u 7 * u 13 + ((-2 : ℝ) * s ^ 3 + (-4 : ℝ) * h ^ 2 * s ^ 3) * u 7 * u 21 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 7 * v 4 + ((4 : ℝ) * h ^ 2 * s ^ 2) * u 7 * v 8 + ((-2 : ℝ) * h ^ 3 * s) * u 7 * v 10 + ((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-1 : ℝ) * h ^ 2 * s ^ 2 + (-2 : ℝ) * h ^ 4) * u 11 * u 11 + ((2 : ℝ) * s ^ 2 + (-6 : ℝ) * h ^ 2 * s ^ 2 + (-4 : ℝ) * h ^ 4 * s ^ 2) * u 11 * u 13 + ((-2 : ℝ) * s ^ 3) * u 11 * u 15 + ((4 : ℝ) * h ^ 3 * s ^ 2) * u 11 * u 21 + ((2 : ℝ) * h ^ 3 * s) * u 11 * v 8 + ((-4 : ℝ) * h ^ 2 * s ^ 2) * u 11 * v 10 + ((-4 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 2 * s ^ 2) * u 11 * v 14 + ((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-1 : ℝ) * h ^ 2 * s ^ 2 + (-2 : ℝ) * h ^ 4) * u 13 * u 13 + ((-2 : ℝ) * s ^ 3) * u 13 * u 15 + ((4 : ℝ) * h ^ 3 * s ^ 2) * u 13 * u 21 + ((2 : ℝ) * h ^ 3 * s) * u 13 * v 4 + ((4 : ℝ) * h ^ 2 + (-2 : ℝ) * h ^ 2 * s ^ 2) * u 13 * v 10 + ((4 : ℝ) * h ^ 2 * s ^ 2) * u 13 * v 14 + ((2 : ℝ) + (-3 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) * u 15 * u 15 + (h ^ 3 * s) * u 15 * u 21 + ((-2 : ℝ) * h ^ 3 * s) * u 15 * v 0 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 15 * v 18 + ((2 : ℝ) + (-2 : ℝ) * h ^ 2 + (-1 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4) * u 21 * u 21 + ((-4 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 2 * s ^ 2) * u 21 * v 0 + ((2 : ℝ) * h ^ 3 * s) * u 21 * v 18 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * ud 5 * ud 5 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * ud 7 * ud 7 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * ud 11 * ud 11 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * ud 13 * ud 13 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * ud 15 * ud 15 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * ud 21 * ud 21 + ((2 : ℝ) + (-2 : ℝ) * h ^ 2 + (-1 : ℝ) * h ^ 2 * s ^ 2 + (2 : ℝ) * h ^ 4) * v 0 * v 0 + ((2 : ℝ) * s ^ 3 + (4 : ℝ) * h ^ 2 * s ^ 3) * v 0 * v 4 + ((2 : ℝ) * s ^ 3 + (4 : ℝ) * h ^ 2 * s ^ 3) * v 0 * v 8 + ((4 : ℝ) * h ^ 3 * s ^ 2) * v 0 * v 10 + ((-4 : ℝ) * h ^ 3 * s ^ 2) * v 0 * v 14 + ((-1 : ℝ) * h ^ 3 * s) * v 0 * v 18 + ((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) * v 4 * v 4 + ((2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2 * s ^ 2 + (4 : ℝ) * h ^ 4 * s ^ 2) * v 4 * v 8 + (h ^ 3 * s) * v 4 * v 10 + ((-4 : ℝ) * h ^ 5 * s) * v 4 * v 14 + ((2 : ℝ) + h ^ 2 + (-2 : ℝ) * h ^ 4) * v 8 * v 8 + ((4 : ℝ) * h ^ 5 * s) * v 8 * v 10 + ((-1 : ℝ) * h ^ 3 * s) * v 8 * v 14 + ((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-1 : ℝ) * h ^ 2 * s ^ 2 + (-2 : ℝ) * h ^ 4) * v 10 * v 10 + ((-2 : ℝ) * s ^ 2 + (6 : ℝ) * h ^ 2 * s ^ 2 + (4 : ℝ) * h ^ 4 * s ^ 2) * v 10 * v 14 + ((2 : ℝ) * s ^ 3) * v 10 * v 18 + ((2 : ℝ) + (2 : ℝ) * h ^ 2 + (-1 : ℝ) * h ^ 2 * s ^ 2 + (-2 : ℝ) * h ^ 4) * v 14 * v 14 + ((-2 : ℝ) * s ^ 3) * v 14 * v 18 + ((2 : ℝ) + (-3 : ℝ) * h ^ 2 + (2 : ℝ) * h ^ 4) * v 18 * v 18 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * vd 0 * vd 0 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * vd 4 * vd 4 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * vd 8 * vd 8 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * vd 10 * vd 10 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * vd 14 * vd 14 + (h ^ 2 * s ^ 2 + (-1 : ℝ) * h ^ 4 * s ^ 2) * vd 18 * vd 18

/-- Transport of the lane multiplier through the original quadratic group
(pure `ring` after the literal 48-term expansion; no nonzero hypothesis). -/
theorem quadraticScaledC4060 (h s : ℝ) (u v ud vd : Fin 24 → ℝ) :
    h ^ 2 * s ^ 2 * (p055 h * KWProjector054.sqNorm054 (cat055 (maskU4060 ud) (maskV4060 vd))
        + quad055 (V1055 h s) (cat055 (maskU4060 u) (maskV4060 v))
        + quad055 (Td1055 h s) (cat055 (maskU4060 u) (maskV4060 v)))
      = h ^ 2 * s ^ 2 * p055 h * ((wC4060 ud vd 0) ^ 2 + (wC4060 ud vd 1) ^ 2 + (wC4060 ud vd 2) ^ 2 + (wC4060 ud vd 3) ^ 2 + (wC4060 ud vd 4) ^ 2 + (wC4060 ud vd 5) ^ 2 + (wC4060 ud vd 6) ^ 2 + (wC4060 ud vd 7) ^ 2 + (wC4060 ud vd 8) ^ 2 + (wC4060 ud vd 9) ^ 2 + (wC4060 ud vd 10) ^ 2 + (wC4060 ud vd 11) ^ 2 + (wC4060 ud vd 12) ^ 2 + (wC4060 ud vd 13) ^ 2 + (wC4060 ud vd 14) ^ 2 + (wC4060 ud vd 15) ^ 2 + (wC4060 ud vd 16) ^ 2 + (wC4060 ud vd 17) ^ 2 + (wC4060 ud vd 18) ^ 2 + (wC4060 ud vd 19) ^ 2 + (wC4060 ud vd 20) ^ 2 + (wC4060 ud vd 21) ^ 2 + (wC4060 ud vd 22) ^ 2 + (wC4060 ud vd 23) ^ 2 + (wC4060 ud vd 24) ^ 2 + (wC4060 ud vd 25) ^ 2 + (wC4060 ud vd 26) ^ 2 + (wC4060 ud vd 27) ^ 2 + (wC4060 ud vd 28) ^ 2 + (wC4060 ud vd 29) ^ 2 + (wC4060 ud vd 30) ^ 2 + (wC4060 ud vd 31) ^ 2 + (wC4060 ud vd 32) ^ 2 + (wC4060 ud vd 33) ^ 2 + (wC4060 ud vd 34) ^ 2 + (wC4060 ud vd 35) ^ 2 + (wC4060 ud vd 36) ^ 2 + (wC4060 ud vd 37) ^ 2 + (wC4060 ud vd 38) ^ 2 + (wC4060 ud vd 39) ^ 2 + (wC4060 ud vd 40) ^ 2 + (wC4060 ud vd 41) ^ 2 + (wC4060 ud vd 42) ^ 2 + (wC4060 ud vd 43) ^ 2 + (wC4060 ud vd 44) ^ 2 + (wC4060 ud vd 45) ^ 2 + (wC4060 ud vd 46) ^ 2 + (wC4060 ud vd 47) ^ 2)
        + (wC4060 u v 0 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 0) + wC4060 u v 1 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 1) + wC4060 u v 2 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 2) + wC4060 u v 3 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 3) + wC4060 u v 4 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 4) + wC4060 u v 5 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 5) + wC4060 u v 6 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 6) + wC4060 u v 7 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 7) + wC4060 u v 8 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 8) + wC4060 u v 9 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 9) + wC4060 u v 10 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 10) + wC4060 u v 11 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 11) + wC4060 u v 12 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 12) + wC4060 u v 13 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 13) + wC4060 u v 14 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 14) + wC4060 u v 15 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 15) + wC4060 u v 16 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 16) + wC4060 u v 17 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 17) + wC4060 u v 18 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 18) + wC4060 u v 19 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 19) + wC4060 u v 20 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 20) + wC4060 u v 21 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 21) + wC4060 u v 22 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 22) + wC4060 u v 23 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 23) + wC4060 u v 24 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 24) + wC4060 u v 25 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 25) + wC4060 u v 26 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 26) + wC4060 u v 27 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 27) + wC4060 u v 28 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 28) + wC4060 u v 29 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 29) + wC4060 u v 30 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 30) + wC4060 u v 31 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 31) + wC4060 u v 32 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 32) + wC4060 u v 33 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 33) + wC4060 u v 34 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 34) + wC4060 u v 35 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 35) + wC4060 u v 36 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 36) + wC4060 u v 37 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 37) + wC4060 u v 38 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 38) + wC4060 u v 39 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 39) + wC4060 u v 40 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 40) + wC4060 u v 41 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 41) + wC4060 u v 42 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 42) + wC4060 u v 43 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 43) + wC4060 u v 44 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 44) + wC4060 u v 45 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 45) + wC4060 u v 46 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 46) + wC4060 u v 47 * (h ^ 2 * s ^ 2 * V1055 h s (wC4060 u v) 47))
        + (wC4060 u v 0 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 0) + wC4060 u v 1 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 1) + wC4060 u v 2 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 2) + wC4060 u v 3 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 3) + wC4060 u v 4 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 4) + wC4060 u v 5 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 5) + wC4060 u v 6 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 6) + wC4060 u v 7 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 7) + wC4060 u v 8 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 8) + wC4060 u v 9 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 9) + wC4060 u v 10 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 10) + wC4060 u v 11 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 11) + wC4060 u v 12 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 12) + wC4060 u v 13 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 13) + wC4060 u v 14 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 14) + wC4060 u v 15 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 15) + wC4060 u v 16 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 16) + wC4060 u v 17 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 17) + wC4060 u v 18 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 18) + wC4060 u v 19 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 19) + wC4060 u v 20 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 20) + wC4060 u v 21 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 21) + wC4060 u v 22 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 22) + wC4060 u v 23 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 23) + wC4060 u v 24 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 24) + wC4060 u v 25 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 25) + wC4060 u v 26 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 26) + wC4060 u v 27 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 27) + wC4060 u v 28 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 28) + wC4060 u v 29 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 29) + wC4060 u v 30 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 30) + wC4060 u v 31 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 31) + wC4060 u v 32 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 32) + wC4060 u v 33 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 33) + wC4060 u v 34 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 34) + wC4060 u v 35 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 35) + wC4060 u v 36 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 36) + wC4060 u v 37 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 37) + wC4060 u v 38 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 38) + wC4060 u v 39 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 39) + wC4060 u v 40 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 40) + wC4060 u v 41 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 41) + wC4060 u v 42 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 42) + wC4060 u v 43 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 43) + wC4060 u v 44 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 44) + wC4060 u v 45 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 45) + wC4060 u v 46 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 46) + wC4060 u v 47 * (h ^ 2 * s ^ 2 * Td1055 h s (wC4060 u v) 47)) := by
  rw [cat_mask_wC4060 u v, cat_mask_wC4060 ud vd]
  simp only [p055, KWProjector054.sqNorm054, quad055, sum_univ_48_057]
  ring

/-- Frozen normalization statement 3 for block C4. -/
theorem c4Quadratic060 (h s : ℝ) (hh0 : h ≠ 0) (hs0 : s ≠ 0) (u v ud vd : Fin 24 → ℝ) :
    h ^ 2 * s ^ 2 * (p055 h * KWProjector054.sqNorm054 (cat055 (maskU4060 ud) (maskV4060 vd))
        + quad055 (V1055 h s) (cat055 (maskU4060 u) (maskV4060 v))
        + quad055 (Td1055 h s) (cat055 (maskU4060 u) (maskV4060 v)))
      = quadraticPolyC4060 h s u v ud vd := by
  rw [quadraticScaledC4060 h s u v ud vd]
  simp only [vS058_0 h s hh0 hs0 (wC4060 u v),
    vS058_1 h s hh0 hs0 (wC4060 u v),
    vS058_2 h s hh0 hs0 (wC4060 u v),
    vS058_3 h s hh0 hs0 (wC4060 u v),
    vS058_4 h s hh0 hs0 (wC4060 u v),
    vS058_5 h s hh0 hs0 (wC4060 u v),
    vS058_6 h s hh0 hs0 (wC4060 u v),
    vS058_7 h s hh0 hs0 (wC4060 u v),
    vS058_8 h s hh0 hs0 (wC4060 u v),
    vS058_9 h s hh0 hs0 (wC4060 u v),
    vS058_10 h s hh0 hs0 (wC4060 u v),
    vS058_11 h s hh0 hs0 (wC4060 u v),
    vS058_12 h s hh0 hs0 (wC4060 u v),
    vS058_13 h s hh0 hs0 (wC4060 u v),
    vS058_14 h s hh0 hs0 (wC4060 u v),
    vS058_15 h s hh0 hs0 (wC4060 u v),
    vS058_16 h s hh0 hs0 (wC4060 u v),
    vS058_17 h s hh0 hs0 (wC4060 u v),
    vS058_18 h s hh0 hs0 (wC4060 u v),
    vS058_19 h s hh0 hs0 (wC4060 u v),
    vS058_20 h s hh0 hs0 (wC4060 u v),
    vS058_21 h s hh0 hs0 (wC4060 u v),
    vS058_22 h s hh0 hs0 (wC4060 u v),
    vS058_23 h s hh0 hs0 (wC4060 u v),
    vS058_24 h s hh0 hs0 (wC4060 u v),
    vS058_25 h s hh0 hs0 (wC4060 u v),
    vS058_26 h s hh0 hs0 (wC4060 u v),
    vS058_27 h s hh0 hs0 (wC4060 u v),
    vS058_28 h s hh0 hs0 (wC4060 u v),
    vS058_29 h s hh0 hs0 (wC4060 u v),
    vS058_30 h s hh0 hs0 (wC4060 u v),
    vS058_31 h s hh0 hs0 (wC4060 u v),
    vS058_32 h s hh0 hs0 (wC4060 u v),
    vS058_33 h s hh0 hs0 (wC4060 u v),
    vS058_34 h s hh0 hs0 (wC4060 u v),
    vS058_35 h s hh0 hs0 (wC4060 u v),
    vS058_36 h s hh0 hs0 (wC4060 u v),
    vS058_37 h s hh0 hs0 (wC4060 u v),
    vS058_38 h s hh0 hs0 (wC4060 u v),
    vS058_39 h s hh0 hs0 (wC4060 u v),
    vS058_40 h s hh0 hs0 (wC4060 u v),
    vS058_41 h s hh0 hs0 (wC4060 u v),
    vS058_42 h s hh0 hs0 (wC4060 u v),
    vS058_43 h s hh0 hs0 (wC4060 u v),
    vS058_44 h s hh0 hs0 (wC4060 u v),
    vS058_45 h s hh0 hs0 (wC4060 u v),
    vS058_46 h s hh0 hs0 (wC4060 u v),
    vS058_47 h s hh0 hs0 (wC4060 u v),
    tdS058_0 h s hh0 hs0 (wC4060 u v),
    tdS058_1 h s hh0 hs0 (wC4060 u v),
    tdS058_2 h s hh0 hs0 (wC4060 u v),
    tdS058_3 h s hh0 hs0 (wC4060 u v),
    tdS058_4 h s hh0 hs0 (wC4060 u v),
    tdS058_5 h s hh0 hs0 (wC4060 u v),
    tdS058_6 h s hh0 hs0 (wC4060 u v),
    tdS058_7 h s hh0 hs0 (wC4060 u v),
    tdS058_8 h s hh0 hs0 (wC4060 u v),
    tdS058_9 h s hh0 hs0 (wC4060 u v),
    tdS058_10 h s hh0 hs0 (wC4060 u v),
    tdS058_11 h s hh0 hs0 (wC4060 u v),
    tdS058_12 h s hh0 hs0 (wC4060 u v),
    tdS058_13 h s hh0 hs0 (wC4060 u v),
    tdS058_14 h s hh0 hs0 (wC4060 u v),
    tdS058_15 h s hh0 hs0 (wC4060 u v),
    tdS058_16 h s hh0 hs0 (wC4060 u v),
    tdS058_17 h s hh0 hs0 (wC4060 u v),
    tdS058_18 h s hh0 hs0 (wC4060 u v),
    tdS058_19 h s hh0 hs0 (wC4060 u v),
    tdS058_20 h s hh0 hs0 (wC4060 u v),
    tdS058_21 h s hh0 hs0 (wC4060 u v),
    tdS058_22 h s hh0 hs0 (wC4060 u v),
    tdS058_23 h s hh0 hs0 (wC4060 u v),
    tdS058_24 h s hh0 hs0 (wC4060 u v),
    tdS058_25 h s hh0 hs0 (wC4060 u v),
    tdS058_26 h s hh0 hs0 (wC4060 u v),
    tdS058_27 h s hh0 hs0 (wC4060 u v),
    tdS058_28 h s hh0 hs0 (wC4060 u v),
    tdS058_29 h s hh0 hs0 (wC4060 u v),
    tdS058_30 h s hh0 hs0 (wC4060 u v),
    tdS058_31 h s hh0 hs0 (wC4060 u v),
    tdS058_32 h s hh0 hs0 (wC4060 u v),
    tdS058_33 h s hh0 hs0 (wC4060 u v),
    tdS058_34 h s hh0 hs0 (wC4060 u v),
    tdS058_35 h s hh0 hs0 (wC4060 u v),
    tdS058_36 h s hh0 hs0 (wC4060 u v),
    tdS058_37 h s hh0 hs0 (wC4060 u v),
    tdS058_38 h s hh0 hs0 (wC4060 u v),
    tdS058_39 h s hh0 hs0 (wC4060 u v),
    tdS058_40 h s hh0 hs0 (wC4060 u v),
    tdS058_41 h s hh0 hs0 (wC4060 u v),
    tdS058_42 h s hh0 hs0 (wC4060 u v),
    tdS058_43 h s hh0 hs0 (wC4060 u v),
    tdS058_44 h s hh0 hs0 (wC4060 u v),
    tdS058_45 h s hh0 hs0 (wC4060 u v),
    tdS058_46 h s hh0 hs0 (wC4060 u v),
    tdS058_47 h s hh0 hs0 (wC4060 u v)]
  simp only [wc4_row060_0, wc4_row060_1, wc4_row060_2, wc4_row060_3, wc4_row060_4, wc4_row060_5, wc4_row060_6, wc4_row060_7, wc4_row060_8, wc4_row060_9, wc4_row060_10, wc4_row060_11, wc4_row060_12, wc4_row060_13, wc4_row060_14, wc4_row060_15, wc4_row060_16, wc4_row060_17, wc4_row060_18, wc4_row060_19, wc4_row060_20, wc4_row060_21, wc4_row060_22, wc4_row060_23, wc4_row060_24, wc4_row060_25, wc4_row060_26, wc4_row060_27, wc4_row060_28, wc4_row060_29, wc4_row060_30, wc4_row060_31, wc4_row060_32, wc4_row060_33, wc4_row060_34, wc4_row060_35, wc4_row060_36, wc4_row060_37, wc4_row060_38, wc4_row060_39, wc4_row060_40, wc4_row060_41, wc4_row060_42, wc4_row060_43, wc4_row060_44, wc4_row060_45, wc4_row060_46, wc4_row060_47]
  simp only [p055, quadraticPolyC4060]
  ring

end KWBlocks060
