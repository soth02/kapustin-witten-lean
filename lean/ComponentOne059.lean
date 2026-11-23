/-
Packet 059 -- ASSEMBLY of the unchanged first-block (C1) density identity from
four SEPARATELY COMPILED normalizations.

  `c1Squares059`   (helper lane A)   : D * (sum of the 24 a-squares and 24 b-squares)
  `c1Gamma059`     (helper lane B)   : D * (both signed Gamma pairings)
  `c1Quadratic059` (parent)          : D * (p055 norm + the two quadratic forms)
  `c1Pairing059`   (parent)          : D * (twice the transport pairing)

Each is `D = h ^ 2 * s ^ 2` times an ORIGINAL group, equal to an explicit
polynomial in h, s and the literal original profile slots.  This file adds the
two remaining steps:

  `c1Relation059`         : squaresPoly059 + gammaPoly059
                            = quadraticPoly059 + pairingPoly059, under the same
                            `s ^ 2 = 1 - h ^ 2`.  This is the ONLY place the
                            h/s relation is used; the four normalizations are
                            unconditional polynomial identities.
  `component1_density059` : the unscaled target, recovered from the scaled
                            identity by the proved nonzero multiplier
                            `D058_ne_zero`.

The statement of `component1_density059` is byte-identical to submitted058
`KWDensity058.component1_density058` except for the namespace and the name.
-/
import C1Squares059
import C1Gamma059
import C1Quadratic059
import C1Pairing059

set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
set_option profiler true

namespace KWDensity059

open KWDensity055 KWDensity056 KWDensity057 KWDensity058

/-- The polynomial relation between the four normalized groups.

MEASURED ROUTE CHANGE, twice.  (1) The packet-058 route `ring_nf` + literal
`s`-ladder + `ring` did NOT finish on these four polynomial bodies:
`probes/RelationProbe059.lean` timed out at 248.3 s with the log showing only
"parsing took 260ms" (`build/parent/RelationProbe059.receipt.json`).  (2) The
cofactor route with `simp only [<the four defs>]` failed differently:
`probes/RelationCert059.lean` reported "simp failed, maximum number of steps
exceeded" while its `ring` step took only 44.5 s
(`build/parent/RelationCert059.log`).  So the cost is in UNFOLDING the four
generated definitions, not in the polynomial arithmetic, and `unfold` --
delta-reduction without a simp traversal -- is what this proof uses. -/
theorem c1Relation059 (h s : ℝ) (hsq : s ^ 2 = 1 - h ^ 2) (u v ud vd : Fin 24 → ℝ) :
    squaresPoly059 h s u v ud vd + gammaPoly059 h s u v ud vd
      = quadraticPoly059 h s u v ud vd + pairingPoly059 h s u v ud vd := by
  unfold squaresPoly059 gammaPoly059 quadraticPoly059 pairingPoly059
  -- the cofactor is inlined, not a definition: `ring1` inside
  -- `linear_combination` must see the polynomial, not an opaque constant.
  linear_combination (((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * u 0 * u 0 + ((-4 : ℝ) * h * s ^ 2) * u 0 * u 10 + ((4 : ℝ) * h * s ^ 2) * u 0 * u 14 + (h ^ 3 * s ^ 2) * u 0 * ud 0 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 0 * ud 10 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 0 * ud 14 + ((-2 : ℝ) * h ^ 2 * s) * u 0 * ud 18 + ((2 : ℝ) * h ^ 2 * s) * u 0 * vd 15 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 4 * u 4 + ((2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2 * s ^ 2) * u 4 * u 8 + ((2 : ℝ) * h * s + (4 : ℝ) * h ^ 3 * s) * u 4 * u 14 + (h ^ 3 * s ^ 2) * u 4 * ud 4 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 4 * ud 8 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 4 * ud 18 + ((-2 : ℝ) * h ^ 2 * s) * u 4 * vd 13 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 8 * u 8 + ((-2 : ℝ) * h * s + (-4 : ℝ) * h ^ 3 * s) * u 8 * u 10 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 8 * ud 4 + (h ^ 3 * s ^ 2) * u 8 * ud 8 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 8 * ud 18 + ((-2 : ℝ) * h ^ 2 * s) * u 8 * vd 11 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 10 * u 10 + ((-2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2 * s ^ 2) * u 10 * u 14 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 10 * ud 0 + ((2 : ℝ) * h ^ 2 * s) * u 10 * ud 4 + (h ^ 3 * s ^ 2) * u 10 * ud 10 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 10 * ud 14 + ((2 : ℝ) * h ^ 2 * s) * u 10 * vd 7 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * u 14 * u 14 + ((2 : ℝ) * h ^ 2 * s ^ 2) * u 14 * ud 0 + ((-2 : ℝ) * h ^ 2 * s) * u 14 * ud 8 + ((-2 : ℝ) * h ^ 3 * s ^ 2) * u 14 * ud 10 + (h ^ 3 * s ^ 2) * u 14 * ud 14 + ((2 : ℝ) * h ^ 2 * s) * u 14 * vd 5 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * u 18 * u 18 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 18 * ud 4 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * u 18 * ud 8 + (h ^ 3 * s ^ 2) * u 18 * ud 18 + ((-2 : ℝ) * h ^ 2 * s) * u 18 * vd 21 + (h ^ 4 * s ^ 2) * ud 0 * ud 0 + ((2 : ℝ) * h ^ 2 * s) * ud 0 * v 15 + (h ^ 4 * s ^ 2) * ud 4 * ud 4 + ((-2 : ℝ) * h ^ 2 * s) * ud 4 * v 13 + (h ^ 4 * s ^ 2) * ud 8 * ud 8 + ((-2 : ℝ) * h ^ 2 * s) * ud 8 * v 11 + (h ^ 4 * s ^ 2) * ud 10 * ud 10 + ((2 : ℝ) * h ^ 2 * s) * ud 10 * v 7 + (h ^ 4 * s ^ 2) * ud 14 * ud 14 + ((2 : ℝ) * h ^ 2 * s) * ud 14 * v 5 + (h ^ 4 * s ^ 2) * ud 18 * ud 18 + ((-2 : ℝ) * h ^ 2 * s) * ud 18 * v 21 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 5 * v 5 + ((-2 : ℝ) * s ^ 2 + (2 : ℝ) * h ^ 2 * s ^ 2) * v 5 * v 7 + ((-2 : ℝ) * h * s + (-4 : ℝ) * h ^ 3 * s) * v 5 * v 13 + (h ^ 3 * s ^ 2) * v 5 * vd 5 + ((2 : ℝ) * h ^ 3 * s ^ 2) * v 5 * vd 7 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 5 * vd 15 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 7 * v 7 + ((2 : ℝ) * h * s + (4 : ℝ) * h ^ 3 * s) * v 7 * v 11 + ((2 : ℝ) * h ^ 3 * s ^ 2) * v 7 * vd 5 + (h ^ 3 * s ^ 2) * v 7 * vd 7 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 7 * vd 15 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 11 * v 11 + ((2 : ℝ) * s ^ 2 + (2 : ℝ) * h ^ 2 * s ^ 2) * v 11 * v 13 + ((-4 : ℝ) * h * s ^ 2) * v 11 * v 21 + ((2 : ℝ) * h ^ 2 * s) * v 11 * vd 5 + (h ^ 3 * s ^ 2) * v 11 * vd 11 + ((2 : ℝ) * h ^ 3 * s ^ 2) * v 11 * vd 13 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 11 * vd 21 + ((2 : ℝ) + s ^ 2 + (2 : ℝ) * h ^ 2 + h ^ 2 * s ^ 2) * v 13 * v 13 + ((-4 : ℝ) * h * s ^ 2) * v 13 * v 21 + ((-2 : ℝ) * h ^ 2 * s) * v 13 * vd 7 + ((2 : ℝ) * h ^ 3 * s ^ 2) * v 13 * vd 11 + (h ^ 3 * s ^ 2) * v 13 * vd 13 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 13 * vd 21 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * v 15 * v 15 + ((2 : ℝ) * h ^ 2 * s ^ 2) * v 15 * vd 5 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 15 * vd 7 + (h ^ 3 * s ^ 2) * v 15 * vd 15 + ((2 : ℝ) + (2 : ℝ) * s ^ 2 + (-2 : ℝ) * h ^ 2) * v 21 * v 21 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 21 * vd 11 + ((-2 : ℝ) * h ^ 2 * s ^ 2) * v 21 * vd 13 + ((2 : ℝ) * h ^ 2 * s) * v 21 * vd 15 + (h ^ 3 * s ^ 2) * v 21 * vd 21 + (h ^ 4 * s ^ 2) * vd 5 * vd 5 + (h ^ 4 * s ^ 2) * vd 7 * vd 7 + (h ^ 4 * s ^ 2) * vd 11 * vd 11 + (h ^ 4 * s ^ 2) * vd 13 * vd 13 + (h ^ 4 * s ^ 2) * vd 15 * vd 15 + (h ^ 4 * s ^ 2) * vd 21 * vd 21) * hsq

/-- Splitting of the ORIGINAL density into the two left-hand groups: pure
`ring` after unfolding the accepted055 definition. -/
theorem densitySplit059 (h s : ℝ) (u v ud vd : Fin 24 → ℝ) :
    h ^ 2 * s ^ 2 * density055 h s (maskU1056 u) (maskV1056 v) (maskU1056 ud) (maskV1056 vd)
      = h ^ 2 * s ^ 2 * ((∑ i : Fin 24, (aVec055 h s (maskU1056 u) (maskV1056 v) (maskU1056 ud) i) ^ 2)
          + (∑ i : Fin 24, (bVec055 h s (maskU1056 u) (maskV1056 v) (maskV1056 vd) i) ^ 2))
        + h ^ 2 * s ^ 2 * (pair24055 (maskU1056 u) (Gamma055 h s (aVec055 h s (maskU1056 u) (maskV1056 v) (maskU1056 ud)))
          + pair24055 (maskV1056 v) (Gamma055 h s (bVec055 h s (maskU1056 u) (maskV1056 v) (maskV1056 vd)))) := by
  simp only [density055]
  ring

/-- The UNCHANGED first-block density identity. -/
theorem component1_density059 (h s : ℝ) (hh : 0 < h) (hh1 : h < 1) (hs : 0 < s)
    (hsq : s ^ 2 = 1 - h ^ 2) (u v ud vd : Fin 24 → ℝ) :
    density055 h s (maskU1056 u) (maskV1056 v) (maskU1056 ud) (maskV1056 vd)
      = p055 h * KWProjector054.sqNorm054 (cat055 (maskU1056 ud) (maskV1056 vd))
        + quad055 (V1055 h s) (cat055 (maskU1056 u) (maskV1056 v))
        + quad055 (Td1055 h s) (cat055 (maskU1056 u) (maskV1056 v))
        + 2 * pair055 (cat055 (maskU1056 ud) (maskV1056 vd))
              (T1055 h s (cat055 (maskU1056 u) (maskV1056 v))) := by
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hs0 : s ≠ 0 := ne_of_gt hs
  refine mul_left_cancel₀ (D058_ne_zero h s hh hs) ?_
  have hrhs : h ^ 2 * s ^ 2 * (p055 h * KWProjector054.sqNorm054 (cat055 (maskU1056 ud) (maskV1056 vd))
        + quad055 (V1055 h s) (cat055 (maskU1056 u) (maskV1056 v))
        + quad055 (Td1055 h s) (cat055 (maskU1056 u) (maskV1056 v))
        + 2 * pair055 (cat055 (maskU1056 ud) (maskV1056 vd)) (T1055 h s (cat055 (maskU1056 u) (maskV1056 v))))
      = h ^ 2 * s ^ 2 * (p055 h * KWProjector054.sqNorm054 (cat055 (maskU1056 ud) (maskV1056 vd))
          + quad055 (V1055 h s) (cat055 (maskU1056 u) (maskV1056 v))
          + quad055 (Td1055 h s) (cat055 (maskU1056 u) (maskV1056 v)))
        + h ^ 2 * s ^ 2 * (2 * pair055 (cat055 (maskU1056 ud) (maskV1056 vd))
            (T1055 h s (cat055 (maskU1056 u) (maskV1056 v)))) := by
    ring
  rw [densitySplit059 h s u v ud vd, hrhs,
      c1Squares059 h s hh0 hs0 u v ud vd, c1Gamma059 h s hh0 hs0 u v ud vd,
      c1Quadratic059 h s hh0 hs0 u v ud vd, c1Pairing059 h s hh0 hs0 u v ud vd]
  exact c1Relation059 h s hsq u v ud vd

end KWDensity059
