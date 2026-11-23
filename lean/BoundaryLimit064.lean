/-
Packet 064 PRIMARY TARGET: the combined boundary expression of the accepted compact identity
tends to ZERO at the pole, for profiles whose coordinates have one-sided limits there whose
concatenation lies in the accepted zero-frequency sector.

The proof is the join of the two independent lane results, both proved against the unchanged
accepted definitions:

  * lane A, `KWEndpoint064.total_boundary_pole_zero` -- the literal endpoint VALUE of the whole
    combined expression is 0 on a P0-fixed vector.  The boundary-matrix part dies by 48 literal
    row lemmas, the k = 0 Picone summand by `beta053 0 1 = 0`, the k = 1, 2 summands by
    projector orthogonality.
  * lane B, `KWBoundaryCont064.B061_tendsto_endpoint064` -- the whole combined expression
    CONVERGES to that literal endpoint value, because every `T1055` denominator is a power of
    `h` alone and `h → 1 ≠ 0`.

The combined expression `B061` is never split: lane B takes the limit of the total, and lane A
evaluates the total.  No separate limit is asserted for an uncancelled boundary or current piece.

`hu`, `hv` and `hP0` are UNSUPPLIED ACTUAL-DOMAIN HYPOTHESES.  They are not admission facts
proved for physical KW fields; see `agents/c/ADMISSION-MAP.md` for exactly what is still
missing.  This theorem is conditional, and it is not a statement about actual fields.
-/
import EndpointAlgebra064
import BoundaryContinuity064

set_option autoImplicit false

namespace KWBoundary064

/-- PRIMARY TARGET (plan 064).  Under coordinatewise one-sided limits of the two profiles at the
pole and the zero-frequency condition on the limiting concatenation, the COMBINED boundary
expression tends to zero. -/
theorem total_boundary_tendsto064
    (u v : ℝ → Fin 24 → ℝ) (u1 v1 : Fin 24 → ℝ)
    (hu : ∀ i, Filter.Tendsto (fun t => u t i)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (u1 i)))
    (hv : ∀ i, Filter.Tendsto (fun t => v t i)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (v1 i)))
    (hP0 : KWProjector054.project054 0 (KWDensity055.cat055 u1 v1)
      = KWDensity055.cat055 u1 v1) :
    Filter.Tendsto (KWCompact061.B061 u v)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  have hlim := KWBoundaryCont064.B061_tendsto_endpoint064 u v u1 v1 hu hv
  rwa [KWEndpoint064.total_boundary_pole_zero _ hP0] at hlim

end KWBoundary064

#print axioms KWBoundary064.total_boundary_tendsto064
