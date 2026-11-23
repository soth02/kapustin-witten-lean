/-
Packet 087 frozen DATA module.

Only the four literal definitions frozen in the packet-087 plan
(`work/auto-kw-angular-review-086/NEXT-PLAN.md`, section "Exact objects and outputs"):
the partial character sum `S087`, the Fejer kernel `K087`, the triangular weight
`a087` and the frame-corrected orbit `O087`.

Nothing is concluded here.  Every property (Fourier identity, positivity,
continuity, periodicity, tail bound, concentration, mass, actual-family integral
representation) is proved in a dependent module against this frozen text.

Conventions (frozen, not to be changed by any dependent module):
* `Phase066 φ = Complex.exp (φ * I)` is the accepted 066 scalar phase, and the
  frame is the accepted `Uc066` at the ORIGINAL angle;
* integrals are ordinary oriented real interval Bochner integrals over Lebesgue
  measure on `0..2*π`;
* `K087` is REAL; it acts on the complex fibre `Fin 24 → ℂ` by the real scalar
  action `•`;
* `a087 N m` is literally the weight appearing in the accepted `Fejer084`.
-/
import IntegerFinal084
import IntegerAction084

set_option autoImplicit false

noncomputable section

namespace KWKernel087

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084
open scoped ContDiff

/-- **The partial character sum** `S_N(θ) = ∑_{k=0}^{N} Phase066 (k·θ)`. -/
noncomputable def S087 (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), KWPole066.Phase066 ((k : ℝ) * θ)

/-- **The Fejer kernel** `K_N(θ) = (N+1)⁻¹ ‖S_N(θ)‖²`.  Real and, by the fixed
square, manifestly nonnegative. -/
noncomputable def K087 (N : ℕ) (θ : ℝ) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ‖S087 N θ‖ ^ 2

/-- **The triangular weight** `a_N(m) = 1 - |m|/(N+1)`, literally the weight of the
accepted `KWInteger084.Fejer084`. -/
noncomputable def a087 (N : ℕ) (m : ℤ) : ℝ := 1 - |(m : ℝ)| / ((N : ℝ) + 1)

/-- **The frame-corrected orbit** `O_p(θ,z) = Uc066 (-θ) (complexAt070 p.1 p.2 (rot070 θ z))`. -/
noncomputable def O087 (p : Pair084) (θ : ℝ) (z : SpatialPoint) : Fin 24 → ℂ :=
  KWPole066.Uc066 (-θ) (KWActual070.complexAt070 p.1 p.2 (KWActual070.rot070 θ z))

end KWKernel087
