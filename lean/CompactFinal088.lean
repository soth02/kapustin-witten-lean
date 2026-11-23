/-
Packet 088 UNCONDITIONAL consumer: P088.

Every hypothesis of `KWCompactJoin088.compact_c1_join088` is discharged here
against the three compiled lane theorems.  Nothing is assumed: the only inputs
are the accepted 087 kernel package (through the join) and the lanes.
-/
import CompactJoin088
import UniformKernel088
import DerivativeAverage088
import OrbitRegularity088

set_option autoImplicit false

noncomputable section

namespace KWCompactFinal088

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084 KWKernel087 KWCompact088
open scoped ContDiff

/-- **P088.**  For every accepted actual pair, every compact set and every tolerance,
eventually in `N` the Fejer-averaged actual field and its actual spatial Frechet
derivative are within the tolerance of the original field and derivative, at EVERY
point of the compact set simultaneously.  Norms: the default Pi norm on `Fin 24 → ℂ`
and the operator norm on `SpatialPoint →L[ℝ] (Fin 24 → ℂ)`. -/
theorem compact_c1_convergence088
    (p : Pair084) (hp : PairCore084 p)
    (C : Set SpatialPoint) (hC : IsCompact C)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ z ∈ C,
      ‖FN088 N p z - F088 p z‖ < ε
        ∧ ‖fderiv ℝ (FN088 N p) z - fderiv ℝ (F088 p) z‖ < ε :=
  KWCompactJoin088.compact_c1_join088
    (fun C hC H hH f h0 h2 ε hε => KWUniform088.uniform_kernel088 C hC H hH f h0 h2 hε)
    (fun C hC H hH f h0 h2 ε hε => KWUniform088.uniform_kernel088 C hC H hH f h0 h2 hε)
    (fun N G hG z₀ => KWDerivAvg088.fderiv_kernelAverage088 N G hG z₀)
    (fun q hq => KWOrbit088.contDiff_G088 q hq)
    (fun q hq => KWOrbit088.continuous_D088 q hq)
    (fun q z => KWOrbit088.G088_zero088 q z)
    (fun q z => KWOrbit088.G088_twoPi088 q z)
    (fun q hq z => KWOrbit088.D088_zero088 q hq z)
    (fun q hq z => KWOrbit088.D088_twoPi088 q hq z)
    p hp C hC ε hε

/-- Non-vacuity 1: the ORIGINAL actual field is genuinely differentiable, so
`fderiv ℝ (F088 p)` in P088 is not the totalised zero. -/
theorem differentiable_F088_final (p : Pair084) (hp : PairCore084 p) :
    Differentiable ℝ (F088 p) :=
  KWOrbit088.differentiable_F088 p hp

/-- Non-vacuity 2: every Fejer approximant is genuinely differentiable, so
`fderiv ℝ (FN088 N p)` in P088 is not the totalised zero either. -/
theorem differentiable_FN088_final (N : ℕ) (p : Pair084) (hp : PairCore084 p) :
    Differentiable ℝ (FN088 N p) :=
  KWCompactJoin088.differentiable_FN088_join
    (fun N G hG z₀ => KWDerivAvg088.hasFDerivAt_kernelAverage088 N G hG z₀)
    (fun q hq => KWOrbit088.contDiff_G088 q hq) N p hp

end KWCompactFinal088

#print axioms KWCompactFinal088.compact_c1_convergence088
#print axioms KWCompactFinal088.differentiable_F088_final
#print axioms KWCompactFinal088.differentiable_FN088_final
