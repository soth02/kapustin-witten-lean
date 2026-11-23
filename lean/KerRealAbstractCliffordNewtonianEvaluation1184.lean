import KerRealAbstractCliffordIntegral1180
import KerRealReflectedScalarEvaluation970
/-! # R1 L5c at every field dimension `n` (job kerreal-r1newton5c-1184-526905)

`-(∫ q, newtonian (z - q) • laplacianN G q) = G z` for compactly supported smooth `G : Z → En n`.
Statement: the 1175 skeleton leaf L5c (`KerRealR1AbstractClifford1175.lean:136-141`) with `Z`, `En n` spelled out
(`Z = KerRealE1SymbolBridge924.Z`, `En n = EuclideanSpace ℝ (Fin n)`); the skeleton module is not imported.
Proof: coordinate by coordinate. Integrability of the vector integrand from `integrable_of_coordsN1180`,
`smul_laplacian_coordN1180`, `laplacian_scalar_integrableN1180` (6b, accepted); the `b`-th coordinate of the integral by
`integral_coordN1180`; the `b`-th coordinate of `newtonian • laplacianN G` by `smul_laplacian_coordN1180` (which uses
`laplacian_coordN1180`); then the accepted scalar evaluation `KerRealReflectedScalarEvaluation970.newtonian_reflected_test`
at `fun p => G p b`, whose two hypotheses come from `component_derivative_testsN1180`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff

namespace KerRealAbstractCliffordNewtonianEvaluation1184

open KerRealAbstractCliffordDerivative1178 (laplacianN)

/-- The vector integrand `q ↦ newtonian (z - q) • laplacianN G q` is Bochner integrable (coordinatewise, 6b). -/
theorem newtonian_smul_laplacian_integrableN1184 {n : ℕ}
    (G : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G) (hGc : HasCompactSupport G) (z : KerRealE1SymbolBridge924.Z) :
    Integrable (fun q : KerRealE1SymbolBridge924.Z =>
      KerRealPuncturedKernel933.newtonian (z - q) • laplacianN G q)
      (volume : Measure KerRealE1SymbolBridge924.Z) :=
  KerRealAbstractCliffordIntegral1180.integrable_of_coordsN1180 _ (fun b => by
    simp only [KerRealAbstractCliffordIntegral1180.smul_laplacian_coordN1180]
    exact KerRealAbstractCliffordIntegral1180.laplacian_scalar_integrableN1180 G hG hGc z b)

/-- L5c: the vector Newtonian evaluation at every field dimension `n`. -/
theorem newtonian_evaluationN1184 {n : ℕ} (G : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n))
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G) (hGc : HasCompactSupport G) (z : KerRealE1SymbolBridge924.Z) :
    -(∫ q : KerRealE1SymbolBridge924.Z, KerRealPuncturedKernel933.newtonian (z - q) • laplacianN G q
        ∂(volume : Measure KerRealE1SymbolBridge924.Z)) = G z := by
  ext b
  rw [PiLp.neg_apply, KerRealAbstractCliffordIntegral1180.integral_coordN1180 _
    (newtonian_smul_laplacian_integrableN1184 G hG hGc z) b]
  simp only [KerRealAbstractCliffordIntegral1180.smul_laplacian_coordN1180]
  have hb := (KerRealAbstractCliffordIntegral1180.component_derivative_testsN1180 G hG hGc).1 b
  exact (KerRealReflectedScalarEvaluation970.newtonian_reflected_test (fun p => G p b) hb.1 hb.2 z).2

end KerRealAbstractCliffordNewtonianEvaluation1184
