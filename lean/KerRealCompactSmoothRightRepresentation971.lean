import KerRealVectorDerivativeTransfer970
import KerRealReflectedScalarEvaluation970
import KerRealCompactComponentTests943
import KerRealVectorKernelConvergence952
import KerRealFixedCutoffs934
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace KerRealCompactSmoothRightRepresentation971

/-- Genuine Bochner integrability of the vector convolution integrand at every center `z`,
reusing accepted952 (`KerRealVectorKernelConvergence952.principal_kernel_integrable`). -/
theorem principal_kernel_integrable
    (G : KerRealE1SymbolBridge924.Z → KerRealE1SymbolBridge924.E)
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (z : KerRealE1SymbolBridge924.Z) :
    Integrable (fun q : KerRealE1SymbolBridge924.Z =>
      KerRealPuncturedKernel933.kernel (z-q) (KerRealE1SymbolBridge924.principal G q))
      (volume : Measure KerRealE1SymbolBridge924.Z) :=
  KerRealVectorKernelConvergence952.principal_kernel_integrable G hG hGc z

/-- Exact Euclidean coordinate evaluation at every center `z` and coordinate `a : Fin 4`:
combining accepted943 (`component_derivative_tests`), accepted970 derivative transfer
(`compact_smooth_convolution_laplacian`), and accepted970 reflected scalar evaluation
(`newtonian_reflected_test`) across the identical negative Newtonian-Laplacian integral. -/
theorem coordinate_evaluation
    (G : KerRealE1SymbolBridge924.Z → KerRealE1SymbolBridge924.E)
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (z : KerRealE1SymbolBridge924.Z) (a : Fin 4) :
    (∫ q : KerRealE1SymbolBridge924.Z,
      KerRealPuncturedKernel933.kernel (z-q) (KerRealE1SymbolBridge924.principal G q)
      ∂(volume : Measure KerRealE1SymbolBridge924.Z)) a = G z a := by
  have hcomp := (KerRealCompactComponentTests943.component_derivative_tests G hG hGc).1 a
  exact (KerRealVectorDerivativeTransfer970.compact_smooth_convolution_laplacian G hG hGc z a).2.trans
    (KerRealReflectedScalarEvaluation970.newtonian_reflected_test
      (fun p => G p a) hcomp.1 hcomp.2 z).2

theorem compact_smooth_right_representation940
    (G : KerRealE1SymbolBridge924.Z → KerRealE1SymbolBridge924.E)
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (z : KerRealE1SymbolBridge924.Z) :
    Integrable (fun q : KerRealE1SymbolBridge924.Z =>
      KerRealPuncturedKernel933.kernel (z-q) (KerRealE1SymbolBridge924.principal G q))
      (volume : Measure KerRealE1SymbolBridge924.Z) ∧
    (∫ q : KerRealE1SymbolBridge924.Z,
      KerRealPuncturedKernel933.kernel (z-q) (KerRealE1SymbolBridge924.principal G q)
      ∂(volume : Measure KerRealE1SymbolBridge924.Z)) = G z := by
  refine ⟨principal_kernel_integrable G hG hGc z, ?_⟩
  ext a
  exact coordinate_evaluation G hG hGc z a

end KerRealCompactSmoothRightRepresentation971
