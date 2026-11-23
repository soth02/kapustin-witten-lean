import HolderCutoffLocalization

/-! Exact packing of all connection/Higgs components for the accepted kernel
representation. No regularity or support is imposed outside a supplied field. -/
set_option autoImplicit false
noncomputable section
namespace KWHolderFieldEncoding
open KWTargetPerturbation KWKernelActualRows KWHolderCutoffLocalization
open scoped ContDiff

theorem actual_field_representation (U : Correction)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue U))
    (hc : HasCompactSupport (correctionValue U)) (x : Point) (r : Fin 8) (k : Fin 3) :
    rowEncoding U r k x=(∑a:Fin 8,∫y:Point,KWDiracKernel.kernel 0 (x-y) r a*
      KWA1Operator.physicalLinear 0 U y a k)/KWDiracKernel.kernelMass := by
  simpa only [row_encoding_inverse] using actual_kw_singular_representation x r
    (rowEncoding U) (row_encoding_smooth U hU) (row_encoding_compact U hc) k

end KWHolderFieldEncoding
