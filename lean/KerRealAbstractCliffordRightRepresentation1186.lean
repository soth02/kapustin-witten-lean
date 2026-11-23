import KerRealAbstractCliffordKernelIntegrable1184
import KerRealAbstractCliffordVectorTransfer1184
import KerRealAbstractCliffordNewtonianEvaluation1184
/-! # R1 L5: the abstract Clifford right-representation formula (job kerreal-r1rightrep5-1186-0c3dee)

Target: the 1175 skeleton leaf L5 `right_representation` (KerRealR1AbstractClifford1175.lean:143-148, section variable
`(α : …)` of :93, so `α` is explicit), stated on the accepted library definitions `KerRealAbstractCliffordAlgebra1178.{En,
CliffordRel, kernelA}` and `KerRealAbstractCliffordDerivative1178.principalA`, with `Z` spelled
`KerRealE1SymbolBridge924.Z`. This module does not import the sorry-bearing 1175 skeleton.

Route (no analytic content): the first conjunct is accepted L5a `kernelA_principalA_integrable1184` (α explicit, no
Clifford premise); the second is accepted L5b `kernelA_principalA_transfer1184` (α implicit, Clifford premise) followed
by accepted L5c `newtonian_evaluationN1184` (symbol-free). The three binder spellings of α are reconciled by application
only. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff

namespace KerRealAbstractCliffordRightRepresentation1186

open KerRealAbstractCliffordAlgebra1178 (En CliffordRel kernelA)
open KerRealAbstractCliffordDerivative1178 (principalA)

/-- **R1 L5** (1175 skeleton `right_representation`, :143-148): for every `n m`, every Clifford-type `α`, every smooth
compactly supported `G : Z → En n` and every `z`, the kernel applied to `principalA α G` is integrable and integrates
back to `G z`. -/
theorem kernelA_right_representation1186 {n m : ℕ} (α : Fin 3 → (En n →L[ℝ] En m)) (hα : CliffordRel α)
    (G : KerRealE1SymbolBridge924.Z → En n) (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G) (hGc : HasCompactSupport G)
    (z : KerRealE1SymbolBridge924.Z) :
    Integrable (fun q : KerRealE1SymbolBridge924.Z => kernelA α (z - q) (principalA α G q))
        (volume : Measure KerRealE1SymbolBridge924.Z) ∧
      (∫ q : KerRealE1SymbolBridge924.Z, kernelA α (z - q) (principalA α G q)
        ∂(volume : Measure KerRealE1SymbolBridge924.Z)) = G z :=
  ⟨KerRealAbstractCliffordKernelIntegrable1184.kernelA_principalA_integrable1184 α G hG hGc z,
    (KerRealAbstractCliffordVectorTransfer1184.kernelA_principalA_transfer1184 hα G hG hGc z).trans
      (KerRealAbstractCliffordNewtonianEvaluation1184.newtonian_evaluationN1184 G hG hGc z)⟩

end KerRealAbstractCliffordRightRepresentation1186
