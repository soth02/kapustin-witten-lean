import KerRealAbstractCliffordDerivative1178
import KerRealAbstractCliffordAlgebra1178

/-!
R1 leaf L4 (card R1PrincipalProductL4 /1180): the product rule for the abstract first-order operator
`principalA α` applied to a localized field `chi • F`, at every `n m : ℕ`, with no symbol hypothesis.
Retype of the accepted 935 `principal_product` proof onto the accepted 1178 derivative layer
(`dvecN_eq_fderivAt`, `dvecN_of_line`, `lineN_deriv`) and the accepted 1178 symbol `symbolA`.
Port item P1: TARGET.md's `D.` / `A.` are spelled as the full namespaces.
-/

open MeasureTheory
open scoped ContDiff Topology BigOperators Matrix

namespace KerRealAbstractCliffordPrincipalProduct1180

/-- Coordinate product rule: `∂_j (chi • F) = (∂_j chi) • F + chi • ∂_j F` at a point where both
`chi` and `F` are differentiable (935 `principal_product`, inner `hp`, at `Fin n`). -/
theorem dvecN_localized_product1180 {n : ℕ} (chi : KerRealE1SymbolBridge924.Z → ℝ)
    (F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n)) (z : KerRealE1SymbolBridge924.Z)
    (hc : DifferentiableAt ℝ chi z) (hF : DifferentiableAt ℝ F z) (j : Fin 3) :
    KerRealAbstractCliffordDerivative1178.dvecN
        (KerRealAbstractCliffordDerivative1178.localizedA chi F) z j =
      KerRealE1SymbolBridge924.coordDeriv chi z j • F z +
        chi z • KerRealAbstractCliffordDerivative1178.dvecN F z j := by
  have hf : HasFDerivAt chi (fderiv ℝ chi z) (Function.update z j (z j)) := by
    simpa only [Function.update_eq_self] using hc.hasFDerivAt
  have hc' := hf.comp_hasDerivAt (z j) (hasDerivAt_update z j (z j))
  simp only [Function.update_eq_self] at hc'
  have hcd : KerRealE1SymbolBridge924.coordDeriv chi z j = fderiv ℝ chi z (Pi.single j 1) :=
    hc'.deriv
  rw [KerRealAbstractCliffordDerivative1178.dvecN_eq_fderivAt F z j hF, hcd]
  apply KerRealAbstractCliffordDerivative1178.dvecN_of_line
  simpa only [KerRealAbstractCliffordDerivative1178.localizedA, Function.comp_apply,
    Function.update_eq_self, add_comm] using
    hc'.smul (KerRealAbstractCliffordDerivative1178.lineN_deriv F z j hF)

/-- (L4) TARGET.md, verbatim up to port item P1. -/
theorem principalA_localized_product1180 {n m : ℕ}
    (α : Fin 3 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (chi : KerRealE1SymbolBridge924.Z → ℝ)
    (F : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin n)) (z : KerRealE1SymbolBridge924.Z)
    (hc : DifferentiableAt ℝ chi z) (hF : DifferentiableAt ℝ F z) :
    KerRealAbstractCliffordDerivative1178.principalA α
        (KerRealAbstractCliffordDerivative1178.localizedA chi F) z =
      KerRealAbstractCliffordAlgebra1178.symbolA α
          (fun j => KerRealE1SymbolBridge924.coordDeriv chi z j) (F z) +
        chi z • KerRealAbstractCliffordDerivative1178.principalA α F z := by
  simp only [KerRealAbstractCliffordDerivative1178.principalA,
    KerRealAbstractCliffordAlgebra1178.symbolA, dvecN_localized_product1180 chi F z hc hF,
    map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

end KerRealAbstractCliffordPrincipalProduct1180
