import KerRealNestedCalculus880
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWRegularityImports KWE3HExt146 KWTargetApproximation KWStaticKWAlgebra
open KerRealFirstOrderDictionary870
open scoped ContDiff
namespace KerRealNestedOperatorCompletion880

theorem actual_nested_operator_expansion
    (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : KWJoinObjects796.Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    let v : SpatialPoint → RV := fun q => rowsOf (f q)
    rowsOf (literalH d (literalH d f) z) =
      (∑ j : Fin 3, ∑ l : Fin 3, principal j (principal l (rowD (rowD v l) j z))) +
      (∑ j : Fin 3, principal j
        (pot (coeffD (connectionAt d) j z) (coeffD (higgsAt d) j z) (v z) +
         pot (connectionAt d z) (higgsAt d z) (rowD v j z))) +
      pot (connectionAt d z) (higgsAt d z)
        (∑ l : Fin 3, principal l (rowD v l z)) +
      pot (connectionAt d z) (higgsAt d z)
        (pot (connectionAt d z) (higgsAt d z) (v z)) := by
  dsimp only
  rw [first_order_unconditional d (literalH d f) z]
  have hD (j : Fin 3) := inner_derivative d hs f hf j z hz
  simp_rw [hD]
  rw [first_order_unconditional d f z]
  simp only [principal_add, principal_sum, Finset.sum_add_distrib, pot_add]
  abel

end KerRealNestedOperatorCompletion880
