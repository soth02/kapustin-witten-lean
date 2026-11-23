/-
compact-leaf-o-lean-112: the corpus rows at the frozen coefficients ARE the VLE matrices
`Σ_j p_{j+1} ∂_j + mass(e1,e2,e3,0)/y` applied to the 24 slice coefficients (so H0Rows = p0·H_0).
-/
import LeafOStatement
import LeafOPMatrices

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
namespace KWLeafO112

open KWA3StaticSlices KWStaticKWAlgebra KWAngularOperator KWAngularCarrier KWValueCarrier KWCSliceJets

def flatV (x : ValueVec) : Fin 24 → ℝ := fun n => x (slotOf n)

/-- `H0Rows` flattened in VLE output order `(q01,q02,q03,q12,q13,q23,g,S)`, Lie index innermost. -/
def H0Flat (v : SliceCorrection) (z : SpatialPoint) : Fin 24 → ℝ :=
  fun n => H0Rows v z ⟨n.val / 3, by omega⟩ ⟨n.val % 3, by omega⟩

theorem H0Flat_eq (v : SliceCorrection) (z : SpatialPoint) :
    H0Flat v z = fun n => PxV (flatV (derivAt v z 0)) n + PwV (flatV (derivAt v z 1)) n
      + PyV (flatV (derivAt v z 2)) n + (1 / z 2) * MtV (flatV (valueAt v z)) n := by
  funext n
  fin_cases n <;>
    simp [H0Flat, H0Rows, rowsWith, rowCW, rowBW, rowGW, rowSW, covAW, covBW, frozenA, frozenPhi,
      partialA, partialB, aAt, bAt, bracket, flatV, slotOf, PxV, PwV, PyV, MtV, Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] <;>
    ring

end KWLeafO112

#print axioms KWLeafO112.H0Flat_eq
