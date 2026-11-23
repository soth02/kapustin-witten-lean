import A3OutputL2
import A1Operator
import KWPrincipalSymbol

/-! The literal static eight-row operator splits after its time-symbol
signed permutation. All derivatives below are the actual coordinate
derivatives; no field identities or derivative arrays are hypotheses.
This is a finite bridge, not transverse symmetry or a coercivity theorem. -/
noncomputable section
namespace KWA3StaticTimeSplit
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWStaticKWAlgebra KWOperatorConjugation KWAlignedAugmentedSource
open KWA1Operator KWPrincipalSymbol KWA3OutputL2

/-- Transpose of the actual time symbol, in the frozen q01,q02,q03,q12,
q13,q23,g,S row order and a_t,a_x,a_w,a_y,b_t,b_x,b_w,b_y input order. -/
def normalize (r : Value) : Value :=
  ![r 7,r 0,r 1,r 2,-r 6,r 5,-r 4,r 3]

def timeDerivative (u : Correction) (p : Point) : Value :=
  let da := KWStaticKWReconstruction.derivatives u.1 p
  let db := KWStaticKWReconstruction.derivatives u.2 p
  ![da 0 0,da 0 1,da 0 2,da 0 3,db 0 0,db 0 1,db 0 2,db 0 3]

/-- Actual spatial derivative array, with only the time derivative set to zero. -/
def spatialDerivatives (A : Field) (p : Point) : Jets :=
  fun axis i k => if axis=0 then 0 else KWStaticKWReconstruction.derivatives A p axis i k

/-- The actual transverse expression at a spacetime point. Turning this
into an operator on three-dimensional slice fields is a separate bridge. -/
def transverseAt (d : Data) (u : Correction) (p : Point) : Value :=
  normalize (orderedRows ((staticBackground d).1 p) ((staticBackground d).2 p)
    (u.1 p) (u.2 p) (spatialDerivatives u.1 p) (spatialDerivatives u.2 p))

set_option maxHeartbeats 0 in
theorem normalize_time_symbol (v : Value) :
    normalize (fun r k => ∑ c : Fin 8, symbol 0 r c * v c k)=v := by
  ext r k
  fin_cases r <;>
    simp [normalize,symbol,symbolInt,Matrix.map_apply,Fin.sum_univ_succ]

set_option maxHeartbeats 0 in
theorem normalize_density (v : Value) :
    density (normalize v)=density v := by
  simp [density,normalize,Fin.sum_univ_succ]
  ring

theorem normalize_pack_norm (v : Value) : ‖pack (normalize v)‖=‖pack v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pack_norm_sq,pack_norm_sq,normalize_density]

set_option maxHeartbeats 0 in
private theorem row_time_split (A P a b : Fields) (da db : Jets) :
    normalize (orderedRows A P a b da db)=
      ![da 0 0,da 0 1,da 0 2,da 0 3,db 0 0,db 0 1,db 0 2,db 0 3]+
      normalize (orderedRows A P a b
        (fun axis i k => if axis=0 then 0 else da axis i k)
        (fun axis i k => if axis=0 then 0 else db axis i k)) := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [normalize,orderedRows,linearQ,linearC,linearB,linearG,gaugeS,
      cov,hodge,bracket,Matrix.vecHead,Matrix.vecTail] <;> ring

/-- Unconditional equality for the actual full static operator and its
actual derivatives. In particular the negative codivergence becomes -g
in the b_t slot; the positive affine gauge becomes the a_t slot. -/
theorem actual_static_time_split (d : Data) (u : Correction) (p : Point) :
    normalize (staticLinear d u p)=timeDerivative u p+transverseAt d u p :=
  row_time_split ((staticBackground d).1 p) ((staticBackground d).2 p)
    (u.1 p) (u.2 p) (KWStaticKWReconstruction.derivatives u.1 p)
    (KWStaticKWReconstruction.derivatives u.2 p)

theorem actual_static_density (d : Data) (u : Correction) (p : Point) :
    density (staticLinear d u p)=density (timeDerivative u p+transverseAt d u p) := by
  rw [←normalize_density (staticLinear d u p),actual_static_time_split]

end KWA3StaticTimeSplit

#print axioms KWA3StaticTimeSplit.normalize_time_symbol
#print axioms KWA3StaticTimeSplit.normalize_density
#print axioms KWA3StaticTimeSplit.normalize_pack_norm
#print axioms KWA3StaticTimeSplit.actual_static_time_split
#print axioms KWA3StaticTimeSplit.actual_static_density
