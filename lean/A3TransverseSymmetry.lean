import A3StaticSlices

/-! Finite symmetry of the actual normalized transverse coefficients.
These statements do not assert integration by parts, operator domains,
self-adjointness, coercivity, or existence of an inverse. -/
noncomputable section
namespace KWA3TransverseSymmetry
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra
open KWOperatorConjugation KWAlignedAugmentedSource KWPrincipalSymbol
open KWA3StaticTimeSplit KWA3StaticSlices KWA3OutputL2
open scoped InnerProductSpace

abbrev CoefficientMatrix := Matrix (Fin 8) (Fin 8) ℝ

def matrixAction (M : CoefficientMatrix) (v : Value) : Value :=
  fun r k => ∑ c, M r c*v c k

def spatialSymbol (j : Fin 3) : CoefficientMatrix :=
  (symbol 0).transpose*symbol j.succ

theorem spatialSymbol_skew (j : Fin 3) :
    (spatialSymbol j).transpose= -spatialSymbol j := by
  have hn : (0 : Fin 4)≠j.succ := Ne.symm (Fin.succ_ne_zero j)
  have h := transpose_clifford 0 j.succ
  rw [if_neg hn] at h
  rw [spatialSymbol,Matrix.transpose_mul,Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using h)

/-- The actual x-principal a_x-to-a_t entry. This local fixture detects
omitting the transpose even though both time matrices are orthogonal. -/
theorem spatialSymbol_x_entry : spatialSymbol 0 0 1=1 := by
  norm_num [spatialSymbol,symbol,symbolInt,Matrix.mul_apply,
    Matrix.transpose_apply,Matrix.map_apply,Fin.sum_univ_succ]

set_option maxHeartbeats 0 in
theorem normalize_matrixAction (v : Value) :
    KWA3StaticTimeSplit.normalize v=matrixAction (symbol 0).transpose v := by
  ext r k
  fin_cases r <;>
    simp [KWA3StaticTimeSplit.normalize,matrixAction,symbol,symbolInt,
      Matrix.transpose_apply,Matrix.map_apply,Fin.sum_univ_succ]

theorem matrixAction_mul (M N : CoefficientMatrix) (v : Value) :
    matrixAction (M*N) v=matrixAction M (matrixAction N v) := by
  ext r k
  exact congrFun (Matrix.mulVec_mulVec (fun c => v c k) M N).symm r

/-- The skew matrices are the actual spatial principal rows after the
same output normalization used in the static slice theorem. -/
theorem normalized_spatial_symbol (j : Fin 3) (v : Value) :
    matrixAction (spatialSymbol j) v=
      KWA3StaticTimeSplit.normalize
        (orderedRows 0 0 0 0 (connectionJets j.succ v) (higgsJets j.succ v)) := by
  rw [spatialSymbol,matrixAction_mul,←normalize_matrixAction]
  have he : matrixAction (symbol j.succ) v=
      orderedRows 0 0 0 0 (connectionJets j.succ v) (higgsJets j.succ v) := by
    ext r k
    exact symbol_matches_rows j.succ v r k
  rw [he]

def fieldValue (a b : Fields) : Value :=
  ![a 0,a 1,a 2,a 3,b 0,b 1,b 2,b 3]

def connectionValue (v : Value) : Fields := fun i => v (Fin.castAdd 4 i)
def higgsValue (v : Value) : Fields := fun i => v (Fin.natAdd 4 i)

theorem connection_fieldValue (a b : Fields) : connectionValue (fieldValue a b)=a := by
  ext i k
  fin_cases i <;> rfl

theorem higgs_fieldValue (a b : Fields) : higgsValue (fieldValue a b)=b := by
  ext i k
  fin_cases i <;> rfl

def pairing (v w : Value) : ℝ := ∑ r : Fin 8, ∑ k : Fin 3, v r k*w r k

theorem packed_inner (v w : Value) : ⟪pack v,pack w⟫_ℝ=pairing v w := by
  simp [PiLp.inner_apply,pack,pairing,RCLike.inner_apply,Fintype.sum_prod_type,mul_comm]

private theorem pairing_columns (v w : Value) :
    pairing v w=∑ k : Fin 3, (fun r => v r k) ⬝ᵥ (fun r => w r k) := by
  simp only [pairing,dotProduct]
  exact Finset.sum_comm

theorem matrixAction_pairing_transpose (M : CoefficientMatrix) (v w : Value) :
    pairing (matrixAction M v) w=pairing v (matrixAction M.transpose w) := by
  rw [pairing_columns,pairing_columns]
  apply Finset.sum_congr rfl
  intro k _
  change (M.mulVec (fun r => v r k)) ⬝ᵥ (fun r => w r k)=
    (fun r => v r k) ⬝ᵥ (M.transpose.mulVec (fun r => w r k))
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose]
  exact dotProduct_comm _ _

/-- The principal skew relation in the actual Euclidean24 pairing, so
integration-by-parts consumers need not silently change fiber norms. -/
theorem spatialSymbol_inner_skew (j : Fin 3) (v w : Value) :
    ⟪pack (matrixAction (spatialSymbol j) v),pack w⟫_ℝ=
      -⟪pack v,pack (matrixAction (spatialSymbol j) w)⟫_ℝ := by
  rw [packed_inner,packed_inner,matrixAction_pairing_transpose,spatialSymbol_skew]
  simp [pairing,matrixAction,Matrix.neg_apply,neg_mul,mul_neg,
    Finset.sum_neg_distrib]

/-- Finite reconstructed coefficients, prior to substitution of the actual
scalar gradient/exponential/polynomial. No symmetry is built into this definition. -/
def reconstructedPotential (g : Vec) (h p q : ℝ) (v : Value) : Value :=
  KWA3StaticTimeSplit.normalize
    (orderedRows (staticA g) (staticPhi h p q g)
      (connectionValue v) (higgsValue v) 0 0)

set_option maxHeartbeats 0 in
theorem reconstructedPotential_symmetric (g : Vec) (h p q : ℝ) (v w : Value) :
    pairing (reconstructedPotential g h p q v) w=
      pairing v (reconstructedPotential g h p q w) := by
  simp [pairing,reconstructedPotential,KWA3StaticTimeSplit.normalize,
    orderedRows,connectionValue,higgsValue,staticA,staticPhi,
    linearQ,linearC,linearB,linearG,gaugeS,cov,hodge,bracket,
    Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail]
  ring

/-- Actual zeroth-order potential of the already-defined transverse operator. -/
def potential (d : Data) (z : SpatialPoint) (v : Value) : Value :=
  KWA3StaticTimeSplit.normalize
    (orderedRows ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z)
      (connectionValue v) (higgsValue v) 0 0)

/-- Literal substitution of the scalar reconstruction into the finite
potential. All scalar quantities are the canonical existing ones. -/
theorem actual_potential_formula (d : Data) (z : SpatialPoint) (v : Value) :
    potential d z v=reconstructedPotential
      (fun j => KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z))
      (Real.exp (-U d (insertTime 0 z))) (Pr d (insertTime 0 z))
      (Pi d (insertTime 0 z)) v := rfl

/-- Actual Euclidean24 symmetry. No PDE, spectral/domain assertion, or
supplied coefficient identity is a premise. -/
theorem actual_potential_symmetric (d : Data) (z : SpatialPoint) (v w : Value) :
    ⟪pack (potential d z v),pack w⟫_ℝ=
      ⟪pack v,pack (potential d z w)⟫_ℝ := by
  rw [packed_inner,packed_inner,actual_potential_formula,actual_potential_formula]
  exact reconstructedPotential_symmetric _ _ _ _ v w

theorem normalize_add (v w : Value) :
    KWA3StaticTimeSplit.normalize (v+w)=
      KWA3StaticTimeSplit.normalize v+KWA3StaticTimeSplit.normalize w := by
  ext r k
  fin_cases r <;> simp [KWA3StaticTimeSplit.normalize,neg_add] <;> abel

/-- The symmetric potential is genuinely the zero-derivative part of the
actual transverse expression, rather than an unrelated symmetric matrix. -/
theorem actual_transverse_potential_split (d : Data) (u : SliceCorrection) (z : SpatialPoint) :
    transverse d u z=potential d z (fieldValue (u.1 z) (u.2 z))+
      KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (sliceJets u.1 z) (sliceJets u.2 z)) := by
  rw [transverse,rows_derivative_split,normalize_add]
  simp only [potential,connection_fieldValue,higgs_fieldValue]

end KWA3TransverseSymmetry

#print axioms KWA3TransverseSymmetry.spatialSymbol_skew
#print axioms KWA3TransverseSymmetry.spatialSymbol_x_entry
#print axioms KWA3TransverseSymmetry.normalized_spatial_symbol
#print axioms KWA3TransverseSymmetry.spatialSymbol_inner_skew
#print axioms KWA3TransverseSymmetry.reconstructedPotential_symmetric
#print axioms KWA3TransverseSymmetry.actual_potential_symmetric
#print axioms KWA3TransverseSymmetry.actual_transverse_potential_split
