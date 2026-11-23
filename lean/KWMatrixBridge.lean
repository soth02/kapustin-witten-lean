import StaticKWAlgebra
import SU2Coordinates

/-! Faithful representation of the unrestricted real-coordinate KW operator
by the frozen anti-Hermitian trace-zero complex matrices. Derivative arrays
remain supplied arrays; actual differentiation is a separate bridge. -/
noncomputable section
namespace KWMatrixBridge
open KWStaticKWAlgebra
open KWSU2Coordinates (Mat matrix)

abbrev MatrixFields := Fin 4 → Mat
abbrev MatrixJets := Fin 4 → Fin 4 → Mat

def mapFields (A : Fields) : MatrixFields := fun i => matrix (A i)
def mapJets (dA : Jets) : MatrixJets := fun i j => matrix (dA i j)

def matrixCurvature (A : MatrixFields) (dA : MatrixJets) (i j : Fin 4) : Mat :=
  dA i j-dA j i+(A i*A j-A j*A i)

def matrixExterior (A Phi : MatrixFields) (dPhi : MatrixJets) (i j : Fin 4) : Mat :=
  dPhi i j-dPhi j i+(A i*Phi j-Phi j*A i)-(A j*Phi i-Phi i*A j)

/-- All oriented Hodge rows, including reversed pairs and diagonal zero entries. -/
def matrixHodge (B : Fin 4 → Fin 4 → Mat) (i j : Fin 4) : Mat :=
  (![![0,B 2 3,-B 1 3,B 1 2], ![-B 2 3,0,B 0 3,-B 0 2],
    ![B 1 3,-B 0 3,0,B 0 1], ![-B 1 2,B 0 2,-B 0 1,0]] :
    Fin 4 → Fin 4 → Mat) i j

def matrixKWRow (A Phi : MatrixFields) (dA dPhi : MatrixJets) (i j : Fin 4) : Mat :=
  matrixCurvature A dA i j-(Phi i*Phi j-Phi j*Phi i)+
    matrixHodge (matrixExterior A Phi dPhi) i j

/-- Negative covariant divergence, matching d_A^* Phi in the frozen convention. -/
def matrixCodivergence (A Phi : MatrixFields) (dPhi : MatrixJets) : Mat :=
  -(dPhi 0 0+(A 0*Phi 0-Phi 0*A 0)+
    (dPhi 1 1+(A 1*Phi 1-Phi 1*A 1))+
    (dPhi 2 2+(A 2*Phi 2-Phi 2*A 2))+
    (dPhi 3 3+(A 3*Phi 3-Phi 3*A 3)))

theorem matrix_neg (v : Vec) : matrix (-v) = -matrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [KWSU2Coordinates.matrix] <;> ring

theorem matrix_sub (v w : Vec) : matrix (v-w) = matrix v-matrix w := by
  rw [sub_eq_add_neg, KWSU2Coordinates.matrix_add, matrix_neg]
  rfl

/-- The actual bracket used by StaticKWAlgebra maps to the matrix commutator. -/
theorem bracket_transfer (v w : Vec) :
    matrix (KWStaticKWAlgebra.bracket v w) = matrix v*matrix w-matrix w*matrix v :=
  KWSU2Coordinates.matrix_bracket v w

theorem curvature_transfer (A : Fields) (dA : Jets) (i j : Fin 4) :
    matrix (curvature A dA i j) = matrixCurvature (mapFields A) (mapJets dA) i j := by
  simp only [curvature, matrixCurvature, mapFields, mapJets,
    KWSU2Coordinates.matrix_add, matrix_sub, bracket_transfer]

theorem exterior_transfer (A Phi : Fields) (dPhi : Jets) (i j : Fin 4) :
    matrix (exterior A Phi dPhi i j) =
      matrixExterior (mapFields A) (mapFields Phi) (mapJets dPhi) i j := by
  simp only [exterior, matrixExterior, mapFields, mapJets,
    KWSU2Coordinates.matrix_add, matrix_sub, bracket_transfer]

theorem hodge_transfer (B : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    matrix (hodge B i j) = matrixHodge (fun k l => matrix (B k l)) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [hodge, matrixHodge, matrix_neg, KWSU2Coordinates.matrix_zero]

/-- Every full two-form row agrees, for unrestricted field and derivative arrays. -/
theorem kwRow_transfer (A Phi : Fields) (dA dPhi : Jets) (i j : Fin 4) :
    matrix (kwRow A Phi dA dPhi i j) =
      matrixKWRow (mapFields A) (mapFields Phi) (mapJets dA) (mapJets dPhi) i j := by
  unfold kwRow matrixKWRow
  rw [KWSU2Coordinates.matrix_add, matrix_sub, curvature_transfer, bracket_transfer,
    hodge_transfer]
  have he : (fun k l => matrix (exterior A Phi dPhi k l)) =
      matrixExterior (mapFields A) (mapFields Phi) (mapJets dPhi) := by
    funext k l
    exact exterior_transfer A Phi dPhi k l
  rw [he]
  rfl

theorem codivergence_transfer (A Phi : Fields) (dPhi : Jets) :
    matrix (codivergence A Phi dPhi) =
      matrixCodivergence (mapFields A) (mapFields Phi) (mapJets dPhi) := by
  simp only [codivergence, matrixCodivergence, mapFields, mapJets, matrix_neg,
    KWSU2Coordinates.matrix_add, bracket_transfer]

/-- No coordinate residual is lost by passing to matrices. -/
theorem matrix_eq_zero_iff (v : Vec) : matrix v = 0 ↔ v = 0 := by
  constructor
  · intro h
    apply KWSU2Coordinates.matrix_injective
    simpa only [KWSU2Coordinates.matrix_zero] using h
  · rintro rfl
    exact KWSU2Coordinates.matrix_zero

theorem full_equations_iff (A Phi : Fields) (dA dPhi : Jets) :
    ((∀ i j, kwRow A Phi dA dPhi i j = 0) ∧ codivergence A Phi dPhi = 0) ↔
    ((∀ i j, matrixKWRow (mapFields A) (mapFields Phi) (mapJets dA) (mapJets dPhi) i j = 0) ∧
      matrixCodivergence (mapFields A) (mapFields Phi) (mapJets dPhi) = 0) := by
  simp only [← kwRow_transfer, ← codivergence_transfer, matrix_eq_zero_iff]

#print axioms matrix_neg
#print axioms matrix_sub
#print axioms bracket_transfer
#print axioms curvature_transfer
#print axioms exterior_transfer
#print axioms hodge_transfer
#print axioms kwRow_transfer
#print axioms codivergence_transfer
#print axioms matrix_eq_zero_iff
#print axioms full_equations_iff
end KWMatrixBridge
