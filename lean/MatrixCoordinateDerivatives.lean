import StaticKWDerivatives
import KWMatrixBridge
import Mathlib.Analysis.Complex.RealDeriv

/-! Actual real-coordinate derivatives of every entry in the frozen complex
matrix representation. This realizes mapped derivative arrays as derivatives;
it does not assume or prove solution existence. -/
noncomputable section
namespace KWMatrixCoordinateDerivatives
open KWStaticKWAlgebra KWStaticKWDerivatives KWMatrixBridge
open KWSU2Coordinates (matrix)

/-- Real component derivatives give actual derivatives of every complex matrix entry. -/
theorem hasDerivAt_matrix_entry (f : ℝ → Vec) (g : Vec) (a : ℝ)
    (hf : ∀ k, HasDerivAt (fun t => f t k) (g k) a) (i j : Fin 2) :
    HasDerivAt (fun t => matrix (f t) i j) (matrix g i j) a := by
  have h0 := (hf 0).ofReal_comp
  have h1 := (hf 1).ofReal_comp
  have h2 := (hf 2).ofReal_comp
  fin_cases i <;> fin_cases j <;> dsimp [KWSU2Coordinates.matrix]
  · exact (h0.const_mul (-Complex.I)).div_const 2
  · exact (h1.neg.add (h2.const_mul Complex.I)).div_const 2
  · exact (h1.add (h2.const_mul Complex.I)).div_const 2
  · exact (h0.const_mul Complex.I).div_const 2

def realDerivatives (A : Point → Fields) (p : Point) : Jets :=
  fun axis component k => coordDeriv (fun q => A q component k) p axis

/-- Actual complex entry derivatives; the independent variable is still real. -/
def actualMatrixDerivatives (A : Point → Fields) (p : Point) : MatrixJets :=
  fun axis component i j => deriv
    (fun t => matrix (A (Function.update p axis t) component) i j) (p axis)

/-- Arbitrary real coordinate witnesses map to actual complex entry witnesses. -/
theorem hasCoordDeriv_matrix_entry (A : Point → Fields) (p : Point) (dA : Jets)
    (hA : ∀ axis component k, HasCoordDeriv (fun q => A q component k)
      p axis (dA axis component k)) (axis component : Fin 4) (i j : Fin 2) :
    HasDerivAt (fun t => matrix (A (Function.update p axis t) component) i j)
      (mapJets dA axis component i j) (p axis) := by
  exact hasDerivAt_matrix_entry (fun t => A (Function.update p axis t) component)
    (dA axis component) (p axis) (hA axis component) i j

/-- Supplied real derivative witnesses identify all actual matrix derivative entries. -/
theorem actualMatrixDerivatives_eq_jets (A : Point → Fields) (p : Point) (dA : Jets)
    (hA : ∀ axis component k, HasCoordDeriv (fun q => A q component k)
      p axis (dA axis component k)) : actualMatrixDerivatives A p = mapJets dA := by
  funext axis component i j
  exact (hasCoordDeriv_matrix_entry A p dA hA axis component i j).deriv

/-- Actual matrix derivatives are the image of actual real coordinate derivatives. -/
theorem actualMatrixDerivatives_eq (A : Point → Fields) (p : Point)
    (hA : ∀ axis component k, DifferentiableAt ℝ
      (slice (fun q => A q component k) p axis) (p axis)) :
    actualMatrixDerivatives A p = mapJets (realDerivatives A p) := by
  apply actualMatrixDerivatives_eq_jets
  intro axis component k
  exact (hA axis component k).hasDerivAt

#print axioms hasDerivAt_matrix_entry
#print axioms hasCoordDeriv_matrix_entry
#print axioms actualMatrixDerivatives_eq_jets
#print axioms actualMatrixDerivatives_eq
end KWMatrixCoordinateDerivatives
