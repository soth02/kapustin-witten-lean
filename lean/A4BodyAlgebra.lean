import A4FrameExtraction

noncomputable section
set_option maxHeartbeats 0
namespace KWA4BodyAlgebra
open KWSU2Coordinates KWA4Quaternion KWA4QuaternionCurve KWA4FrameExtraction

def actionDerivative (a : ℝ) (v : Vec) (da : ℝ) (dv w : Vec) : Vec :=
  (2*a*da-2*dot v dv) • w + (2*dot dv w) • v + (2*dot v w) • dv +
    (2*da) • bracket v w + (2*a) • bracket dv w

def actionMatrix (a : ℝ) (v : Vec) : Rot :=
  fun i j => action a v (Pi.single j 1) i

def actionMatrixDerivative (a : ℝ) (v : Vec) (da : ℝ) (dv : Vec) : Rot :=
  fun i j => actionDerivative a v da dv (Pi.single j 1) i

/-- Axial uses doubled skew entries. Before normalization there is exactly
one quaternion norm factor; no tangent constraint is needed for this identity. -/
theorem axial_action_derivative (a : ℝ) (v : Vec) (da : ℝ) (dv : Vec) :
    axial ((actionMatrix a v).transpose * actionMatrixDerivative a v da dv) =
      (2*(a^2+dot v v)) • bodyRate a v da dv := by
  ext i
  fin_cases i <;>
    simp [axial,actionMatrix,actionMatrixDerivative,actionDerivative,action,bodyRate,
      dot,bracket,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,Pi.single_apply,
      Matrix.vecHead,Matrix.vecTail,Pi.smul_apply,Pi.add_apply,Pi.sub_apply] <;> ring

theorem normalized_body_axial (a : ℝ) (v : Vec) (da : ℝ) (dv : Vec)
    (hu : a^2+dot v v=1) :
    bodyRate a v da dv = (1/2 : ℝ) •
      axial ((actionMatrix a v).transpose * actionMatrixDerivative a v da dv) := by
  rw [axial_action_derivative,hu,smul_smul]
  norm_num

theorem extracted_actionMatrix (Q : Rot) (ho : Q.transpose*Q=1)
    (hd : Q.det=1) (ht : 0<1+Q.trace) :
    actionMatrix (KWA4Fixtures.scalarPart Q) (KWA4Fixtures.vectorPart Q) = Q := by
  ext i j
  have h := congrFun (extracted_action Q ho hd ht (Pi.single j 1)) i
  simpa [actionMatrix,Matrix.mulVec,dotProduct,Pi.single_apply] using h

end KWA4BodyAlgebra
