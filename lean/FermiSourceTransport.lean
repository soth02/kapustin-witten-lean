import FermiResidualAlgebra
import ApproximationSource

/-! Pointwise covariance under the actual type of Fermi-plane rotation.
The supplied derivative array includes the derivative of the rotating frame.
The finite theorem does not prove that an actual field has these derivatives;
the final actual-source consumer exposes those four identities as premises.
No residual bound, volume change, inverse or existence result is assumed. -/
noncomputable section
namespace KWTargetFermiSourceTransport
open KWStaticKWAlgebra KWTargetFermiResidual

/-- Physical rows, frame columns: tangent=(v,0,b,0), normal=(-b,0,v,0). -/
def rotateField (v b : ℝ) (A : Fields) : Fields :=
  ![v • A 0-b • A 2,A 1,b • A 0+v • A 2,A 3]

/-- Generator of the positive tangent-to-normal frame rotation. -/
def spinField (A : Fields) : Fields := ![-A 2,0,A 0,0]

/-- First rotate the field coefficient, retaining e0(Q)=c Q J, then rotate
the derivative direction. The two indices of a derivative array are distinct. -/
def rotateJets (v b c : ℝ) (A : Fields) (dA : Jets) : Jets :=
  let F : Jets := ![rotateField v b (dA 0+c • spinField A),
    rotateField v b (dA 1),rotateField v b (dA 2),rotateField v b (dA 3)]
  ![v • F 0-b • F 2,F 1,b • F 0+v • F 2,F 3]

def cartesianSource (A Phi : Fields) (dA dPhi : Jets) : Fin 7 → Vec :=
  ![kwRow A Phi dA dPhi 0 1,kwRow A Phi dA dPhi 0 2,
    kwRow A Phi dA dPhi 0 3,kwRow A Phi dA dPhi 1 2,
    kwRow A Phi dA dPhi 1 3,kwRow A Phi dA dPhi 2 3,
    codivergence A Phi dPhi]

/-- The two-form coefficient rotation and the unchanged scalar seventh row. -/
def rotateSource (v b : ℝ) (E : Fin 7 → Vec) : Fin 7 → Vec :=
  ![v • E 0+b • E 3,E 1,v • E 2-b • E 5,
    (-b) • E 0+v • E 3,E 4,b • E 2+v • E 5,E 6]

set_option maxHeartbeats 0 in
/-- Finite source covariance, with the nonholonomic derivative correction.
No field or jet is set to zero, and no scalar PDE is used. -/
theorem source_covariance (v b c : ℝ) (hn : v^2+b^2=1)
    (A Phi : Fields) (dA dPhi : Jets) :
    cartesianSource (rotateField v b A) (rotateField v b Phi)
      (rotateJets v b c A dA) (rotateJets v b c Phi dPhi) =
    rotateSource v b (frameSource (fermiStructure c) (fermiDivergences c)
      A Phi dA dPhi) := by
  have hb : b^2=1-v^2 := by linarith
  ext row k
  fin_cases row <;> fin_cases k <;>
    simp [cartesianSource,rotateField,rotateJets,spinField,rotateSource,
      frameSource,frameKWRow,frameCurvature,frameExterior,frameCodivergence,
      fermiStructure,fermiDivergences,kwRow,curvature,KWStaticKWAlgebra.exterior,
      codivergence,hodge,bracket,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail] <;>
    ring_nf <;> simp only [hb] <;> ring

/-- The seven independent row coefficients use the same Euclidean sum of
squares before and after rotation, including the physical codivergence row. -/
theorem source_square_sum (v b : ℝ) (hn : v^2+b^2=1) (E : Fin 7 → Vec) :
    (∑ row : Fin 7, ∑ k : Fin 3, (rotateSource v b E row k)^2) =
      ∑ row : Fin 7, ∑ k : Fin 3, (E row k)^2 := by
  have hb : b^2=1-v^2 := by linarith
  simp [rotateSource,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail]
  ring_nf
  simp only [hb]
  ring

/-- Read this hypothesis list literally: field/jet realization remains a
separate obligation. The conclusion is the actual Cartesian source value. -/
theorem source_of_actual_jets (field : KWTargetPerturbation.Correction)
    (p : KWTargetPerturbation.Point) (v b c : ℝ) (hn : v^2+b^2=1)
    (A Phi : Fields) (dA dPhi : Jets)
    (hA : field.1 p=rotateField v b A) (hPhi : field.2 p=rotateField v b Phi)
    (hdA : KWStaticKWReconstruction.derivatives field.1 p=rotateJets v b c A dA)
    (hdPhi : KWStaticKWReconstruction.derivatives field.2 p=rotateJets v b c Phi dPhi) :
    KWTargetSource.source field p =
      rotateSource v b (frameSource (fermiStructure c) (fermiDivergences c) A Phi dA dPhi) := by
  change cartesianSource (field.1 p) (field.2 p)
    (KWStaticKWReconstruction.derivatives field.1 p)
    (KWStaticKWReconstruction.derivatives field.2 p)=_
  rw [hA,hPhi,hdA,hdPhi]
  exact source_covariance v b c hn A Phi dA dPhi

end KWTargetFermiSourceTransport
