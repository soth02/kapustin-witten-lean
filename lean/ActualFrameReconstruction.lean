import OrdinaryFrameFields
import FrameFieldJets
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The physical field is reconstructed from its actual inverse-collar
orthonormal coefficients. The full Jacobian is retained. -/
noncomputable section
namespace KWActualFrameReconstruction
open KWTargetApproximation KWTargetPerturbation KWOrdinaryDirections
open KWOrdinaryFrameFields KWFrameFieldJets

theorem frame_direction_inverse (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (a : Fin 4) :
    frameDirection d s p a =
      fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p)
        (fun j => frameMatrix4 d s p j a) := by
  have hcol (a : Fin 3) : physicalFrame d s p a =
      (fun j => frameMatrix4 d s p j a.castSucc) := by
    ext j
    fin_cases a <;> fin_cases j <;> rfl
  fin_cases a
  · change _ = fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p) (fun j => frameMatrix4 d s p j 0)
    exact congrArg (fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p)) (hcol 0)
  · change _ = fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p) (fun j => frameMatrix4 d s p j 1)
    exact congrArg (fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p)) (hcol 1)
  · change _ = fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p) (fun j => frameMatrix4 d s p j 2)
    exact congrArg (fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p)) (hcol 2)
  · have h : (fun j => frameMatrix4 d s p j 3)=coordinateVector 3 := by
      ext j
      fin_cases j <;> simp [frameMatrix4,coordinateVector,Pi.single_apply]
    change coordinateVector 3 = fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p) (fun j => frameMatrix4 d s p j 3)
    rw [h,inverse_height_direction d hd s hg p]

theorem inverse_axis_expansion (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (i : Fin 4) :
    fderiv ℝ (Function.invFun (collarMap d s)) (collarMap d s p) (coordinateVector i) =
      ∑ a : Fin 4, frameMatrix4 d s p i a • frameDirection d s p a := by
  obtain ⟨_,h0,h1,h2⟩ := hg.2.2.2.2.2.2 (boundaryPoint p)
  have hQ := frameMatrix4_orthogonal d s p h0 h1 h2
  have hQt : frameMatrix4 d s p*(frameMatrix4 d s p).transpose=1 :=
    Matrix.mul_eq_one_comm.mp hQ
  have he : coordinateVector i =
      ∑ a : Fin 4, frameMatrix4 d s p i a • (fun j => frameMatrix4 d s p j a) := by
    ext j
    have h := congrFun (congrFun hQt i) j
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,coordinateVector,
      Pi.single_apply,Finset.sum_apply,Pi.smul_apply,eq_comm] using h.symm
  conv_lhs => rw [he]
  simp only [map_sum,map_smul]
  congr 1
  ext a
  rw [frame_direction_inverse d hd s hg p a]

theorem physical_field_value (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (A : Field) (p : Point) :
    oneFormPullback (Function.invFun (collarMap d s)) A (collarMap d s p) =
      rotatedField (frameMatrix4 d s) (frameRead d s A) p := by
  have hinv : Function.invFun (collarMap d s) (collarMap d s p)=p :=
    Function.leftInverse_invFun hg.1.injective p
  ext i k
  simp only [oneFormPullback,hinv,rotatedField,frameRead,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]
  rw [inverse_axis_expansion d hd s hg p i]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Equality of actual total functions, so subsequent differentiation does
not require an assumed neighborhood identity. -/
theorem physical_field_eq_pushed (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (A : Field) :
    oneFormPullback (Function.invFun (collarMap d s)) A =
      pushedField (collarMap d s) (frameMatrix4 d s) (frameRead d s A) := by
  funext x
  obtain ⟨p,rfl⟩ := hg.1.surjective x
  rw [physical_field_value d hd s hg A p]
  change _ = rotatedField _ _ (Function.invFun (collarMap d s) (collarMap d s p))
  rw [Function.leftInverse_invFun hg.1.injective p]

end KWActualFrameReconstruction
