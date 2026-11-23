import A4NahmRotation
import ActualFrameReconstruction

/-! Leading Higgs normalization of the literal chart covector, transported
to physical Cartesian coordinates with the actual inverse Jacobian. -/
noncomputable section
namespace KWA4NahmTau
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWStaticKWAlgebra
open KWA4NahmRotation KWA4BoundaryPhase KWOrdinaryDirections KWOrdinaryFrameFields
open KWActualFrameReconstruction KWFrameFieldJets

def chartTau (d : Data) (s : Amplitude) : Field :=
  fun p => ordinaryTau d s (boundaryPoint p)

def physicalTau (d : Data) (s : Amplitude) : Field :=
  oneFormPullback (Function.invFun (collarMap d s)) (chartTau d s)

def standardTriad : Fields := ![![1,0,0],![0,1,0],![0,0,1],0]

/-- Duality is proved from the actual inverse-collar derivative. It is not
an identification of the Jacobian with an orthogonal frame. -/
theorem read_theta (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (b : Fin 3) (i : Fin 4) :
    (∑ j : Fin 4,frameDirection d s p i j * extendCovector (theta d s (boundaryPoint p) b) j) =
      if i=b.castSucc then 1 else 0 := by
  fin_cases i
  · have h := theta_duality d hd s hg p b 0
    fin_cases b <;> simpa [frameDirection,extendCovector,Fin.sum_univ_succ,direction,boundaryPoint,
      mul_comm,eq_comm] using h
  · have h := theta_duality d hd s hg p b 1
    fin_cases b <;> simpa [frameDirection,extendCovector,Fin.sum_univ_succ,direction,boundaryPoint,
      mul_comm,eq_comm] using h
  · have h := theta_duality d hd s hg p b 2
    fin_cases b <;> simpa [frameDirection,extendCovector,Fin.sum_univ_succ,direction,boundaryPoint,
      mul_comm,eq_comm] using h
  · fin_cases b <;> simp [frameDirection,coordinateVector,Pi.single_apply,extendCovector,
      Fin.sum_univ_succ]

theorem read_chartTau (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) :
    KWOrdinaryFrameFields.frameRead d s (chartTau d s) p = ordinaryTauFrame d (boundaryPoint p) := by
  have he (i : Fin 4) : KWOrdinaryFrameFields.frameRead d s (chartTau d s) p i =
      (∑ j : Fin 4,frameDirection d s p i j * extendCovector (theta d s (boundaryPoint p) 0) j) • T +
      (∑ j : Fin 4,frameDirection d s p i j * extendCovector (theta d s (boundaryPoint p) 1) j) • boundaryT1 d (boundaryPoint p) +
      (∑ j : Fin 4,frameDirection d s p i j * extendCovector (theta d s (boundaryPoint p) 2) j) • boundaryT2 d (boundaryPoint p) := by
    ext k
    simp [KWOrdinaryFrameFields.frameRead,chartTau,ordinaryTau,Finset.sum_add_distrib,
      Finset.sum_mul,mul_add,mul_assoc]
  ext i
  rw [he,read_theta d hd s hg,read_theta d hd s hg,read_theta d hd s hg]
  fin_cases i <;> simp [ordinaryTauFrame]

/-- The physical leading field is the rotated orthonormal triad. This
identity has already performed the literal inverse one-form pullback. -/
theorem physical_tau_rotated (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) :
    physicalTau d s (collarMap d s p) =
      fun i => ∑ a : Fin 4,frameMatrix4 d s p i a • ordinaryTauFrame d (boundaryPoint p) a := by
  rw [physicalTau,physical_field_value d hd s hg]
  change (fun i => ∑ a : Fin 4,frameMatrix4 d s p i a •
    KWOrdinaryFrameFields.frameRead d s (chartTau d s) p a) = _
  rw [read_chartTau d hd s hg p]

/-- Spatial Cartesian columns of the leading Higgs field are exactly Ue_i,
where U=R_phase Q transpose acts only on Lie-algebra coefficients. -/
theorem physical_tau_spatial (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (i : Fin 3) :
    physicalTau d s (collarMap d s p) i.castSucc =
      (nahmRotation d s (boundaryPoint p)).mulVec (basis i) := by
  rw [physical_tau_rotated d hd s hg]
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [ordinaryTauFrame,frameMatrix4,nahmRotation,phaseMatrix,Matrix.mulVec,Matrix.mul_apply,
      dotProduct,Fin.sum_univ_succ,basis,Pi.single_apply,phaseC,phaseS,boundaryT1,boundaryT2,
      M1,M2,T,Matrix.vecHead,Matrix.vecTail,div_eq_mul_inv] <;> ring

theorem physical_tau_normal (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) : physicalTau d s (collarMap d s p) 3=0 := by
  rw [physical_tau_rotated d hd s hg]
  simp [frameMatrix4,ordinaryTauFrame,Fin.sum_univ_succ]

/-- Exact normalization of all physical Higgs columns, with the original
Euclidean coordinates unchanged and the normal column zero. -/
theorem normalized_physical_tau (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (hp : boundaryPoint p ∈ ordinaryBoundary d) :
    (fun i => (nahmRotation d s (boundaryPoint p)).transpose.mulVec
      (physicalTau d s (collarMap d s p) i)) = standardTriad := by
  obtain ⟨_,h0,h1,h2⟩ := hg.2.2.2.2.2.2 (boundaryPoint p)
  have hQ := frameMatrix3_orthogonal d s (boundaryPoint p) h0 h1 h2
  have hu := nahmRotation_orthogonal d s (boundaryPoint p) hp hQ
  have ht (i : Fin 3) : (nahmRotation d s (boundaryPoint p)).transpose.mulVec
      (physicalTau d s (collarMap d s p) i.castSucc) = basis i := by
    rw [physical_tau_spatial d hd s hg,Matrix.mulVec_mulVec,hu,Matrix.one_mulVec]
  ext i k
  fin_cases i
  · fin_cases k <;> simpa [standardTriad,basis,Pi.single_apply] using congrFun (ht 0) _
  · fin_cases k <;> simpa [standardTriad,basis,Pi.single_apply] using congrFun (ht 1) _
  · fin_cases k <;> simpa [standardTriad,basis,Pi.single_apply] using congrFun (ht 2) _
  · simp [physical_tau_normal d hd s hg,standardTriad]

end KWA4NahmTau
