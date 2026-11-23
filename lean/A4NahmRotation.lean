import A4ActualGaugeConnection

/-! The global adjoint rotation for simultaneous ordinary leading data.
The matrix acts on Lie-algebra coefficient vectors, not on coordinates. -/
noncomputable section
namespace KWA4NahmRotation
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWSU2Coordinates KWA4FrameExtraction KWA4BoundaryPhase KWA4PhaseJet

def phaseMatrix (c s : ℝ) : Rot := !![1,0,0;0,c,-s;0,s,c]

/-- Forward adjoint rotation from the standard physical Nahm triad.
Its transpose is the normalizing gauge. Physical coordinate axes are fixed. -/
def nahmRotation (d : Data) (s : Amplitude) (q : BoundaryPoint) : Rot :=
  phaseMatrix (phaseC d q) (phaseS d q) * (frameMatrix3 d s q).transpose

theorem phaseMatrix_action (c s : ℝ) (v : Vec) :
    (phaseMatrix c s).mulVec v = rotation c s v := by
  ext i
  fin_cases i <;> simp [phaseMatrix,rotation,Matrix.mulVec,dotProduct,Fin.sum_univ_three,sub_eq_add_neg]

theorem phaseMatrix_orthogonal (c s : ℝ) (h : c^2+s^2=1) :
    (phaseMatrix c s).transpose * phaseMatrix c s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phaseMatrix,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply] <;> nlinarith

theorem phaseMatrix_det (c s : ℝ) (h : c^2+s^2=1) : (phaseMatrix c s).det=1 := by
  simpa [phaseMatrix,Matrix.det_fin_three,pow_two] using h

theorem nahmRotation_orthogonal (d : Data) (s : Amplitude) (q : BoundaryPoint)
    (hq : q ∈ ordinaryBoundary d) (hQ : (frameMatrix3 d s q).transpose * frameMatrix3 d s q = 1) :
    (nahmRotation d s q).transpose * nahmRotation d s q = 1 := by
  have hp := phaseMatrix_orthogonal _ _ (phase_unit d q hq)
  have hQt : frameMatrix3 d s q * (frameMatrix3 d s q).transpose = 1 := Matrix.mul_eq_one_comm.mp hQ
  simp only [nahmRotation,Matrix.transpose_mul,Matrix.transpose_transpose]
  calc
    _ = frameMatrix3 d s q * ((phaseMatrix (phaseC d q) (phaseS d q)).transpose *
      phaseMatrix (phaseC d q) (phaseS d q)) * (frameMatrix3 d s q).transpose := by simp [Matrix.mul_assoc]
    _ = 1 := by rw [hp,mul_one,hQt]

theorem nahmRotation_det (d : Data) (s : Amplitude) (q : BoundaryPoint)
    (hq : q ∈ ordinaryBoundary d) (hQ : (frameMatrix3 d s q).det=1) :
    (nahmRotation d s q).det=1 := by
  rw [nahmRotation,Matrix.det_mul,Matrix.det_transpose,phaseMatrix_det _ _ (phase_unit d q hq),hQ,mul_one]

theorem small_nahmRotation_SO3 (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ q ∈ ordinaryBoundary d,
        (nahmRotation d s q).transpose * nahmRotation d s q = 1 ∧
          (nahmRotation d s q).det=1 := by
  obtain ⟨rho,hrho,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs q hq
  have hQ := (hg s hs).2.2 q
  exact ⟨nahmRotation_orthogonal d s q hq hQ.1,nahmRotation_det d s q hq hQ.2⟩

end KWA4NahmRotation
