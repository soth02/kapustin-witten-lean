import A4NahmRotation

/-! Identification with the accepted actual single-valued gauge. The full
leading-data adjoint action is its action followed by the polynomial phase
rotation, with no global SU2 lift of that phase selected. -/
noncomputable section
namespace KWA4NahmGauge
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWSU2Coordinates KWA4Quaternion KWA4Fixtures KWA4FrameExtraction KWA4BodyAlgebra
open KWA4BodyFrame KWA4ActualGauge KWA4PhaseJet KWA4BoundaryPhase KWA4NahmRotation

theorem action_rotation (c s : ℝ) (h : c^2+s^2=1) (a : ℝ) (v w : Vec) :
    action a (rotation c s v) (rotation c s w) = rotation c s (action a v w) := by
  unfold action
  rw [rotation_dot c s h,rotation_dot c s h,rotation_bracket c s h]
  ext i
  fin_cases i <;> simp [rotation] <;> ring

theorem action_inverse (a : ℝ) (v w : Vec) (hu : a^2+KWA4Quaternion.dot v v=1) :
    action a (-v) (action a v w) = w := by
  apply matrix_injective
  rw [←spin_conjugation,←spin_conjugation,←spin_conjTranspose a v,Matrix.conjTranspose_conjTranspose]
  have hi := spin_unitary a v hu
  calc
    _ = ((spin a v).conjTranspose * spin a v) * matrix w *
      ((spin a v).conjTranspose * spin a v) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hi,one_mul,mul_one]

theorem inverse_extracted_action (Q : Rot)
    (ho : Q.transpose*Q=1) (hd : Q.det=1) (ht : 0<1+Q.trace) (w : Vec) :
    action (scalarPart Q) (-vectorPart Q) w = Q.transpose.mulVec w := by
  have hu := (extracted_unit Q ho hd ht).2
  have hQt : Q*Q.transpose=1 := Matrix.mul_eq_one_comm.mp ho
  have hh := action_inverse (scalarPart Q) (vectorPart Q) (Q.transpose.mulVec w) hu
  rw [extracted_action Q ho hd ht,Matrix.mulVec_mulVec,hQt,Matrix.one_mulVec] at hh
  exact hh

/-- The accepted gauge k composed with the phase action is precisely U.
This fixes both the inverse-frame choice and the polynomial rotation sign. -/
theorem actualGauge_phase_action (d : Data) (s : Amplitude) (q : BoundaryPoint)
    (hq : q ∈ ordinaryBoundary d)
    (ho : (frameMatrix3 d s q).transpose*frameMatrix3 d s q=1)
    (hd : (frameMatrix3 d s q).det=1) (ht : 0<1+(frameMatrix3 d s q).trace)
    (w : Vec) :
    actualGauge d s q * matrix ((phaseMatrix (phaseC d q) (phaseS d q)).mulVec w) *
      (actualGauge d s q).conjTranspose = matrix ((nahmRotation d s q).mulVec w) := by
  rw [actualGauge,spin_conjugation,phaseMatrix_action]
  have hneg : -rotation (phaseC d q) (phaseS d q) (vectorPart (frameMatrix3 d s q)) =
      rotation (phaseC d q) (phaseS d q) (-vectorPart (frameMatrix3 d s q)) := by
    ext i
    fin_cases i <;> simp [rotation] <;> ring
  rw [hneg,action_rotation _ _ (phase_unit d q hq),inverse_extracted_action _ ho hd ht]
  rw [nahmRotation,←Matrix.mulVec_mulVec,phaseMatrix_action]

theorem small_actualGauge_phase_action (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s<rho →
      ∀ q ∈ ordinaryBoundary d, ∀ w : Vec,
        actualGauge d s q * matrix ((phaseMatrix (phaseC d q) (phaseS d q)).mulVec w) *
          (actualGauge d s q).conjTranspose = matrix ((nahmRotation d s q).mulVec w) := by
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨rt,hrt,ht⟩ := KWA4SmallFrameLift.uniform_trace_gap d hd
  refine ⟨min rg rt,lt_min hrg hrt,?_⟩
  intro s hs q hq w
  have hQ := (hg s (hs.trans_le (min_le_left _ _))).2.2 q
  exact actualGauge_phase_action d s q hq hQ.1 hQ.2
    (lt_of_lt_of_le (by norm_num) (ht s (hs.trans_le (min_le_right _ _)) q)) w

end KWA4NahmGauge
