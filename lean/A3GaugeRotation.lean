import A3GaugeRows
import A4NahmGauge
import Mathlib.Tactic.NoncommRing

/-! The actual ordinary Nahm rotation supplies the Lie-homomorphism premise
of the finite eight-row covariance; its transpose is the inverse action. -/
noncomputable section
namespace KWA3GaugeRotation
open KWStaticKWAlgebra KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWA4Fixtures
open KWA4NahmRotation KWA4NahmGauge KWA4Quaternion KWA4FrameExtraction KWA4BoundaryPhase KWA4PhaseJet
open KWSU2Coordinates (matrix matrix_injective matrix_bracket Mat)

private theorem conjugated_product (g A B : Mat) (hu : g.conjTranspose*g=1) :
    (g*A*g.conjTranspose)*(g*B*g.conjTranspose) = g*(A*B)*g.conjTranspose := by
  calc
    _ = g*A*(g.conjTranspose*g)*B*g.conjTranspose := by noncomm_ring
    _ = _ := by rw [hu,mul_one]; simp only [mul_assoc]

/-- Unit quaternion adjoint action preserves the frozen real bracket. -/
theorem action_bracket (a : ℝ) (v x y : Vec) (hu : a^2+KWA4Quaternion.dot v v=1) :
    KWSU2Coordinates.bracket (action a v x) (action a v y) = action a v (KWSU2Coordinates.bracket x y) := by
  apply matrix_injective
  rw [matrix_bracket,←spin_conjugation,←spin_conjugation,←spin_conjugation]
  rw [conjugated_product _ _ _ (spin_unitary a v hu),
    conjugated_product _ _ _ (spin_unitary a v hu),←sub_mul,←mul_sub,←matrix_bracket]

/-- Forward action U=phase*Q^T uses the inverse extracted frame quaternion. -/
theorem nahmRotation_bracket (d : Data) (s : Amplitude) (q : BoundaryPoint)
    (hq : q ∈ ordinaryBoundary d)
    (ho : (frameMatrix3 d s q).transpose*frameMatrix3 d s q=1)
    (hd : (frameMatrix3 d s q).det=1) (ht : 0<1+(frameMatrix3 d s q).trace)
    (v w : Vec) :
    KWSU2Coordinates.bracket ((nahmRotation d s q).mulVec v) ((nahmRotation d s q).mulVec w) =
      (nahmRotation d s q).mulVec (KWSU2Coordinates.bracket v w) := by
  have hu := (extracted_unit _ ho hd ht).2
  have hn : (scalarPart (frameMatrix3 d s q))^2+
      KWA4Quaternion.dot (-vectorPart (frameMatrix3 d s q)) (-vectorPart (frameMatrix3 d s q))=1 := by
    simpa [KWA4Quaternion.dot] using hu
  simp only [nahmRotation,←Matrix.mulVec_mulVec,phaseMatrix_action]
  rw [rotation_bracket _ _ (phase_unit d q hq)]
  rw [←inverse_extracted_action _ ho hd ht,←inverse_extracted_action _ ho hd ht,
    ←inverse_extracted_action _ ho hd ht,action_bracket _ _ _ _ hn]

/-- Inverse action and bracket preservation follow without a chosen phase lift. -/
theorem transpose_bracket (U : Matrix (Fin 3) (Fin 3) ℝ) (ho : U.transpose*U=1)
    (hb : ∀v w, KWSU2Coordinates.bracket (U.mulVec v) (U.mulVec w)=U.mulVec (KWSU2Coordinates.bracket v w)) (v w : Vec) :
    KWSU2Coordinates.bracket (U.transpose.mulVec v) (U.transpose.mulVec w) = U.transpose.mulVec (KWSU2Coordinates.bracket v w) := by
  have hr : U*U.transpose=1 := Matrix.mul_eq_one_comm.mp ho
  have hinj : Function.Injective U.mulVec := by
    intro x y he
    have h := congrArg U.transpose.mulVec he
    simpa only [Matrix.mulVec_mulVec,ho,Matrix.one_mulVec] using h
  apply hinj
  rw [←hb,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hr,
    Matrix.one_mulVec,Matrix.one_mulVec,Matrix.one_mulVec]

def forwardLinear (d : Data) (s : Amplitude) (q : BoundaryPoint) : Vec →ₗ[ℝ] Vec :=
  (nahmRotation d s q).mulVecLin

def inverseLinear (d : Data) (s : Amplitude) (q : BoundaryPoint) : Vec →ₗ[ℝ] Vec :=
  (nahmRotation d s q).transpose.mulVecLin

/-- One geometric radius supplies both genuine Lie actions and both roundtrips
for every ordinary boundary point. No scalar/PDE/correction hypothesis occurs. -/
theorem small_actual_lie_actions (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho → ∀q∈ordinaryBoundary d,
      (∀v w,KWSU2Coordinates.bracket (forwardLinear d s q v) (forwardLinear d s q w)=forwardLinear d s q (KWSU2Coordinates.bracket v w)) ∧
      (∀v w,KWSU2Coordinates.bracket (inverseLinear d s q v) (inverseLinear d s q w)=inverseLinear d s q (KWSU2Coordinates.bracket v w)) ∧
      (∀v,inverseLinear d s q (forwardLinear d s q v)=v) ∧
      (∀v,forwardLinear d s q (inverseLinear d s q v)=v) := by
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨rt,hrt,ht⟩ := KWA4SmallFrameLift.uniform_trace_gap d hd
  refine ⟨min rg rt,lt_min hrg hrt,?_⟩
  intro s hs q hq
  have hQ := (hg s (hs.trans_le (min_le_left _ _))).2.2 q
  have hT : 0<1+(frameMatrix3 d s q).trace :=
    lt_of_lt_of_le (by norm_num) (ht s (hs.trans_le (min_le_right _ _)) q)
  have hU := nahmRotation_orthogonal d s q hq hQ.1
  have hUt : nahmRotation d s q*(nahmRotation d s q).transpose=1 := Matrix.mul_eq_one_comm.mp hU
  have hb := nahmRotation_bracket d s q hq hQ.1 hQ.2 hT
  refine ⟨hb,transpose_bracket _ hU hb,?_,?_⟩
  · intro v
    change (nahmRotation d s q).transpose.mulVec ((nahmRotation d s q).mulVec v)=v
    rw [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
  · intro v
    change (nahmRotation d s q).mulVec ((nahmRotation d s q).transpose.mulVec v)=v
    rw [Matrix.mulVec_mulVec,hUt,Matrix.one_mulVec]

/-- The actual inverse normalization instantiates all eight linearized rows,
including the original affine background gauge. Only its first gauge jet k
remains supplied here; no derivative realization is claimed. -/
theorem small_actual_inverse_linear_covariance (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho → ∀q∈ordinaryBoundary d,
      ∀k A P a b : Fields,∀da db : Jets,
      KWPrincipalSymbol.orderedRows
        (KWA3GaugeJet.gaugeConnection (inverseLinear d s q) k A)
        (KWA3GaugeJet.mappedFields (inverseLinear d s q) P)
        (KWA3GaugeJet.mappedFields (inverseLinear d s q) a)
        (KWA3GaugeJet.mappedFields (inverseLinear d s q) b)
        (KWA3GaugeJet.homogeneousJets (inverseLinear d s q) k a da)
        (KWA3GaugeJet.homogeneousJets (inverseLinear d s q) k b db) =
      fun r => inverseLinear d s q (KWPrincipalSymbol.orderedRows A P a b da db r) := by
  obtain ⟨rho,hrho,h⟩ := small_actual_lie_actions d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs q hq k A P a b da db
  exact KWA3GaugeRows.linear_rows_covariance (inverseLinear d s q)
    (h s hs q hq).2.1 k A P a b da db

/-- The same actual inverse normalization acts on the seven nonlinear KW rows
plus gauge, when the supplied connection jets satisfy explicit Maurer-Cartan. -/
theorem small_actual_inverse_full_covariance (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho → ∀q∈ordinaryBoundary d,
      ∀k A P B H a b : Fields,∀dA dP da dk : Jets,
      (∀i j,dk i j-dk j i=KWStaticKWAlgebra.bracket (k i) (k j)) →
      KWA3GaugeRows.fullRows
        (KWA3GaugeJet.gaugeConnection (inverseLinear d s q) k A)
        (KWA3GaugeJet.mappedFields (inverseLinear d s q) P)
        (KWA3GaugeJet.connectionJets (inverseLinear d s q) k A dA dk)
        (KWA3GaugeJet.homogeneousJets (inverseLinear d s q) k P dP)
        (KWA3GaugeJet.gaugeConnection (inverseLinear d s q) k B)
        (KWA3GaugeJet.mappedFields (inverseLinear d s q) H)
        (KWA3GaugeJet.mappedFields (inverseLinear d s q) a)
        (KWA3GaugeJet.mappedFields (inverseLinear d s q) b)
        (KWA3GaugeJet.homogeneousJets (inverseLinear d s q) k a da) =
      fun r => inverseLinear d s q (KWA3GaugeRows.fullRows A P dA dP B H a b da r) := by
  obtain ⟨rho,hrho,h⟩ := small_actual_lie_actions d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs q hq k A P B H a b dA dP da dk hMC
  exact KWA3GaugeRows.full_rows_covariance (inverseLinear d s q)
    (h s hs q hq).2.1 k A P B H a b dA dP da dk hMC
end KWA3GaugeRotation


