import FermiSourceTransport
import OrdinaryLeadingCancellation
import Mathlib.LinearAlgebra.Matrix.Adjugate
noncomputable section
namespace KWFrameSourceTransport
open KWStaticKWAlgebra KWTargetFermiResidual KWTargetFermiSourceTransport
open KWOrdinaryLeadingCancellation
abbrev Rotation := Matrix (Fin 3) (Fin 3) ℝ
abbrev Two := Fin 6 → Vec

def extend (Q : Rotation) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![Q 0 0,Q 0 1,Q 0 2,0],![Q 1 0,Q 1 1,Q 1 2,0],
    ![Q 2 0,Q 2 1,Q 2 2,0],![0,0,0,1]]
def rotateField (Q : Rotation) (A : Fields) : Fields :=
  fun i=>∑a:Fin 4,extend Q i a • A a
def connectionJets (k : Fin 3 → Vec) (A : Fields) (dA : Jets) : Jets :=
  fun i j=>dA i j+∑a:Fin 4,omega k j a i • A a
def constantJets (Q : Rotation) (dA : Jets) : Jets :=
  fun i j=>∑a:Fin 4,∑b:Fin 4,(extend Q i a*extend Q j b) • dA a b
def rotateJets (Q : Rotation) (k : Fin 3 → Vec) (A : Fields) (dA : Jets) : Jets :=
  constantJets Q (connectionJets k A dA)
def minor (Q : Rotation) (i j a b : Fin 3) : ℝ := Q i a*Q j b-Q i b*Q j a
def rotateTwo (Q : Rotation) (F : Two) : Two :=
  ![minor Q 0 1 0 1 • F 0+minor Q 0 1 0 2 • F 1+minor Q 0 1 1 2 • F 3,
    minor Q 0 2 0 1 • F 0+minor Q 0 2 0 2 • F 1+minor Q 0 2 1 2 • F 3,
    Q 0 0 • F 2+Q 0 1 • F 4+Q 0 2 • F 5,
    minor Q 1 2 0 1 • F 0+minor Q 1 2 0 2 • F 1+minor Q 1 2 1 2 • F 3,
    Q 1 0 • F 2+Q 1 1 • F 4+Q 1 2 • F 5,
    Q 2 0 • F 2+Q 2 1 • F 4+Q 2 2 • F 5]
def rotateSource (Q : Rotation) (E : Fin 7 → Vec) : Fin 7 → Vec :=
  let F:=rotateTwo Q (fun i=>E i.castSucc)
  ![F 0,F 1,F 2,F 3,F 4,F 5,E 6]
private def pack (F : Fin 4→Fin 4→Vec) : Two := ![F 0 1,F 0 2,F 0 3,F 1 2,F 1 3,F 2 3]
private def star (F : Two) : Two := ![F 5,-F 4,F 3,F 2,-F 1,F 0]
private def flat (A Phi : Fields) (dA : Jets) : Two :=
  pack (fun i j=>curvature A dA i j-bracket (Phi i) (Phi j))
private def extPhi (A Phi : Fields) (dPhi : Jets) : Two :=
  pack (KWStaticKWAlgebra.exterior A Phi dPhi)

private theorem adjugate_eq (Q : Rotation) (ho : Q.transpose*Q=1) (hd : Q.det=1) :
    Q.adjugate=Q.transpose := by
  calc
    Q.adjugate=1*Q.adjugate := (Matrix.one_mul _).symm
    _=(Q.transpose*Q)*Q.adjugate := by rw [ho]
    _=Q.transpose*(Q*Q.adjugate) := Matrix.mul_assoc _ _ _
    _=Q.transpose := by rw [Matrix.mul_adjugate,hd]; simp

private theorem minor_values (Q : Rotation) (ho : Q.transpose*Q=1) (hd : Q.det=1) :
    minor Q 0 1 0 1=Q 2 2 ∧ minor Q 0 1 0 2= -Q 2 1 ∧ minor Q 0 1 1 2=Q 2 0 ∧
    minor Q 0 2 0 1= -Q 1 2 ∧ minor Q 0 2 0 2=Q 1 1 ∧ minor Q 0 2 1 2= -Q 1 0 ∧
    minor Q 1 2 0 1=Q 0 2 ∧ minor Q 1 2 0 2= -Q 0 1 ∧ minor Q 1 2 1 2=Q 0 0 := by
  have hh:=adjugate_eq Q ho hd
  rw [Matrix.adjugate_fin_three] at hh
  have h (i j:Fin 3):=congrFun (congrFun hh i) j
  simp only [Matrix.transpose_apply,Matrix.of_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two] at h
  dsimp [minor]
  exact ⟨h 2 2,by have hh:=h 1 2; change -(Q 0 0*Q 1 2)+Q 0 2*Q 1 0=Q 2 1 at hh; linarith,h 0 2,by have hh:=h 2 1; change -(Q 0 0*Q 2 1)+Q 0 1*Q 2 0=Q 1 2 at hh; linarith,h 1 1,
    by have hh:=h 0 1; norm_num at hh; linarith,h 2 0,by have hh:=h 1 0; norm_num at hh; linarith,h 0 0⟩

private theorem rotate_star (Q : Rotation) (ho : Q.transpose*Q=1) (hd : Q.det=1) (F : Two) :
    rotateTwo Q (star F)=star (rotateTwo Q F) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩:=minor_values Q ho hd
  ext i a
  fin_cases i <;> fin_cases a <;>
    simp [rotateTwo,star,h0,h1,h2,h3,h4,h5,h6,h7,h8] <;> ring

set_option maxHeartbeats 0 in
private theorem spin_correction (k : Fin 3 → Vec) (A Phi : Fields) (dA dPhi : Jets) :
    cartesianSource A Phi (connectionJets k A dA) (connectionJets k Phi dPhi)=
    frameSource (frameStructure k) (divergences k) A Phi dA dPhi := by
  ext row a
  fin_cases row <;> fin_cases a <;>
    simp [cartesianSource,frameSource,frameKWRow,frameCurvature,frameExterior,
      frameCodivergence,kwRow,curvature,KWStaticKWAlgebra.exterior,codivergence,
      hodge,bracket,connectionJets,frameStructure,divergences,omega,extendSpin,
      Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail] <;> ring

private def gram (Q : Rotation) (a b : Fin 3) : ℝ := ∑i:Fin 3,Q i a*Q i b
private theorem gram_eq (Q : Rotation) (ho : Q.transpose*Q=1) (a b : Fin 3) :
    gram Q a b=if a=b then 1 else 0 := by
  have h:=congrFun (congrFun ho a) b
  simpa [gram,Matrix.mul_apply,Matrix.one_apply] using h

set_option maxHeartbeats 0 in
private theorem flat_rotate (Q : Rotation) (A Phi : Fields) (dA : Jets) :
    flat (rotateField Q A) (rotateField Q Phi) (constantJets Q dA)=rotateTwo Q (flat A Phi dA) := by
  ext i a
  fin_cases i <;> fin_cases a <;>
    simp [flat,pack,rotateTwo,minor,rotateField,constantJets,extend,curvature,bracket,
      Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail] <;> ring

set_option maxHeartbeats 0 in
private theorem exterior_rotate (Q : Rotation) (A Phi : Fields) (dPhi : Jets) :
    extPhi (rotateField Q A) (rotateField Q Phi) (constantJets Q dPhi)=rotateTwo Q (extPhi A Phi dPhi) := by
  ext i a
  fin_cases i <;> fin_cases a <;>
    simp [extPhi,pack,rotateTwo,minor,rotateField,constantJets,extend,KWStaticKWAlgebra.exterior,bracket,
      Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail] <;> ring

set_option maxHeartbeats 0 in
private theorem codiv_rotate (Q : Rotation) (ho : Q.transpose*Q=1)
    (A Phi : Fields) (dPhi : Jets) :
    codivergence (rotateField Q A) (rotateField Q Phi) (constantJets Q dPhi)=codivergence A Phi dPhi := by
  calc
    _= -(∑a:Fin 3,∑b:Fin 3,gram Q a b • (dPhi a.castSucc b.castSucc+
        bracket (A a.castSucc) (Phi b.castSucc)))-dPhi 3 3-bracket (A 3) (Phi 3) := by
      ext k
      fin_cases k <;>
        simp [codivergence,rotateField,constantJets,extend,gram,bracket,
          Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail] <;> ring
    _=codivergence A Phi dPhi := by
      ext k
      fin_cases k <;>
        simp [gram_eq Q ho,codivergence,Fin.sum_univ_succ] <;> ring

private theorem rotateTwo_add (Q : Rotation) (F G : Two) :
    rotateTwo Q (F+G)=rotateTwo Q F+rotateTwo Q G := by
  ext i a
  fin_cases i <;> simp [rotateTwo,smul_add] <;> ring

private def assemble (F : Two) (g : Vec) : Fin 7→Vec := ![F 0,F 1,F 2,F 3,F 4,F 5,g]
private theorem source_split (A Phi : Fields) (dA dPhi : Jets) :
    cartesianSource A Phi dA dPhi=assemble (flat A Phi dA+star (extPhi A Phi dPhi)) (codivergence A Phi dPhi) := by
  ext i a
  fin_cases i <;> simp [cartesianSource,assemble,flat,extPhi,pack,star,kwRow,hodge]
private theorem rotate_assemble (Q : Rotation) (F : Two) (g : Vec) :
    rotateSource Q (assemble F g)=assemble (rotateTwo Q F) g := by
  ext i a
  fin_cases i <;> simp [rotateSource,assemble,rotateTwo]

private theorem constant_covariance (Q : Rotation) (ho : Q.transpose*Q=1) (hd : Q.det=1)
    (A Phi : Fields) (dA dPhi : Jets) :
    cartesianSource (rotateField Q A) (rotateField Q Phi) (constantJets Q dA) (constantJets Q dPhi)=
    rotateSource Q (cartesianSource A Phi dA dPhi) := by
  rw [source_split,flat_rotate,exterior_rotate,codiv_rotate Q ho,source_split,
    rotate_assemble,rotateTwo_add,rotate_star Q ho hd]

/-- General height-fixed oriented orthogonal transport of all seven physical
KW rows. Structure, divergence and frame derivative corrections are derived
from the same nine free spin coefficients. No field component or curvature is
set to zero. Actual field/jet realization is a separate chain-rule consumer. -/
theorem source_covariance (Q : Rotation) (ho : Q.transpose*Q=1) (hd : Q.det=1)
    (k : Fin 3→Vec) (A Phi : Fields) (dA dPhi : Jets) :
    cartesianSource (rotateField Q A) (rotateField Q Phi)
      (rotateJets Q k A dA) (rotateJets Q k Phi dPhi)=
    rotateSource Q (frameSource (frameStructure k) (divergences k) A Phi dA dPhi) := by
  unfold rotateJets
  rw [constant_covariance Q ho hd,spin_correction]

end KWFrameSourceTransport
