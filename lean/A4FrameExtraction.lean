import A4Fixtures
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.NoncommRing

/-! Extraction from an actual oriented orthogonal three-dimensional matrix.
The quaternion norm and reconstruction are conclusions, not hypotheses. -/
noncomputable section
set_option maxHeartbeats 0
open scoped Matrix
namespace KWA4FrameExtraction
open KWSU2Coordinates KWA4Quaternion KWA4Fixtures
abbrev Rot := Matrix (Fin 3) (Fin 3) ℝ

def axial (Q:Rot) : Vec := ![Q 2 1-Q 1 2,Q 0 2-Q 2 0,Q 1 0-Q 0 1]

private theorem adjugate_eq_transpose (Q:Rot) (ho:Qᵀ*Q=1) (hd:Q.det=1) :
    Q.adjugate=Qᵀ := by
  calc
    Q.adjugate=Qᵀ*(Q*Q.adjugate) := by rw [←Matrix.mul_assoc,ho,one_mul]
    _=Qᵀ := by rw [Matrix.mul_adjugate,hd,one_smul,mul_one]

private theorem quadratic_identity (Q:Rot) :
    Q*Q=Q.trace • Q+Q.adjugate-Q.adjugate.trace • (1:Rot) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_three,Matrix.trace,Matrix.mul_apply,
      Fin.sum_univ_three,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring

private theorem quadratic_SO (Q:Rot) (ho:Qᵀ*Q=1) (hd:Q.det=1) :
    Q*Q=Q.trace • Q+Qᵀ-Q.trace • (1:Rot) := by
  rw [quadratic_identity,adjugate_eq_transpose Q ho hd,Matrix.trace_transpose]

private theorem skew_square (Q:Rot) (ho:Qᵀ*Q=1) (hd:Q.det=1) :
    (Q-Qᵀ)*(Q-Qᵀ)=(1+Q.trace) • (Q+Qᵀ-(2:ℝ) • (1:Rot)) := by
  have hr:Q*Qᵀ=1:=Matrix.mul_eq_one_comm.mp ho
  have hq:=quadratic_SO Q ho hd
  have ht:=quadratic_SO Qᵀ (by simpa using hr) (by simpa using hd)
  simp only [Matrix.transpose_transpose,Matrix.trace_transpose] at ht
  rw [sub_mul,mul_sub,mul_sub,ho,hr,hq,ht]
  ext i j
  simp
  ring

private theorem axial_square (Q:Rot) :
    (Q-Qᵀ)*(Q-Qᵀ)=Matrix.vecMulVec (axial Q) (axial Q)-dot (axial Q) (axial Q) • (1:Rot) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axial,dot,Matrix.mul_apply,Fin.sum_univ_three,Matrix.vecMulVec,
      Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring

private theorem axial_norm (Q:Rot) (ho:Qᵀ*Q=1) (hd:Q.det=1) :
    dot (axial Q) (axial Q)=(1+Q.trace)*(3-Q.trace) := by
  have h:=congrArg Matrix.trace ((axial_square Q).symm.trans (skew_square Q ho hd))
  simp [Matrix.trace,Fin.sum_univ_three,Matrix.vecMulVec,axial,dot,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] at *
  nlinarith

private theorem reconstruction_numerator (Q:Rot) (ho:Qᵀ*Q=1) (hd:Q.det=1) :
    (2*(1+Q.trace)) • Q=(Q.trace^2-1) • (1:Rot)+
      Matrix.vecMulVec (axial Q) (axial Q)+(1+Q.trace) • (Q-Qᵀ) := by
  have hn:=axial_norm Q ho hd
  have he:Matrix.vecMulVec (axial Q) (axial Q)=
      (1+Q.trace) • (Q+Qᵀ-(2:ℝ) • (1:Rot))+dot (axial Q) (axial Q) • (1:Rot) := by
    rw [←skew_square Q ho hd,axial_square]
    abel
  rw [he,hn]
  ext i j
  simp
  ring


private theorem dot_smul (c d:ℝ) (v w:Vec) :
    dot (c • v) (d • w)=c*d*dot v w := by simp [dot]; ring

private theorem dot_smul_left (c:ℝ) (v w:Vec) :
    dot (c • v) w=c*dot v w := by simp [dot]; ring

private theorem bracket_smul_left (c:ℝ) (v w:Vec) :
    bracket (c • v) w=c • bracket v w := by
  ext i
  fin_cases i <;> simp [bracket] <;> ring

private theorem extraction_scale (Q:Rot) :
    vectorPart Q=(1/(4*scalarPart Q)) • axial Q := by
  ext i
  fin_cases i <;> simp [vectorPart,axial] <;> ring

private theorem scalar_positive_square (Q:Rot) (ht:0<1+Q.trace) :
    0<scalarPart Q ∧ 4*(scalarPart Q)^2=1+Q.trace := by
  constructor
  · exact div_pos (Real.sqrt_pos.2 ht) (by norm_num)
  · have h:=Real.sq_sqrt ht.le
    unfold scalarPart
    nlinarith

theorem extracted_unit (Q:Rot) (ho:Qᵀ*Q=1) (hd:Q.det=1) (ht:0<1+Q.trace) :
    0<scalarPart Q ∧ (scalarPart Q)^2+dot (vectorPart Q) (vectorPart Q)=1 := by
  obtain ⟨ha,hs⟩:=scalar_positive_square Q ht
  refine ⟨ha,?_⟩
  rw [extraction_scale,dot_smul,axial_norm Q ho hd]
  have he:Q.trace=4*(scalarPart Q)^2-1:=by linarith
  rw [he]
  field_simp [ne_of_gt ha]
  ring

private theorem skew_mulVec (Q:Rot) (w:Vec) :
    (Q-Qᵀ).mulVec w=bracket (axial Q) w := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,axial,bracket,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail] <;> ring

private theorem outer_mulVec (v w:Vec) :
    (Matrix.vecMulVec v v).mulVec w=dot v w • v := by
  ext i
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.vecMulVec,dot]
  ring

theorem extracted_action (Q:Rot) (ho:Qᵀ*Q=1) (hd:Q.det=1) (ht:0<1+Q.trace)
    (w:Vec) : action (scalarPart Q) (vectorPart Q) w=Q.mulVec w := by
  obtain ⟨ha,hs⟩:=scalar_positive_square Q ht
  have he:Q.trace=4*(scalarPart Q)^2-1:=by linarith
  have hm:=congrArg (fun A:Rot=>A.mulVec w) (reconstruction_numerator Q ho hd)
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,
    outer_mulVec,skew_mulVec] at hm
  rw [action,extraction_scale,dot_smul,dot_smul_left,bracket_smul_left,
    axial_norm Q ho hd]
  ext i
  have hi:=congrArg (fun z:Vec=>z i) hm
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul] at hi ⊢
  rw [he] at hi ⊢
  field_simp [ne_of_gt ha]
  nlinarith

/-- The actual extracted matrix is SU2 and its adjoint recovers the entire
input rotation. No reconstruction or quaternion normalization is a premise. -/
theorem extracted_SU2 (Q:Rot) (ho:Qᵀ*Q=1) (hd:Q.det=1) (ht:0<1+Q.trace) :
    let q:=spin (scalarPart Q) (vectorPart Q)
    q.conjTranspose*q=1 ∧ Matrix.det q=1 ∧
      ∀w:Vec,q*matrix w*q.conjTranspose=matrix (Q.mulVec w) := by
  obtain ⟨_,hu⟩:=extracted_unit Q ho hd ht
  refine ⟨spin_unitary _ _ hu,?_,?_⟩
  · rw [spin_det,hu]
    norm_num
  · intro w
    rw [spin_conjugation,extracted_action Q ho hd ht]

end KWA4FrameExtraction
