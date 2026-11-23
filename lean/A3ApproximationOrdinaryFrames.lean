import ActualFrameReconstruction
import BentOrdinaryBoundary
import A1CollarComparison

noncomputable section
namespace KWA3ApproximationOrdinaryFrames
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWStaticKWAlgebra
open KWFrameFieldJets KWActualFrameReconstruction

theorem physical_frame_read (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (A : Field) (p : Point) :
    KWTargetBoundary.frameRead (frameMatrix4 d s p)
      (oneFormPullback (Function.invFun (collarMap d s)) A) (collarMap d s p) =
      KWOrdinaryFrameFields.frameRead d s A p := by
  have hv := physical_field_value d hd s hg A p
  obtain ⟨_,h0,h1,h2⟩ := hg.2.2.2.2.2.2 (boundaryPoint p)
  have ho := frameMatrix4_orthogonal d s p h0 h1 h2
  ext a k
  simp only [KWTargetBoundary.frameRead,hv,rotatedField,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul]
  have hh (b : Fin 4) : (∑ i : Fin 4, frameMatrix4 d s p i a * frameMatrix4 d s p i b) =
      if a=b then 1 else 0 := by
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using congrFun (congrFun ho a) b
  simp_rw [hh]
  simp

theorem approximation_low_read (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (q : BoundaryPoint) (y : ℝ) (hy : y ≤ d.Y) :
    ordinaryRead d s (approximation d s).1 q y =
      KWOrdinaryFrameFields.frameRead d s (collar d s).1 (extendPoint q y) ∧
    ordinaryRead d s (approximation d s).2 q y =
      KWOrdinaryFrameFields.frameRead d s (collar d s).2 (extendPoint q y) := by
  have he := KWTargetBentBoundaryPullback.approximation_low d s hd
    (collarMap d s (extendPoint q y)) hy
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  constructor
  · unfold ordinaryRead KWTargetBoundary.frameRead
    change (fun a k => ∑ i, frameMatrix4 d s (extendPoint q y) i a *
      (approximation d s).1 (collarMap d s (extendPoint q y)) i k) = _
    rw [show (approximation d s).1 (collarMap d s (extendPoint q y)) =
      (physicalCollar d s).1 (collarMap d s (extendPoint q y)) from h1]
    exact physical_frame_read d hd s hg _ _
  · unfold ordinaryRead KWTargetBoundary.frameRead
    change (fun a k => ∑ i, frameMatrix4 d s (extendPoint q y) i a *
      (approximation d s).2 (collarMap d s (extendPoint q y)) i k) = _
    rw [show (approximation d s).2 (collarMap d s (extendPoint q y)) =
      (physicalCollar d s).2 (collarMap d s (extendPoint q y)) from h2]
    exact physical_frame_read d hd s hg _ _

theorem frame_read_norm_bound (d : Data) (s : Amplitude) (A : Field) (p : Point) (y : ℝ) :
    ‖y • KWOrdinaryFrameFields.frameRead d s A p‖ ≤
      4 * ‖KWOrdinaryFrameFields.frameDirection d s p‖ * ‖y • A p‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  have he : (y • KWOrdinaryFrameFields.frameRead d s A p) a k =
      ∑ i : Fin 4, KWOrdinaryFrameFields.frameDirection d s p a i * (y • A p) i k := by
    simp [KWOrdinaryFrameFields.frameRead,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]
  rw [he]
  calc
    _ ≤ ∑ i : Fin 4, ‖KWOrdinaryFrameFields.frameDirection d s p a i * (y • A p) i k‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖KWOrdinaryFrameFields.frameDirection d s p‖ * ‖y • A p‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul ((norm_le_pi_norm _ i).trans (norm_le_pi_norm _ a))
        ((norm_le_pi_norm _ k).trans (norm_le_pi_norm _ i)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

end KWA3ApproximationOrdinaryFrames
