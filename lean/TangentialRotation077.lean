import ActualRotation076
import RotatedChain076
import RowsInterface074

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWLaneC077

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWSingular035B KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

open KWDeriv075 KWRot076 KWModeRot076 KWRows074

/-! ## 1. Slotwise angular-derivative facts become `derivPart` identities -/

theorem derivPart_lift077 (v : SliceCorrection) (r : ℝ) (w : sphere (0 : E3) 1)
    (jj : Fin 3) (c1 c2 : ℝ) (g1 g2 : Fin 24 → ℝ)
    (hg : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient v z (slot070 j)) w r jj = c1 * g1 j + c2 * g2 j) :
    derivPart (angularOutput v r w) jj = c1 • lift073 g1 + c2 • lift073 g2 := by
  rw [← lift073_smul, ← lift073_smul, ← lift073_add]
  refine ((lift073_eq_iff _ (derivPart (angularOutput v r w) jj)).mpr ?_).symm
  intro j
  exact (hg j).symm

theorem derivPart_lift077_one (v : SliceCorrection) (r : ℝ) (w : sphere (0 : E3) 1)
    (jj : Fin 3) (c : ℝ) (g : Fin 24 → ℝ)
    (hg : ∀ j : Fin 24,
      angularDeriv (fun z => sliceCoefficient v z (slot070 j)) w r jj = c * g j) :
    derivPart (angularOutput v r w) jj = c • lift073 g := by
  rw [← lift073_smul]
  refine ((lift073_eq_iff _ (derivPart (angularOutput v r w) jj)).mpr ?_).symm
  intro j
  exact (hg j).symm

/-! ## 2. The tangential term at the rotated point, from the two trace derivatives -/

theorem tangential_w077 (v : SliceCorrection) (r : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (φ : ℝ)
    (hf : ∀ j : Fin 24, ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z => sliceCoefficient v z (slot070 j)))
    (A B : Fin 24 → ℝ)
    (hA : ∀ j : Fin 24, deriv (H076 (fun z => sliceCoefficient v z (slot070 j)) r φ) h = A j)
    (hB : ∀ j : Fin 24, deriv (P076 (fun z => sliceCoefficient v z (slot070 j)) r h) φ = B j) :
    tangentialTerm (angularOutput v r (w076 hh0 hh1 φ))
      = formAct (K 0) ((-h * s075 h * Real.cos φ) • lift073 A
            + ((s075 h)⁻¹ * (-Real.sin φ)) • lift073 B)
        + formAct (K 1) ((-h * s075 h * Real.sin φ) • lift073 A
            + ((s075 h)⁻¹ * Real.cos φ) • lift073 B)
        + formAct (K 2) ((s075 h ^ 2) • lift073 A) := by
  have hd0 := derivPart_lift077 v r (w076 hh0 hh1 φ) 0
    (-h * s075 h * Real.cos φ) ((s075 h)⁻¹ * (-Real.sin φ)) A B (fun j => by
      rw [(KWLaneC076.rotated_angularDeriv076 (hf j) hh0 hh1 r φ).1, hA j, hB j]; ring)
  have hd1 := derivPart_lift077 v r (w076 hh0 hh1 φ) 1
    (-h * s075 h * Real.sin φ) ((s075 h)⁻¹ * Real.cos φ) A B (fun j => by
      rw [(KWLaneC076.rotated_angularDeriv076 (hf j) hh0 hh1 r φ).2.1, hA j, hB j]; ring)
  have hd2 := derivPart_lift077_one v r (w076 hh0 hh1 φ) 2 (s075 h ^ 2) A (fun j => by
      rw [(KWLaneC076.rotated_angularDeriv076 (hf j) hh0 hh1 r φ).2.2, hA j])
  simp only [tangentialTerm, Fin.sum_univ_three, hd0, hd1, hd2]

/-! ## 3. The two pure module identities -/

theorem frame_assemble077 (h φ : ℝ) (a b : ValueVec) :
    formAct (K 0) ((-h * s075 h * Real.cos φ) • UH076 φ a
          + ((s075 h)⁻¹ * (-Real.sin φ)) • UH076 φ b)
      + formAct (K 1) ((-h * s075 h * Real.sin φ) • UH076 φ a
          + ((s075 h)⁻¹ * Real.cos φ) • UH076 φ b)
      + formAct (K 2) ((s075 h ^ 2) • UH076 φ a)
    = UH076 φ (formAct (K 0) ((-h * s075 h) • a) + formAct (K 1) ((s075 h)⁻¹ • b)
        + formAct (K 2) ((s075 h ^ 2) • a)) := by
  simp only [KWAngularOperator.formAct_add, KWAngularOperator.formAct_smul,
    KWLaneB076.UH076_add076, KWLaneB076.UH076_smul076,
    ← KWLaneB076.K_frame_zero, ← KWLaneB076.K_frame_one, ← KWLaneB076.K_frame_two,
    smul_add, smul_smul]
  abel

theorem pair_assemble077 (h c q : ℝ) (xR xI yR yI : ValueVec) :
    formAct (K 0) ((-h * s075 h) • (c • xR + q • xI))
        + formAct (K 1) ((s075 h)⁻¹ • (c • yR + q • yI))
        + formAct (K 2) ((s075 h ^ 2) • (c • xR + q • xI))
      = c • (formAct (K 0) ((-h * s075 h) • xR) + formAct (K 1) ((s075 h)⁻¹ • yR)
            + formAct (K 2) ((s075 h ^ 2) • xR))
        + q • (formAct (K 0) ((-h * s075 h) • xI) + formAct (K 1) ((s075 h)⁻¹ • yI)
            + formAct (K 2) ((s075 h ^ 2) • xI)) := by
  simp only [smul_add, KWAngularOperator.formAct_add, KWAngularOperator.formAct_smul,
    smul_smul, mul_comm]
  abel

/-! ## 4. The phase transport of the azimuthal data -/

theorem liftB_R077 (φ : ℝ) (u v : Fin 24 → ℝ) :
    UH076 φ (Real.cos φ • lift073 (fun j => J065 u j - v j)
        + (-Real.sin φ) • lift073 (fun j => J065 v j + u j))
      = lift073 (fun j => J065 (uPhi076 φ u v) j - vPhi076 φ u v j) := by
  rw [KWActualRot076.UH076_pair_uPhi076]
  refine lift073_ext ?_
  intro j
  fin_cases j <;> simp [uPhi076, vPhi076, U065, J065] <;> ring

theorem liftB_I077 (φ : ℝ) (u v : Fin 24 → ℝ) :
    UH076 φ (Real.sin φ • lift073 (fun j => J065 u j - v j)
        + Real.cos φ • lift073 (fun j => J065 v j + u j))
      = lift073 (fun j => J065 (vPhi076 φ u v) j + uPhi076 φ u v j) := by
  rw [KWActualRot076.UH076_pair_vPhi076]
  refine lift073_ext ?_
  intro j
  fin_cases j <;> simp [uPhi076, vPhi076, U065, J065] <;> ring

/-! ## 5. The two tangential terms at the accepted meridian point -/

theorem T_omega077_R (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (r : ℝ) (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    tangentialTerm (angularOutput vR r (omega075 hh0 hh1))
      = formAct (K 0) ((-h * s075 h) • lift073 (ud067 (traceProfile070 vR vI r) h))
        + formAct (K 1) ((s075 h)⁻¹ • lift073 (fun j => J065 (u067 (traceProfile070 vR vI r) h) j
            - v067 (traceProfile070 vR vI r) h j))
        + formAct (K 2) ((s075 h ^ 2) • lift073 (ud067 (traceProfile070 vR vI r) h)) := by
  have hT := tangential_w077 vR r hh0 hh1 0
    (fun j => KWActualMeridian075.smooth_coeff075 vR hR j)
    (ud067 (traceProfile070 vR vI r) h)
    (fun j => J065 (u067 (traceProfile070 vR vI r) h) j - v067 (traceProfile070 vR vI r) h j)
    (fun j => by
      simpa using (KWHeight076.rotated_height_deriv076_R vR vI hR hI r hm hh0 hh1 0 j).deriv)
    (fun j => by
      simpa using (KWModeDeriv076.rotated_azimuth_deriv076_R vR vI r hm hh0 hh1 0 j).deriv)
  simpa [w076_at_zero hh0 hh1] using hT

theorem T_omega077_I (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (r : ℝ) (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    tangentialTerm (angularOutput vI r (omega075 hh0 hh1))
      = formAct (K 0) ((-h * s075 h) • lift073 (vd067 (traceProfile070 vR vI r) h))
        + formAct (K 1) ((s075 h)⁻¹ • lift073 (fun j => J065 (v067 (traceProfile070 vR vI r) h) j
            + u067 (traceProfile070 vR vI r) h j))
        + formAct (K 2) ((s075 h ^ 2) • lift073 (vd067 (traceProfile070 vR vI r) h)) := by
  have hT := tangential_w077 vI r hh0 hh1 0
    (fun j => KWActualMeridian075.smooth_coeff075 vI hI j)
    (vd067 (traceProfile070 vR vI r) h)
    (fun j => J065 (v067 (traceProfile070 vR vI r) h) j + u067 (traceProfile070 vR vI r) h j)
    (fun j => by
      simpa using (KWHeight076.rotated_height_deriv076_I vR vI hR hI r hm hh0 hh1 0 j).deriv)
    (fun j => by
      simpa using (KWModeDeriv076.rotated_azimuth_deriv076_I vR vI r hm hh0 hh1 0 j).deriv)
  simpa [w076_at_zero hh0 hh1] using hT

/-! ## 6. The two actual-field tangential rotation laws -/

theorem T_cov077_R (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (r : ℝ) (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    tangentialTerm (angularOutput vR r (w076 hh0 hh1 φ))
      = UH076 φ (Real.cos φ • tangentialTerm (angularOutput vR r (omega075 hh0 hh1))
          + (-Real.sin φ) • tangentialTerm (angularOutput vI r (omega075 hh0 hh1))) := by
  have hT := tangential_w077 vR r hh0 hh1 φ
    (fun j => KWActualMeridian075.smooth_coeff075 vR hR j)
    (uPhi076 φ (ud067 (traceProfile070 vR vI r) h) (vd067 (traceProfile070 vR vI r) h))
    (fun j => J065 (uPhi076 φ (u067 (traceProfile070 vR vI r) h)
          (v067 (traceProfile070 vR vI r) h)) j
        - vPhi076 φ (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) j)
    (fun j => (KWHeight076.rotated_height_deriv076_R vR vI hR hI r hm hh0 hh1 φ j).deriv)
    (fun j => (KWModeDeriv076.rotated_azimuth_deriv076_R vR vI r hm hh0 hh1 φ j).deriv)
  rw [hT, ← KWActualRot076.UH076_pair_uPhi076, ← liftB_R077, frame_assemble077,
    T_omega077_R vR vI hR hI r hm hh0 hh1, T_omega077_I vR vI hR hI r hm hh0 hh1,
    pair_assemble077]

theorem T_cov077_I (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (r : ℝ) (hm : ModeOneTrace070 vR vI r) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    tangentialTerm (angularOutput vI r (w076 hh0 hh1 φ))
      = UH076 φ (Real.sin φ • tangentialTerm (angularOutput vR r (omega075 hh0 hh1))
          + Real.cos φ • tangentialTerm (angularOutput vI r (omega075 hh0 hh1))) := by
  have hT := tangential_w077 vI r hh0 hh1 φ
    (fun j => KWActualMeridian075.smooth_coeff075 vI hI j)
    (vPhi076 φ (ud067 (traceProfile070 vR vI r) h) (vd067 (traceProfile070 vR vI r) h))
    (fun j => J065 (vPhi076 φ (u067 (traceProfile070 vR vI r) h)
          (v067 (traceProfile070 vR vI r) h)) j
        + uPhi076 φ (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h) j)
    (fun j => (KWHeight076.rotated_height_deriv076_I vR vI hR hI r hm hh0 hh1 φ j).deriv)
    (fun j => (KWModeDeriv076.rotated_azimuth_deriv076_I vR vI r hm hh0 hh1 φ j).deriv)
  rw [hT, ← KWActualRot076.UH076_pair_vPhi076, ← liftB_I077, frame_assemble077,
    T_omega077_R vR vI hR hI r hm hh0 hh1, T_omega077_I vR vI hR hI r hm hh0 hh1,
    pair_assemble077]

end KWLaneC077
