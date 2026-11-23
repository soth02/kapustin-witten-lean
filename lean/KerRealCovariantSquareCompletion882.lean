import CovariantDerivatives882
import ActualSquareRows882
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWRegularityImports KWE3HExt146 KWTargetApproximation KWStaticKWAlgebra
open KerRealFirstOrderDictionary870
open scoped ContDiff
namespace KerRealCovariantSquareCompletion882

theorem typeI_component (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) (t : Fin 2) (i : Fin 4) (k : Fin 3)
    (hi : (t = 0 ∧ i = 0) ∨ (t = 1 ∧ i = 3)) :
    literalH d (literalH d f) z (t,(i,k)) =
      -(∑ j : Fin 3, covD d j (covD d j f) z) (t,(i,k)) -
        (∑ l : Fin 3, phiAct d l (phiAct d l f) z) (t,(i,k)) := by
  have H0 := congrFun (actual_square_rows d hs f hf z hz 0 (Or.inl rfl)) k
  have H7 := congrFun (actual_square_rows d hs f hf z hz 7 (Or.inr rfl)) k
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, PiLp.add_apply]
  simp_rw [covD_second_component d hs f hf _ z hz]
  rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa [Fin.sum_univ_succ, rowD, rowsOf, phiAct,
      literalH, outputAsField, KerRealFirstOrderDictionary870.literalH,
      KerRealFirstOrderDictionary870.outputAsField] using H0
  · simpa [Fin.sum_univ_succ, rowD, rowsOf, phiAct,
      literalH, outputAsField, KerRealFirstOrderDictionary870.literalH,
      KerRealFirstOrderDictionary870.outputAsField] using H7

theorem typeI_covariant_square
    (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    projValue 0 (literalH d (literalH d f) z) =
      -(∑ j : Fin 3, covD d j (covD d j (proj 0 f)) z) -
        ∑ i : Fin 3, phiAct d i (phiAct d i (proj 0 f)) z := by
  simp_rw [covD_project, phiAct_project]
  apply PiLp.ext
  rintro ⟨t,i,k⟩
  have H0 := typeI_component d hs f hf z hz 0 0 k (Or.inl ⟨rfl,rfl⟩)
  have H7 := typeI_component d hs f hf z hz 1 3 k (Or.inr ⟨rfl,rfl⟩)
  fin_cases t <;> fin_cases i <;>
    simp [Fin.sum_univ_succ, proj, KerRealTypeIPreparation858.proj0_apply,
      PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply] at H0 H7 ⊢
  · exact H0
  · exact H7

end KerRealCovariantSquareCompletion882
