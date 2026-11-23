import ActualC0RescaleIntegrals
import PointPickingConsumer

/-! A precisely named, provisional local-kernel supplier and its consumer.
The consumer proves the unchanged ClassicalLocalC0 proposition. The supplier
must still be constructed from the actual kernel before C0 is discharged. -/
set_option autoImplicit false
noncomputable section
namespace KWActualC0Consumer
open KWTargetPerturbation KWTargetEnergy KWAlignedAugmentedSource
open KWA1Operator KWA1LocalRows KWA2QuadraticAlgebra KWA3ConstantPrincipalRows
open KWA3EuclideanCoordinates KWA3HeightForcingLp KWA3RescaledHolderJets
open KWA3QuantitativeLocalC0 KWActualC0Rescale KWPointPicking
open KWHolderCutoffGeometry MeasureTheory Set
open scoped ContDiff ENNReal

def fieldNorm (u : Correction) (q : Point) : ℝ :=
  ‖euclideanState (correctionValue u q)‖

theorem local_ball_subset_normalized (p : Point) (hd : 0 < clearance p)
    (r : ℝ) (hr : r ≤ clearance p/2) :
    euclideanBall p r ⊆ normalizedBall := by
  intro q hq
  have ht := euclidean_norm_triangle p q
  have hq' : euclideanNorm (q-p) < r := hq
  have hid : euclideanNorm p+clearance p=(3/16 : ℝ) := by
    unfold clearance
    ring
  have hnorm : euclideanNorm q < (1/4 : ℝ) := by linarith
  simpa only [normalizedBall,euclideanBall,mem_setOf_eq,sub_zero,euclideanNorm]
    using hnorm

/-- The local estimate needed by point picking, on actual complete fields.
Its only differential assumption is an explicitly displayed first-order norm
bound; forcing is measured in L6. The coefficient M varies after the constant C. -/
def NormalizedLocalKernelC0 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Correction,
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (correctionValue u) normalizedBall →
    ∀ G : Point → Value, ∀ M : ℝ, 0 ≤ M →
    MemLp (euclideanState ∘ correctionValue u) 4 normalizedMeasure →
    MemLp G 6 normalizedMeasure →
    (∀ q ∈ normalizedBall, ‖physicalLinear 0 u q‖ ≤
      M*fieldNorm u q + ‖bilinear‖*(fieldNorm u q)^2 + ‖G q‖) →
    ∀ p ∈ middleClosedBall, 0 < clearance p →
    ∀ r : ℝ, 0 < r → r ≤ clearance p/2 →
    (∀ q ∈ euclideanBall p r, fieldNorm u q ≤ 2*fieldNorm u p) →
    fieldNorm u p ≤
      C*(eLpNorm (euclideanState ∘ correctionValue u) 4 normalizedMeasure).toReal/r +
      C*r*(M*fieldNorm u p+(fieldNorm u p)^2) +
      C*r^(1/3 : ℝ)*(eLpNorm G 6 normalizedMeasure).toReal

/-- Exact old C0 interface, derived from the named local-kernel supplier.
The source retains its original L3 and L6 assumptions, original physical
balls, coefficient quantifiers, and the complete Euclidean field norm. -/
theorem classical_local_c0_of_local_kernel
    (hkernel : NormalizedLocalKernelC0) : ClassicalLocalC0 := by
  obtain ⟨K,hK,hlocal⟩ := hkernel
  obtain ⟨eta,D,heta,hD,hpoint⟩ := local_kernel_to_center_bound K hK
  intro M hM
  refine ⟨eta,heta,D*(1+M),mul_nonneg hD (by positivity),?_⟩
  intro B v hB hv p hp he hc h4 h3 h6 hsmall
  let u := rescaleCorrection p v
  let G := rescaledForcing p (physicalForcing B)
  have hu := rescale_smooth p hp v hv
  have hu4 := normalized_memLp p hp v hv h4
  have hdu : ∀ q ∈ normalizedBall, ‖physicalLinear 0 u q‖ ≤
      M*fieldNorm u q+‖bilinear‖*(fieldNorm u q)^2+‖G q‖ :=
    normalized_principal_bound B v hB hv p hp he M hM hc
  have hfn : ContinuousOn (fieldNorm u) normalizedBall :=
    (euclideanState.continuous.comp_continuousOn hu.continuousOn).norm
  have hs : (eLpNorm (euclideanState ∘ correctionValue u) 4 normalizedMeasure).toReal ≤ eta := by
    rw [normalized_L4 p hp v]
    exact hsmall
  have hcenter := hpoint M hM (fieldNorm u) hfn (fun _ _ => norm_nonneg _)
    (eLpNorm (euclideanState ∘ correctionValue u) 4 normalizedMeasure).toReal
    (eLpNorm G 6 normalizedMeasure).toReal
    ENNReal.toReal_nonneg hs ENNReal.toReal_nonneg
    (hlocal u hu G M hM hu4 h6 hdu)
  change ‖euclideanState (correctionValue (rescaleCorrection p v) 0)‖ ≤ _ at hcenter
  rw [normalized_center p hp v,normalized_L4 p hp v] at hcenter
  have hsize : (localL4 v p).toReal+(eLpNorm G 6 normalizedMeasure).toReal ≤
      localSize B v p+(localSize B v p)^2 := by
    have h3n : 0 ≤ (forcingLp B p 3).toReal := ENNReal.toReal_nonneg
    have hsq := sq_nonneg (localSize B v p)
    change (localL4 v p).toReal+(forcingLp B p 6).toReal ≤ _
    unfold localSize
    dsimp only [localSize] at hsq
    linarith
  exact hcenter.trans (mul_le_mul_of_nonneg_left hsize
    (mul_nonneg hD (by positivity)))

end KWActualC0Consumer
