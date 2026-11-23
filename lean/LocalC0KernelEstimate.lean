import LocalC0Representation
import LocalC0LocalizedSource
import LocalC0SourceNorms
import LocalC0Constants
import KernelLocalBounded
import KernelLocalAnnulus

/-! The actual local nonlinear estimate. All three integral suppliers are
proved kernel pairings; neither the desired estimate nor an inverse is an input. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace KWLocalC0KernelEstimate
open KWTargetPerturbation KWAlignedAugmentedSource KWA1Operator KWA2QuadraticAlgebra
open KWA3EuclideanCoordinates KWA3HeightForcingLp KWA3StaticCommutator KWA3HolderRows
open KWLocalC0Cutoff KWLocalC0LocalizedSource KWLocalC0SourceNorms
open KWLocalC0Representation KWLocalC0Constants KWActualC0Consumer KWKernelLocal KWDiracKernel
open KWHolderCutoffGeometry MeasureTheory Set
open scoped ContDiff

theorem body_measurable (B M K : ℝ) (x : Point) (r : ℝ) :
    AEStronglyMeasurable (bodyMajorant B M K x r) volume :=
  (measurable_const.indicator (euclidean_ball_open x r).measurableSet).aestronglyMeasurable

theorem body_bound (B M K : ℝ) (hB : 0≤B) (hM : 0≤M) (hK : 0≤K)
    (x : Point) (r : ℝ) (y : Point) :
    |bodyMajorant B M K x r y|≤B*(2*M*K+4*‖bilinear‖*K^2) := by
  have hn : 0≤B*(2*M*K+4*‖bilinear‖*K^2) := by positivity
  by_cases hy : y∈euclideanBall x r
  · simp only [bodyMajorant,indicator_of_mem hy,abs_of_nonneg hn,le_refl]
  · simpa only [bodyMajorant,indicator_of_not_mem hy,abs_zero] using hn

theorem actual_normalized_local_kernel_c0 : NormalizedLocalKernelC0 := by
  obtain ⟨chi,B,J,hB,hJ,hchi,hs,ho,hb,hj⟩ := exists_fixed_cutoff_bounds
  refine ⟨chosenConstant B J,chosenConstant_nonneg B J hB hJ,?_⟩
  intro U hU G M hM hU4 hG6 hD x _hx hd r hr hrd hval
  let K := fieldNorm U x
  let a := (eLpNorm (euclideanState ∘ correctionValue U) 4 normalizedMeasure).toReal
  let F := (eLpNorm G 6 normalizedMeasure).toReal
  have hK : 0≤K := norm_nonneg _
  have ha : 0≤a := ENNReal.toReal_nonneg
  have hF : 0≤F := ENNReal.toReal_nonneg
  have hball := local_ball_subset_normalized x hd r hrd
  have hglobal := localized_global chi hchi hs x r hr hball U hU
  let W := scalarMultiply (scaledCutoff chi x r) U
  let b0 := bodyMajorant B M K x r
  let b6 := forcingMajorant chi x r G
  let b4 := cutoffMajorant chi x r U
  let A0 := 16384*r*(B*(2*M*K+4*‖bilinear‖*K^2))
  let A6 := localL65Constant*r^(1/3:ℝ)*(B*F)
  let A4 := 2048*((‖boundedCommutator‖*J/r)*a)
  have hL : 0≤localL65Constant := by unfold localL65Constant; positivity
  have hA0 : 0≤A0 := by dsimp [A0]; positivity
  have hA6 : 0≤A6 := by dsimp [A6]; positivity
  have hA4 : 0≤A4 := by dsimp [A4]; positivity
  have hn6 : MemLp b6 6 volume ∧ (eLpNorm b6 6 volume).toReal≤B*F :=
    forcing_profile_bound chi hchi B hB hb x r G hG6
  have hn4 : MemLp b4 4 volume ∧ (eLpNorm b4 4 volume).toReal≤(‖boundedCommutator‖*J/r)*a :=
    commutator_profile_bound chi hchi J hJ hj x r hr U hU4
  have hi0 (i j : Fin 8) := actual_bounded_pairing r 0 hr.le i j x b0
    (body_measurable B M K x r) (B*(2*M*K+4*‖bilinear‖*K^2)) (by positivity)
    (body_bound B M K hB hM hK x r) (body_window B M K x r)
  have hi6 (i j : Fin 8) :
      Integrable (fun y=>|kernel 0 (x-y) i j| * |b6 y|) ∧
        (∫y,|kernel 0 (x-y) i j| * |b6 y|)≤A6 := by
    obtain ⟨hi,he⟩ := actual_local_pairing r 0 hr.le i j x b6 hn6.1
      (forcing_window chi hs x r hr G)
    exact ⟨hi,he.trans (mul_le_mul_of_nonneg_left hn6.2
      (mul_nonneg hL (Real.rpow_nonneg hr.le _)))⟩
  have hi4 (i j : Fin 8) :
      Integrable (fun y=>|kernel 0 (x-y) i j| * |b4 y|) ∧
        (∫y,|kernel 0 (x-y) i j| * |b4 y|)≤A4 := by
    obtain ⟨hi,he⟩ := actual_annular_pairing r 0 hr i j x b4 hn4.1
      (cutoff_window chi hchi hs ho x r hr U)
    exact ⟨hi,he.trans (mul_le_mul_of_nonneg_left hn4.2 (by norm_num))⟩
  have hmajor : ∀y,‖physicalLinear 0 W y‖≤|b0 y|+|b6 y|+|b4 y| :=
    localized_source_bound chi hchi hs B M K hB hM hK hb x r hr hball U hU G hD hval
  have hbound := compact_three_majorants W hglobal.1 hglobal.2 x b0 b6 b4
    A0 A6 A4 hA0 hA6 hA4 hmajor hi0 hi6 hi4
  have heu := (euclideanState_norm_bound (correctionValue W x)).trans
    (mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _))
  have hcenter : correctionValue W x=correctionValue U x := localized_center chi ho x r hr U
  rw [hcenter] at heu
  calc
    fieldNorm U x ≤ Real.sqrt 24*(8*(A0+A6+A4)/kernelMass) := heu
    _ = (Real.sqrt 24*8/kernelMass)*
        (16384*r*(B*(2*M*K+4*‖bilinear‖*K^2))+
          localL65Constant*r^(1/3:ℝ)*(B*F)+2048*((‖boundedCommutator‖*J/r)*a)) := by
      dsimp [A0,A6,A4]
      ring
    _ ≤ _ := collapse B J hB hJ r M K a F hr hM hK ha hF

end KWLocalC0KernelEstimate
