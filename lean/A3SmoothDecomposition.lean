import A2ResidualDecomposition
import A3SmoothCoreTools

/-! Actual eight-row nonlinear decomposition on the open half-space. Compact
support and energy assumptions play no role in these pointwise identities. -/
noncomputable section
namespace KWA3SmoothDecomposition
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra
open KWStaticKWReconstruction KWOperatorConjugation KWTargetSource
open KWAlignedAugmentedSource KWWeightedAugmentedSource KWA1Operator
open KWA1PullbackJets KWQuadraticEnergy KWA2QuadraticAlgebra
open KWRegularityImports KWMinimumTarget KWA2CoreSobolev
open KWA2AlignedQuadratic KWA1LocalRows KWA1JetCoefficients
open KWA3SmoothCoreTools KWA1ActualCoefficients KWA1IntegralBound
open scoped ContDiff
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace

theorem pullback_differentiableAt (H : Point → Point)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (A : KWTargetPerturbation.Field)
    (p : Point) (hA : DifferentiableAt ℝ A (H p)) :
    DifferentiableAt ℝ (oneFormPullback H A) p := by
  apply differentiableAt_pi.mpr; intro i
  apply differentiableAt_pi.mpr; intro k
  change DifferentiableAt ℝ (fun p => ∑ j : Fin 4, jacobian H p j i * A (H p) j k) p
  apply DifferentiableAt.sum; intro j _
  exact ((differentiableAt_pi.mp (differentiableAt_pi.mp
    ((jacobian_smooth H hH).differentiable (by simp) p) j)) i).mul
      (((differentiableAt_pi.mp (differentiableAt_pi.mp hA j)) k).comp p
        (hH.differentiable (by simp) p))

theorem smooth_differentiableAt (u : Correction) (hu : SmoothCorrection u)
    (p : Point) (hp : p ∈ halfSpace) :
    DifferentiableAt ℝ (correctionValue u) p :=
  ((hu p hp).contDiffAt (halfSpace_open.mem_nhds hp)).differentiableAt (by simp)

theorem inverse_correction_differentiableAt (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (u : Correction) (hu : SmoothCorrection u)
    (p : Point) (hp : p ∈ halfSpace) :
    DifferentiableAt ℝ (correctionValue (inverseCorrection d s u)) (alignment d s p) := by
  have hH : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.invFun (alignment d s)) :=
    hg.2.2.2.2.2.1
  have hinv : Function.invFun (alignment d s) (alignment d s p) = p :=
    Function.leftInverse_invFun hg.2.1.injective p
  have hu' := smooth_differentiableAt u hu p hp
  have ha : DifferentiableAt ℝ u.1 (Function.invFun (alignment d s) (alignment d s p)) :=
    by simpa only [hinv] using hu'.fst
  have hb : DifferentiableAt ℝ u.2 (Function.invFun (alignment d s) (alignment d s p)) :=
    by simpa only [hinv] using hu'.snd
  exact (pullback_differentiableAt _ hH u.1 _ ha).prodMk
    (pullback_differentiableAt _ hH u.2 _ hb)

private theorem inverse_zero (d : Data) (s : Amplitude) : inverseCorrection d s 0 = 0 := by
  apply Prod.ext <;> ext p i k <;>
    simp [inverseCorrection,correctionPullback,oneFormPullback]

/-- Smoothness is required only on H. All six curvature rows, divergence,
and affine gauge row remain in the output. -/
theorem aligned_decomposition (d : Data) (nu : ℝ) (s : Amplitude)
    (hg : ValidGeometry d s) (u : Correction) (hu : SmoothCorrection u)
    (p : Point) (hp : p ∈ halfSpace)
    (hB : DifferentiableAt ℝ (correctionValue (approximation d s)) (alignment d s p)) :
    residual d nu s u p = residual d nu s 0 p +
      weightedOutput nu (alignedLinear d s u) p +
      weightedOutput nu (alignedQuadratic d s u) p := by
  have hv := inverse_correction_differentiableAt d s hg u hu p hp
  have he := KWA2ResidualDecomposition.physical_decomposition
    (approximation d s) (inverseCorrection d s u) (alignment d s p)
      hB.fst hB.snd hv.fst hv.snd
  change (KWTargetEnergy.weight nu (p 3))⁻¹ •
      outputMap (jacobian (alignment d s) p)
        (augmentedSource (approximation d s) (inverseCorrection d s u) (alignment d s p)) =
    (KWTargetEnergy.weight nu (p 3))⁻¹ •
      outputMap (jacobian (alignment d s) p)
        (augmentedSource (approximation d s) (inverseCorrection d s 0) (alignment d s p)) +
    (KWTargetEnergy.weight nu (p 3))⁻¹ •
      outputMap (jacobian (alignment d s) p)
        (physicalLinear (approximation d s) (inverseCorrection d s u) (alignment d s p)) +
    (KWTargetEnergy.weight nu (p 3))⁻¹ •
      outputMap (jacobian (alignment d s) p)
        (quadraticOutput (inverseCorrection d s u) (alignment d s p))
  rw [he,inverse_zero,map_add,map_add,smul_add,smul_add]

/-- Geometry and background differentiability follow uniformly from the
same ValidData and ScalarSmooth inputs as the earlier core statement. -/
theorem small_smooth_decomposition (d : Data) (hd : ValidData d) (hs : ScalarSmooth d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho → ∀ nu : ℝ,
      ∀ u : Correction, SmoothCorrection u → ∀ p : Point, p ∈ halfSpace →
        residual d nu s u p = residual d nu s 0 p +
          weightedOutput nu (alignedLinear d s u) p +
          weightedOutput nu (alignedQuadratic d s u) p := by
  obtain ⟨ra,hra,ha⟩ := KWTargetJointApproximation.small_joint_approximation d hd hs
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨min ra rg,lt_min hra hrg,?_⟩
  intro s hsmall nu u hu p hp
  have hsa : amplitudeSize s < ra := hsmall.trans_le (min_le_left _ _)
  have hsg : amplitudeSize s < rg := hsmall.trans_le (min_le_right _ _)
  have hfp : alignment d s p ∈ halfSpace := by
    simpa only [halfSpace,Set.mem_setOf_eq,alignment_height] using hp
  have hh := ha s hsa (alignment d s p) hfp
  have hb : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (correctionValue (approximation d s)) (alignment d s p) :=
    hh.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  exact aligned_decomposition d nu s (hg s hsg).1 u hu p hp
    (hb.differentiableAt (by simp))

theorem aligned_linear_sub (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (u v : Correction) (hu : SmoothCorrection u) (hv : SmoothCorrection v)
    (p : Point) (hp : p ∈ halfSpace) :
    alignedLinear d s (u-v) p = alignedLinear d s u p - alignedLinear d s v p := by
  have hdu := smooth_differentiableAt u hu p hp
  have hdv := smooth_differentiableAt v hv p hp
  have hdw := smooth_differentiableAt (u-v) (smooth_sub u v hu hv) p hp
  rw [actual_aligned_coefficients d s hg (u-v) p hp hdw.fst hdw.snd,
    actual_aligned_coefficients d s hg u p hp hdu.fst hdu.snd,
    actual_aligned_coefficients d s hg v p hp hdv.fst hdv.snd,
    energyJet_sub_on u v hu hv p hp, map_sub]

theorem static_linear_sub (d : Data) (u v : Correction)
    (hu : SmoothCorrection u) (hv : SmoothCorrection v)
    (p : Point) (hp : p ∈ halfSpace) :
    staticLinear d (u-v) p = staticLinear d u p - staticLinear d v p := by
  rw [actual_static_coefficients d (u-v) p hp,
    actual_static_coefficients d u p hp, actual_static_coefficients d v p hp,
    energyJet_sub_on u v hu hv p hp, map_sub]

/-- Equal complete nonlinear outputs cancel their common approximation
source; no residual bound, solution space, or inverse is a premise. -/
theorem equal_residual_static_difference (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (u v : Correction)
    (hu : SmoothCorrection u) (hv : SmoothCorrection v)
    (p : Point) (hp : p ∈ halfSpace)
    (hB : DifferentiableAt ℝ (correctionValue (approximation d s)) (alignment d s p))
    (heq : residual d 0 s u p = residual d 0 s v p) :
    staticLinear d (u-v) p = -operatorDifference d s (u-v) p -
      (alignedQuadratic d s u p - alignedQuadratic d s v p) := by
  rw [aligned_decomposition d 0 s hg u hu p hp hB,
    aligned_decomposition d 0 s hg v hv p hp hB] at heq
  simp only [weightedOutput,KWTargetEnergy.weight,Real.rpow_zero,inv_one,one_smul] at heq
  have hlin := aligned_linear_sub d s hg u v hu hv p hp
  change staticLinear d (u-v) p = -(alignedLinear d s (u-v) p - staticLinear d (u-v) p) - _
  rw [hlin]
  apply sub_eq_zero.mp
  linear_combination heq

/-- The radius is fixed before the amplitudes and the two fields. Equal
outputs may be nonzero; the forcing cancels without any integrability claim. -/
theorem small_equal_residual_static_difference (d : Data)
    (hd : ValidData d) (hs : ScalarSmooth d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ u v : Correction, SmoothCorrection u → SmoothCorrection v →
      ∀ p : Point, p ∈ halfSpace → residual d 0 s u p = residual d 0 s v p →
        staticLinear d (u-v) p = -operatorDifference d s (u-v) p -
          (alignedQuadratic d s u p - alignedQuadratic d s v p) := by
  obtain ⟨ra,hra,ha⟩ := small_smooth_decomposition d hd hs
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨min ra rg,lt_min hra hrg,?_⟩
  intro s hsmall u v hu hv p hp heq
  have hsa : amplitudeSize s < ra := hsmall.trans_le (min_le_left _ _)
  have hsg : amplitudeSize s < rg := hsmall.trans_le (min_le_right _ _)
  rw [ha s hsa 0 u hu p hp,ha s hsa 0 v hv p hp] at heq
  simp only [weightedOutput,KWTargetEnergy.weight,Real.rpow_zero,inv_one,one_smul] at heq
  have hlin := aligned_linear_sub d s (hg s hsg).1 u v hu hv p hp
  change staticLinear d (u-v) p =
    -(alignedLinear d s (u-v) p - staticLinear d (u-v) p) - _
  rw [hlin]
  apply sub_eq_zero.mp
  linear_combination heq

end KWA3SmoothDecomposition
