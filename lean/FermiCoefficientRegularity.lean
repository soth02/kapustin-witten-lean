import FermiConnectionJets
import FermiCoreFields

/-! Joint Frechet regularity of the literal Fermi-core coefficients.
The gradient is the canonical coordinate derivative, identified locally with
the Frechet derivative of the supplied smooth scalar. No scalar PDE, elliptic
estimate, derivative array, or physical source transformation is assumed. -/
noncomputable section
namespace KWTargetFermiCoefficientRegularity
open KWTargetPerturbation (halfSpace)
open KWTargetApproximation KWMinimumTarget
open KWStaticKWAlgebra KWStaticKWDerivatives KWStaticKWReconstruction
open KWScalarCoordinateBridge KWJointC2Reconstruction
open KWTargetFermiConnectionJets KWTargetFermiCoreFields
open Set Filter
open scoped Topology ContDiff

private theorem spatial_smooth :
    ContDiff ℝ (∞ : WithTop ℕ∞) (spatialPoint : Point → KWCoordinateLaplacian.Point) :=
  (contDiff_apply ℝ ℝ 1).prodMk
    ((contDiff_apply ℝ ℝ 2).prodMk (contDiff_apply ℝ ℝ 3))

private theorem scalar_smooth_at (d : Data) (hs : ScalarSmooth d)
    (p : Point) (hp : p ∈ halfSpace) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) d.scalar (spatialPoint p) := by
  have ho : IsOpen scalarHalfSpace := isOpen_lt continuous_const continuous_snd.snd
  exact hs.contDiffAt (ho.mem_nhds hp)

/-- The canonical spatial gradient has genuine joint C1 regularity in all
four coordinates. Its defining total derivative is replaced only locally,
where the supplied scalar is actually differentiable. -/
theorem gradient_c1_at (d : Data) (hs : ScalarSmooth d)
    (p : Point) (hp : p ∈ halfSpace) (i : Fin 3) :
    ContDiffAt ℝ 1 (gradient (U d) i) p := by
  have hdu : ContDiffAt ℝ 1 (fderiv ℝ d.scalar) (spatialPoint p) :=
    (scalar_smooth_at d hs p hp).fderiv_right
      (by norm_num; exact WithTop.coe_le_coe.mpr le_top)
  have hcomp : ContDiffAt ℝ 1
      (fun q : Point => fderiv ℝ d.scalar (spatialPoint q) (direction i)) p :=
    (hdu.comp p (spatial_smooth.of_le (by norm_num)).contDiffAt).clm_apply contDiffAt_const
  apply hcomp.congr_of_eventuallyEq
  have ho : IsOpen (halfSpace : Set Point) := isOpen_lt continuous_const (continuous_apply 3)
  filter_upwards [ho.mem_nhds hp] with q hq
  exact gradient_eq_fderiv d.scalar q i
    ((scalar_smooth_at d hs q hq).differentiableAt (by norm_num))

private theorem polynomial_smooth (d : Data) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (Pr d) ∧
    ContDiff ℝ (∞ : WithTop ℕ∞) (Pi d) := by
  constructor
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Point => Pr d q)
    simp [Pr,roots,KWScalarCoordinateBridge.polyRe,
      KWComplexRootPotential.polynomial,KWComplexRootPotential.factor]
    exact (((contDiff_apply ℝ ℝ 1).sub contDiff_const).mul
      ((contDiff_apply ℝ ℝ 1).add contDiff_const)).sub
      ((contDiff_apply ℝ ℝ 2).mul (contDiff_apply ℝ ℝ 2))
  · change ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Point => Pi d q)
    simp [Pi,roots,KWScalarCoordinateBridge.polyIm,
      KWComplexRootPotential.polynomial,KWComplexRootPotential.factor]
    exact (((contDiff_apply ℝ ℝ 1).sub contDiff_const).mul (contDiff_apply ℝ ℝ 2)).add
      ((contDiff_apply ℝ ℝ 2).mul ((contDiff_apply ℝ ℝ 1).add contDiff_const))

/-- C1 regularity of the actual frame connection before the inverse-map
chain rule. Positivity of height keeps the regularizer denominator nonzero;
the independent curvature denominator is explicitly excluded. -/
theorem coreConnection_c1_at (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (s : Amplitude) (j : Fin 2) (p : Point) (hp : p ∈ halfSpace)
    (hn : 1-KWTargetFermiCoreGeometry.curvature d s j (p 0)*p 2 ≠ 0) :
    ContDiffAt ℝ 1 (coreConnection d s j) p := by
  have hc : ContDiffAt ℝ 1 (KWTargetFermiCurvature.coefficient d s j) p :=
    (coefficient_smooth_at d hd s j p hn).of_le (by norm_num)
  have hJ : ContDiffAt ℝ 1 (regularizer d) p :=
    (regularizer_smooth_at d p hp).of_le (by norm_num)
  have hJk (k : Fin 3) := (contDiffAt_pi.mp hJ) k
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro k
  fin_cases i <;> fin_cases k
  all_goals first
    | exact hc.neg.mul (hJk _)
    | exact gradient_c1_at d hs p hp _
    | exact (gradient_c1_at d hs p hp _).neg
    | exact contDiffAt_const

/-- C1 regularity of the actual reconstructed static Higgs field, including
the canonical normal derivative in its time component. -/
theorem staticHiggs_c1_at (d : Data) (hs : ScalarSmooth d)
    (p : Point) (hp : p ∈ halfSpace) :
    ContDiffAt ℝ 1 (staticBackground d).2 p := by
  have hu : ContDiffAt ℝ 1 (U d) p :=
    ((scalar_smooth_at d hs p hp).comp p spatial_smooth.contDiffAt).of_le (by norm_num)
  have he : ContDiffAt ℝ 1 (fun q => Real.exp (-U d q)) p := hu.neg.exp
  have hPr : ContDiffAt ℝ 1 (Pr d) p :=
    ((polynomial_smooth d).1.contDiffAt).of_le (by norm_num)
  have hPi : ContDiffAt ℝ 1 (Pi d) p :=
    ((polynomial_smooth d).2.contDiffAt).of_le (by norm_num)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro k
  fin_cases i <;> fin_cases k
  all_goals first
    | exact gradient_c1_at d hs p hp _
    | exact he.mul hPr
    | exact he.mul hPi
    | exact he.neg.mul hPi
    | exact contDiffAt_const

end KWTargetFermiCoefficientRegularity
